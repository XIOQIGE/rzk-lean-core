import RzkCore.FullVerify

/-!
# Reuse checked context subtrees during ordered replay

Local variables carry the proof of their entire telescope. Each
extension depends on another copy of the preceding telescope through
its domain. Walking every occurrence can therefore be exponential.

Cache successful contexts for one fixed history and set of limits.
Even on a hit, include every occurrence of the context's footprint.
The comparison flag distinguishes the two channels. Equality with
the original replay includes rejection, order and multiplicity.
-/

open RzkCore RzkCore.FullVerify

namespace RzkSource.Functions.ContextReplay

private def clearFP : DeclarationFootprint → Bool
  | ⟨⟨[], []⟩, ⟨[], []⟩⟩ => true
  | _ => false

private abbrev Ledger := Option DeclarationFootprint
private def append (a b : DeclarationFootprint) : DeclarationFootprint :=
  ⟨a.proofDeps.append b.proofDeps, a.conversionDeps.append b.conversionDeps⟩

variable (L : UniverseLimits) (prior : List CheckedDeclaration) (i : Bool) (j : Judgment) (p : Proof)
private abbrev ok := (replay L prior i j p).map Result.footprint
private abbrev many (js : List Judgment) (cs : Children) :=
  (premises L prior i js cs).map Result.footprint

private theorem node (r : Rule) (cs : Children) : ok L prior i j (.step r cs) =
    if j.checkObjectScope && j.levels.all L.checkLevel then
      if r.references cs then
        match r.planAt L prior j.context with
        | none => none
        | some plan =>
          if plan.goal = j then many L prior (i || FullVerify.comparison j || FullVerify.convert r) plan.premises cs
          else none
      else none
    else none := by
  unfold ok
  rw [replay]
  dsimp only
  split
  next hs =>
    split
    next hr =>
      simp only [hs, hr, guard, pure, Option.bind, bind, ↓reduceIte]
      cases h : r.planAt L prior j.context with
      | none => rfl
      | some plan =>
        by_cases eq : plan.goal = j
        · simp only [eq, ↓reduceDIte, ↓reduceIte, many]
          cases premises L prior (i || FullVerify.comparison j || FullVerify.convert r) plan.premises cs <;> rfl
        · simp [eq]
    next hr => simp only [guard, hs, hr, ↓reduceIte]; rfl
  next hs => simp only [guard, hs]; rfl

private theorem cons (js : List Judgment) (cs : Children) :
    many L prior i (j :: js) (.cons p cs) =
      (ok L prior i j p).bind fun a => (many L prior i js cs).map (append a) := by
  unfold many ok
  rw [premises]
  cases replay L prior i j p with
  | none => rfl
  | some a => cases premises L prior i js cs <;> rfl

private structure Hit (L : UniverseLimits) (prior : List CheckedDeclaration) where
  i : Bool
  j : Judgment
  p : Proof
  fp : DeclarationFootprint
  passed : ok L prior i j p = some fp

private abbrev Cache (L : UniverseLimits) (prior : List CheckedDeclaration) := List (Hit L prior)
private structure Answer (L : UniverseLimits) (prior : List CheckedDeclaration) (target : Ledger) where
  val : Ledger
  cache : Cache L prior
  spec : val = target

private def lookup : Cache L prior → Option {h : Hit L prior // i = h.i ∧ j = h.j}
  | [] => none
  | h :: rest =>
    if e : i = h.i ∧ j = h.j then some ⟨h, e⟩ else lookup rest

private def isContext : Judgment → Bool
  | .isContext _ => true
  | _ => false

-- Distinct proofs of one context can have different ledgers. On a
-- pointer miss replay the supplied proof, even if its goal is cached.
-- On success replace the old entry even when the ledgers agree. Later
-- siblings often share this proof instead of the first one seen.
private def cached (c : Cache L prior) (f : Thunk (Answer L prior (ok L prior i j p))) :
    Answer L prior (ok L prior i j p) :=
  if isContext j then
    let r : Answer L prior (ok L prior i j p) :=
      match lookup L prior i j c with
      | some ⟨h, hi, hj⟩ =>
        if same : withPtrEq p h.p (fun _ => decide (f.get.val = some h.fp)) (by
            intro eq
            exact decide_eq_true (by rw [f.get.spec, eq, hi, hj, h.passed])) then
          ⟨some h.fp, c, (of_decide_eq_true same).symm.trans f.get.spec⟩
        else f.get
      | none => f.get
    match he : r.val with
    | some fp =>
      let rest := r.cache.eraseP fun x => decide (i = x.i ∧ j = x.j)
      ⟨r.val, ⟨i, j, p, fp, r.spec.symm.trans he⟩ :: rest, r.spec⟩
    | none => r
  else f.get

private def Answer.cast {L : UniverseLimits} {prior} {a b : Ledger} (r : Answer L prior a)
    (h : a = b) : Answer L prior b :=
  ⟨r.val, r.cache, r.spec.trans h⟩

mutual
private def run (L : UniverseLimits) (prior : List CheckedDeclaration) (i : Bool) (j : Judgment)
    (c : Cache L prior) : (p : Proof) → Answer L prior (ok L prior i j p)
  | .ref r => ⟨ok L prior i j (.ref r), c, rfl⟩
  | .step r cs => by
    refine Answer.cast ?_ (node L prior i j r cs).symm
    split
    · split
      · cases r.planAt L prior j.context with
        | none => exact ⟨none, c, rfl⟩
        | some plan =>
          dsimp only
          split
          · exact runAll L prior (i || FullVerify.comparison j || FullVerify.convert r) c plan.premises cs
          · exact ⟨none, c, rfl⟩
      · exact ⟨none, c, rfl⟩
    · exact ⟨none, c, rfl⟩
termination_by structural p => p
private def runAll (L : UniverseLimits) (prior : List CheckedDeclaration) (i : Bool) (c : Cache L prior) :
    (js : List Judgment) → (cs : Children) → Answer L prior (many L prior i js cs)
  | [], .nil => ⟨some ⟨⟨[], []⟩, ⟨[], []⟩⟩, c, rfl⟩
  | [], .cons _ _ => ⟨none, c, rfl⟩
  | _ :: _, .nil => ⟨none, c, rfl⟩
  | j :: js, .cons p cs =>
    let a := cached L prior i j p c (Thunk.mk fun _ => run L prior i j c p)
    match h : a.val with
    | some fp =>
      let b := runAll L prior i a.cache js cs
      ⟨b.val.map (append fp), b.cache, by rw [cons, ← a.spec, h, b.spec]; rfl⟩
    | none => ⟨none, a.cache, by rw [cons, ← a.spec, h]; rfl⟩
termination_by structural _ cs => cs
end

/-- Start a fresh cache for each ordered replay. -/
def footprint : Option DeclarationFootprint := (run L prior i j [] p).val

theorem footprint_agrees : footprint L prior i j p =
    (replay L prior i j p).map Result.footprint :=
  (run L prior i j [] p).spec

/-- Even a successful replay with a nonempty ledger is not closed. -/
def check := ((footprint L [] false j p).map clearFP).getD false

/-- Both acceptance and rejection coincide with the original kernel. -/
theorem agrees : check L j p = (checker L).verify j p := by
  unfold check
  rw [footprint_agrees]
  unfold checker
  dsimp only
  cases replay L [] false j p with
  | none => rfl
  | some r =>
    rcases r with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,_⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

end RzkSource.Functions.ContextReplay
