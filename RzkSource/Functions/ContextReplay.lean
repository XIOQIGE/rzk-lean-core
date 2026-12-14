import RzkCore.FullVerify

/-!
# Reuse checked context subtrees during closed replay

Local variables carry the proof of their entire telescope. Each
extension depends on another copy of the preceding telescope through
its domain. Walking every occurrence can therefore be exponential.

Keep a local list of successful context checks, indexed by limits.
Use Lean's `withPtrEq` only where a shared proof must return true.
The fallback checks the actual child. The theorem `agrees` compares
the resulting Boolean with the original verifier on *every* tree.
-/

open RzkCore RzkCore.FullVerify

namespace RzkSource.Functions.ContextReplay

private def clearFP : DeclarationFootprint → Bool
  | ⟨⟨[], []⟩, ⟨[], []⟩⟩ => true
  | _ => false

private def closed {L : UniverseLimits} {P : Prop} : Option (Result L P) → Bool
  | some r => clearFP r.footprint
  | _ => false

variable (L : UniverseLimits) (i : Bool) (j : Judgment) (p : Proof)
private abbrev ok := closed (replay L [] i j p)
private abbrev many (js : List Judgment) (cs : Children) := closed (premises L [] i js cs)

private theorem node (r : Rule) (cs : Children) : ok L i j (.step r cs) =
    if j.checkObjectScope && j.levels.all L.checkLevel then
      if r.references cs then
        match r.planAt L [] j.context with
        | none => false
        | some plan =>
          if plan.goal = j then many L (i || FullVerify.comparison j || FullVerify.convert r) plan.premises cs
          else false
      else false
    else false := by
  unfold ok
  rw [replay]
  dsimp only
  split
  next hs =>
    split
    next hr =>
      simp only [hs, hr, guard, pure, Option.bind, bind, ↓reduceIte]
      cases h : r.planAt L [] j.context with
      | none => rfl
      | some plan =>
        by_cases eq : plan.goal = j
        · simp only [eq, ↓reduceDIte, ↓reduceIte, many]
          cases premises L [] (i || FullVerify.comparison j || FullVerify.convert r) plan.premises cs <;> rfl
        · simp [eq, closed]
    next hr => simp only [guard, hs, hr, ↓reduceIte]; rfl
  next hs => simp only [guard, hs]; rfl

-- The concatenated ledgers are empty exactly when both parts are empty.
private theorem cons (js : List Judgment) (cs : Children) :
    many L i (j :: js) (.cons p cs) = (ok L i j p && many L i js cs) := by
  unfold many ok
  rw [premises]
  cases replay L [] i j p with
  | none => rfl
  | some a =>
    cases premises L [] i js cs with
    | none => simp [closed]
    | some b =>
      rcases a with ⟨⟨⟨a,b₁⟩,⟨c,d⟩⟩,_⟩
      rcases b with ⟨⟨⟨e,f⟩,⟨g,h⟩⟩,_⟩
      cases a <;> cases b₁ <;> cases c <;> cases d <;>
        first | rfl | (cases e <;> cases f <;> cases g <;> cases h <;> rfl)

private structure Hit (L : UniverseLimits) where
  i : Bool
  j : Judgment
  p : Proof
  passed : ok L i j p = true

private abbrev Cache (L : UniverseLimits) := List (Hit L)
private structure Answer (L : UniverseLimits) (target : Bool) where
  val : Bool
  cache : Cache L
  spec : val = target

private def lookup : Cache L → Option {q : Proof // ok L i j q = true}
  | [] => none
  | h :: rest =>
    if e : i = h.i ∧ j = h.j then
      some ⟨h.p, by rw [e.1, e.2, h.passed]⟩
    else lookup rest

private def isContext : Judgment → Bool
  | .isContext _ => true
  | _ => false

-- Only one representative is kept for each goal and conversion flag.
-- In particular, a different proof at that goal still has to replay.
private def cached (c : Cache L) (f : Unit → Answer L (ok L i j p)) :
    Answer L (ok L i j p) :=
  if isContext j then
    match lookup L i j c with
    | some h =>
      let b := withPtrEq p h.val (fun _ => (f ()).val) (by
        intro eq
        rw [(f ()).spec, eq, h.property])
      ⟨b, c, (f ()).spec⟩
    | none =>
      let r := f ()
      if he : r.val = true then
        ⟨r.val, ⟨i, j, p, r.spec.symm.trans he⟩ :: r.cache, r.spec⟩
      else r
  else f ()

private def Answer.cast {L : UniverseLimits} {a b : Bool} (r : Answer L a) (h : a = b) : Answer L b :=
  ⟨r.val, r.cache, r.spec.trans h⟩

mutual
private def run (L : UniverseLimits) (i : Bool) (j : Judgment) (c : Cache L) :
    (p : Proof) → Answer L (ok L i j p)
  | .ref r => ⟨ok L i j (.ref r), c, rfl⟩
  | .step r cs => by
    refine Answer.cast ?_ (node L i j r cs).symm
    split
    · split
      · cases r.planAt L [] j.context with
        | none => exact ⟨false, c, rfl⟩
        | some plan =>
          dsimp only
          split
          · exact runAll L (i || FullVerify.comparison j || FullVerify.convert r) c plan.premises cs
          · exact ⟨false, c, rfl⟩
      · exact ⟨false, c, rfl⟩
    · exact ⟨false, c, rfl⟩
termination_by structural p => p
private def runAll (L : UniverseLimits) (i : Bool) (c : Cache L) :
    (js : List Judgment) → (cs : Children) → Answer L (many L i js cs)
  | [], .nil => ⟨true, c, rfl⟩
  | [], .cons _ _ => ⟨false, c, rfl⟩
  | _ :: _, .nil => ⟨false, c, rfl⟩
  | j :: js, .cons p cs =>
    let a := cached L i j p c fun _ => run L i j c p
    if h : a.val = true then
      let b := runAll L i a.cache js cs
      ⟨b.val, b.cache, by rw [cons, ← a.spec, h, Bool.true_and, b.spec]⟩
    else
      ⟨false, a.cache, by rw [cons, ← a.spec, Bool.eq_false_iff.mpr h, Bool.false_and]⟩
termination_by structural _ cs => cs
end

/-- Closed verification, starting with an empty context cache. -/
def check := (run L false j [] p).val

/-- Both acceptance and rejection coincide with the original kernel. -/
theorem agrees : check L j p = (checker L).verify j p := by
  unfold check
  rw [(run L false j [] p).spec]
  unfold ok checker
  dsimp only
  cases replay L [] false j p with
  | none => rfl
  | some r =>
    rcases r with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,_⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

end RzkSource.Functions.ContextReplay
