import RzkSource.C1.SectionSource

/-!
# Written grammar and binding contract for Examples 0.1 Y

One directed UTF-8 module with no imports, implicit parameters, grants or
marks. The three declarations have the U, A or M layout from Hub #1993.
Local identifiers can be renamed independently in each declaration. The
grammar below uses the names at binding sites to spell their occurrences.
Neither the reader nor the formatter participates in this specification.
-/

namespace RzkSource.C1.Yoneda.Source

inductive Style where
  | unicode | ascii | mixed
  deriving Repr, DecidableEq

structure HomNames where
  code : String
  first : String
  last : String
  coord : String
  deriving Repr, DecidableEq

structure IdNames where
  code : String
  point : String
  coord : String
  deriving Repr, DecidableEq

structure EvalNames where
  code : String
  point : String
  family : String
  map : String
  object : String
  deriving Repr, DecidableEq

structure Written where
  style : Style
  hom : HomNames
  ident : IdNames
  eval : EvalNames
  deriving Repr, DecidableEq

private def Style.print (s : Style) (unicode ascii : String) (mixedAscii : Bool) : String :=
  match s with
  | .unicode => unicode
  | .ascii => ascii
  | .mixed => if mixedAscii then ascii else unicode

/-- The shape binder has no effect on the ordinary telescope.
The two boundary values are *not* specialized to the diagonal here. -/
def homWords (s : Style) (h : HomNames) : List String :=
  ["#define", "hom", "(", h.code, ":", "U", "0", ")",
   "(", h.first, ":", h.code, ")", "(", h.last, ":", h.code, ")", ":", "U", "0", ":=",
   s.print "⟨" "<" false, s.print "Π" "Pi" true,
   "[", h.coord, ":", s.print "𝕀" "II" true, "]", ",", h.code, "|",
   h.coord, s.print "≡" "===" false, "0", s.print "↦" "|->" true, h.first, ",",
   h.coord, s.print "≡" "===" true, "1", s.print "↦" "|->" false, h.last, s.print "⟩" ">" true]

def idWords (s : Style) (h : IdNames) : List String :=
  ["#define", "id-hom", "(", h.code, ":", "U", "0", ")", "(", h.point, ":", h.code, ")",
   ":", "hom", h.code, h.point, h.point, ":=", s.print "λ" "\\" false,
   "[", h.coord, ":", s.print "𝕀" "II" true, "]", s.print "⇒" "=>" true, h.point]

def evalWords (s : Style) (e : EvalNames) : List String :=
  ["#define", "evid", "(", e.code, ":", "U", "0", ")", "(", e.point, ":", e.code, ")",
   "(", e.family, ":", e.code, s.print "→" "->" false, "U", "0", ")",
   "(", e.map, ":", s.print "Π" "Pi" true, "(", e.object, ":", e.code, ")", ",",
   "hom", e.code, e.point, e.object, s.print "→" "->" true, e.family, e.object, ")",
   ":", e.family, e.point, ":=", e.map, e.point, "(", "id-hom", e.code, e.point, ")"]

def Written.words (s : Written) : List String :=
  homWords s.style s.hom ++ idWords s.style s.ident ++ evalWords s.style s.eval

private def gap (n : Nat) : String :=
  if n == 44 || n == 71 then "\n"
  else if [0, 3, 7, 9, 12, 14, 17, 25, 28, 29, 37, 47, 51, 53, 56, 65,
      68, 74, 78, 80, 83, 85, 91, 93, 97, 100, 101, 109, 117, 120].contains n then ""
  else " "

/-- Use the same original-byte position accounting as the checked section.
Here each significant token has a separate entry, including punctuation. -/
def Written.pieces (s : Written) : Section.Pieces :=
  (s.words.zipIdx.flatMap fun (w, i) =>
    [(Section.Site.punctuation, gap i), (.name, w)]) ++ [(.punctuation, "\n")]

def Written.bytes (s : Written) :=
  (String.join (s.pieces.map Prod.snd)).toUTF8

def Written.tokens (s : Written) : List Token :=
  (Section.positions 0 s.pieces).filterMap fun (site, t) =>
    if site == .name then some t else none

/-- Local names are ordinary identifiers or φ. The surface symbols,
three public names and built-ins are reserved in this fragment. -/
def legal (s : String) : Bool :=
  (s == "φ" || Section.legal s) && !["hom", "id-hom", "evid", "Pi", "Sigma"].contains s

def Written.telescopes (s : Written) : List (List String) :=
  [[s.hom.code, s.hom.first, s.hom.last, s.hom.coord],
   [s.ident.code, s.ident.point, s.ident.coord],
   [s.eval.code, s.eval.point, s.eval.family, s.eval.map, s.eval.object]]

def Written.Fresh (s : Written) : Prop :=
  ∀ ns ∈ s.telescopes, ns.Nodup ∧ ∀ x ∈ ns, legal x = true

instance (s : Written) : Decidable s.Fresh := by unfold Written.Fresh; infer_instance

/-- Source token number, half-open scope of visible uses, and slot.
Ordinary positions restart at every declaration. Shape positions are
disjoint. z and φ occupy slot 3 in different prefixes. -/
inductive Slot where
  | global (index : Nat)
  | ordinary (index : Nat)
  | shape (index : Nat)
  deriving Repr, DecidableEq

structure Binding where
  site : Nat
  start : Nat
  stop : Nat
  slot : Slot
  deriving Repr, DecidableEq

def bindings : List Binding :=
  [⟨1, 44, 121, .global 0⟩, ⟨3, 8, 44, .ordinary 0⟩, ⟨9, 13, 44, .ordinary 1⟩,
   ⟨14, 18, 44, .ordinary 2⟩, ⟨25, 30, 43, .shape 0⟩,
   ⟨45, 71, 121, .global 1⟩, ⟨47, 52, 71, .ordinary 0⟩, ⟨53, 57, 71, .ordinary 1⟩,
   ⟨65, 70, 71, .shape 0⟩, ⟨72, 121, 121, .global 2⟩, ⟨74, 79, 121, .ordinary 0⟩,
   ⟨80, 84, 121, .ordinary 1⟩, ⟨85, 92, 121, .ordinary 2⟩,
   ⟨93, 110, 121, .ordinary 3⟩, ⟨97, 102, 109, .ordinary 3⟩]

/-- Every local or global use paired with the defining token. The two
unused binders are the identity's shape coordinate and the final export. -/
def references : List (Nat × Nat) :=
  [(11,3), (16,3), (30,3), (32,25), (36,9), (38,25), (42,14),
   (55,47), (58,1), (59,47), (60,53), (61,53), (70,53),
   (82,74), (87,74), (99,74), (102,1), (103,74), (104,80), (105,97),
   (107,85), (108,97), (111,85), (112,80), (114,93), (115,80),
   (117,45), (118,74), (119,80)]

def Binding.matches (ts : List Token) (pos : Nat) (b : Binding) : Bool :=
  b.start ≤ pos && pos < b.stop &&
    match ts[b.site]?, ts[pos]? with
    | some name, some use => name.text == use.text
    | _, _ => false

def candidates (ts : List Token) (pos : Nat) : List Binding :=
  bindings.filter (Binding.matches ts pos)

/-- This demands a unique visible declaration, even if the eventual
C1 variable or the realized endpoint happens to agree. -/
def Resolved (ts : List Token) (r : Nat × Nat) : Prop :=
  (candidates ts r.1).map Binding.site = [r.2]

instance (ts : List Token) (r : Nat × Nat) : Decidable (Resolved ts r) := by
  unfold Resolved
  infer_instance

/-- Witnesses refer to the written token or subexpression responsible
for a step. The two calls in types precede the use in the body. -/
inductive Step where
  | universe (token level : Nat)
  | interval (binder : Nat)
  | patch (position coordinate endpoint value : Nat)
  | quoteHom
  | unfold (call earlier arity : Nat)
  | elCongr (site : Nat)
  | elQuote (site : Nat)
  | constantSection (coord point : Nat)
  | transform (binder object family : Nat)
  | specialize (object actual : Nat)
  | apply (fn argument : Nat)
  | close (name : Nat) (ordinary : List Nat)
  deriving Repr, DecidableEq

def ledger : List Step :=
  [.universe 6 0, .universe 20 0, .interval 25,
   .patch 0 32 34 36, .patch 1 38 40 42, .quoteHom, .close 1 [3,9,14],
   .universe 50 0, .unfold 58 1 3, .elCongr 58, .interval 65,
   .constantSection 65 70, .elQuote 58, .close 45 [47,53],
   .universe 77 0, .universe 90 0, .unfold 102 1 3, .elCongr 102,
   .transform 93 97 85, .apply 114 115, .specialize 97 115,
   .unfold 117 45 2, .apply 114 117, .close 72 [74,80,85,93]]

/-- This closed example has one fixed virtual file, directed mode,
no earlier modules and two external levels of reserve. Its revision
is the entire byte array. No external name lookup is permitted. -/
structure Origin where
  path : String
  imports : List String
  mode : RzkCore.C1.Mode
  locks : List String
  height : Nat
  deriving DecidableEq

def origin : Origin := ⟨"Y.mrsk", [], .directed, [], 2⟩

structure Evidence where
  file : Origin
  revision : ByteArray
  source : Written
  tokens : List Token
  refs : List (Nat × Nat)
  steps : List Step
  deriving DecidableEq

def Evidence.calls (out : Evidence) : List (Nat × Nat) :=
  out.refs.filter fun (_, site) => site == 1 || site == 45 || site == 72

def Evidence.span (out : Evidence) (first last : Nat) : Option Span := do
  let a ← out.tokens[first]?
  let b ← out.tokens[last]?
  guard (first ≤ last)
  return ⟨a.span.start, b.span.stop⟩

/-- Independent of the producer. All references are checked against
the unchanged raw input, even those erased by transparent expansion. -/
structure WrittenAt (bytes : ByteArray) (e : Evidence) : Prop where
  file : e.file = origin
  revision : e.revision = bytes
  spelling : e.source.bytes = bytes
  tokens : e.tokens = e.source.tokens
  length : e.tokens.length = 121
  fresh : e.source.Fresh
  names : e.refs = references
  resolved : ∀ r ∈ e.refs, Resolved e.tokens r
  insertions : e.steps = ledger

theorem WrittenAt.calls {bytes e} (h : WrittenAt bytes e) :
    e.calls = [(58, 1), (102, 1), (117, 45)] := by
  rw [Evidence.calls, h.names]
  decide

theorem WrittenAt.lookup {bytes e i j} (h : WrittenAt bytes e) (r : (i,j) ∈ references) :
    (candidates e.tokens i).map Binding.site = [j] :=
  h.resolved (i,j) (by rw [h.names]; exact r)

theorem WrittenAt.endpoints {bytes e} (h : WrittenAt bytes e) :
    (candidates e.tokens 36).map Binding.site = [9] ∧
    (candidates e.tokens 42).map Binding.site = [14] ∧
    (candidates e.tokens 104).map Binding.site = [80] ∧
    (candidates e.tokens 105).map Binding.site = [97] :=
  ⟨h.lookup (by decide), h.lookup (by decide), h.lookup (by decide), h.lookup (by decide)⟩

theorem WrittenAt.arguments {bytes e} (h : WrittenAt bytes e) :
    (candidates e.tokens 114).map Binding.site = [93] ∧
    (candidates e.tokens 115).map Binding.site = [80] ∧
    (candidates e.tokens 117).map Binding.site = [45] ∧
    (candidates e.tokens 118).map Binding.site = [74] ∧
    (candidates e.tokens 119).map Binding.site = [80] :=
  ⟨h.lookup (by decide), h.lookup (by decide), h.lookup (by decide),
    h.lookup (by decide), h.lookup (by decide)⟩

end RzkSource.C1.Yoneda.Source
