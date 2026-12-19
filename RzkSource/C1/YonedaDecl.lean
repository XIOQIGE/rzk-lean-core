import RzkSource.C1.YonedaEvaluation

/-!
# Earlier declarations for mRsk Examples 0.1 Y

Use ordinary positions for A, x and y, and a fresh shape position for i.
The program has no imports. Δ¹ is the full interval. The transparent hom
and id-hom are closed over their own parameters before subsequent uses.
-/

namespace RzkSource.C1.Yoneda

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open YonedaEvaluation (obj base context withMap value familyBinder)

abbrev empty : Block 0 0 := Block.empty .top
abbrev codes (u : Nat) := empty.snoc (.universe u)
abbrev pointed (u : Nat) := (codes u).snoc (obj u 0 0)
abbrev pair (u : Nat) := (pointed u).snoc (obj u 0 1)

/-- Bind A at position n, then x and y in that order. -/
abbrev homY (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 (n + 2)) u (u + 1) :=
  .mk (.el u (.var (Fin.last n).castSucc)) (.universe u)

abbrev homX (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 (n + 1)) u (max u (u + 1)) :=
  .mk (.el u (.var (Fin.last n))) (.pi (homY u n))

abbrev homA (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 n) (u + 1) (max u (max u (u + 1))) :=
  .mk (.universe u) (.pi (homX u n))

abbrev homLabel (u n : Nat) : Label 0 (n + 3) 1 u :=
  PlainHom.label (.el u (.var (Fin.last n).castSucc.castSucc))
    (.var (Fin.last (n + 1)).castSucc) (.var (Fin.last (n + 2)))

abbrev homBody (u n : Nat) : Term 0 (n + 3) :=
  .quote (.extension (homLabel u n))

def homTerm (u n : Nat) : Term 0 n :=
  .lam (homA u n) (.lam (homX u n) (.lam (homY u n) (homBody u n)))

-- At all three uses the actual code A is the first ordinary variable.
abbrev afterX (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 (n + 1)) u (u + 1) :=
  .mk (obj u 0 n) (.universe u)

abbrev afterA (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 (n + 1)) u (max u (u + 1)) :=
  .mk (obj u 0 n) (.pi (afterX u (n + 1)))

def homCall (u n : Nat) (x y : Term 0 (n + 1)) : Term 0 (n + 1) :=
  .app (afterX u n) (.app (afterA u n)
    (.app (homA u (n + 1)) (homTerm u (n + 1)) (.var (0 : Fin (n + 1)))) x) y

abbrev homAt (u n : Nat) (x y : Term 0 (n + 1)) : TypeAt 0 (n + 1) u :=
  .extension (PlainHom.label (obj u 0 n) x y)

/-- The id-hom annotation uses the checked β expansion of the earlier
transparent code. El and quote are still present at the call boundary. -/
abbrev idLabel (u n : Nat) : Label 0 (n + 2) 1 u :=
  PlainHom.label (.el u (.var (Fin.last n).castSucc))
    (.var (Fin.last (n + 1))) (.var (Fin.last (n + 1)))

abbrev idX (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 (n + 1)) u u :=
  .mk (.el u (.var (Fin.last n))) (.el u (.quote (.extension (idLabel u n))))

abbrev idA (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 n) (u + 1) (max u u) :=
  .mk (.universe u) (.pi (idX u n))

abbrev idBody (u n : Nat) : Term 0 (n + 2) :=
  .abs (idLabel u n) (.var (Fin.last (n + 1)))

def idTerm (u n : Nat) : Term 0 n :=
  .lam (idA u n) (.lam (idX u n) (idBody u n))

abbrev idAfterA (u n : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 (n + 2)) u u :=
  .mk (obj u 0 (n + 1)) (.el u (.quote (homAt u (n + 2)
    (.var (Fin.last (n + 2))) (.var (Fin.last (n + 2))))))

def idCall (u n : Nat) : Term 0 (n + 2) :=
  .app (idAfterA u n)
    (.app (idA u (n + 2)) (idTerm u (n + 2)) (.var (0 : Fin (n + 2)))) (base 0 n)

-- φ is the final ordinary parameter and C is a variable family.
def argument (u v : Nat) : Term 0 4 :=
  .app (YonedaEvaluation.atBase u v) (YonedaEvaluation.specialized u v) (idCall u 2)

def evaluation (u v : Nat) : Term 0 3 :=
  .lam (YonedaEvaluation.result u v) (argument u v)

abbrev mapLevel (u v : Nat) := max (max u (max u v)) v
abbrev binderC (u v : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 2) (max u (v + 1)) (mapLevel u v) :=
  .mk (.pi (familyBinder u v 1)) (YonedaEvaluation.type u v)

abbrev binderPoint (u v : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 1) u (max (max u (v + 1)) (mapLevel u v)) :=
  .mk (obj u 0 0) (.pi (binderC u v))

abbrev binderCode (u v : Nat) :
    RzkCore.C1.Binder IntervalExpr Tope (root 0 0) (u + 1)
      (max u (max (max u (v + 1)) (mapLevel u v))) :=
  .mk (.universe u) (.pi (binderPoint u v))

def evid (u v : Nat) : Term 0 0 :=
  .lam (binderCode u v) (.lam (binderPoint u v) (.lam (binderC u v) (evaluation u v)))

abbrev closedType (u v : Nat) := Ty.pi (binderCode u v)

def HomReduces (Γ : Block 0 (n + 1)) (u : Nat) (x y : Term 0 (n + 1)) : Prop :=
  CheckedTermEq Γ (homCall u n x y) (.quote (homAt u n x y)) (.universe u)

abbrev beforeSpecialization (u v : Nat) := (context u v).snoc (obj u 0 2)

/-- The checks refer to distinct x and y before either diagonal occurrence. -/
structure Correct (u v : Nat) : Prop where
  homDecl : CheckedTyping empty (homTerm u 0) (.pi (homA u 0))
  general : HomReduces (pair u) u (base 0 1) (.var (2 : Fin 3))
  idResult : HomReduces (pointed u) u (base 0 0) (base 0 0)
  atZ : HomReduces (beforeSpecialization u v) u (base 0 2) (.var (3 : Fin 4))
  atA : HomReduces (withMap u v) u (base 0 2) (base 0 2)
  idWritten : CheckedTyping (pointed u) (idBody u 0)
    (.el u (homCall u 1 (base 0 0) (base 0 0)))
  idDecl : CheckedTyping empty (idTerm u 0) (.pi (idA u 0))
  identity : CheckedTermEq (withMap u v) (idCall u 2) (YonedaEvaluation.identity u)
    (YonedaEvaluation.decoded u 1 (base 0 2))
  first : CheckedTyping (withMap u v) (YonedaEvaluation.specialized u v)
    (.pi (YonedaEvaluation.atBase u v))
  result : CheckedTyping (withMap u v) (argument u v) (value u v 1 (base 0 2))
  map : CheckedTyping (context u v) (evaluation u v) (YonedaEvaluation.type u v)
  agrees : CheckedTermEq (context u v) (evaluation u v) (YonedaEvaluation.term u v)
    (YonedaEvaluation.type u v)
  declaration : CheckedTyping empty (evid u v) (closedType u v)

end RzkSource.C1.Yoneda
