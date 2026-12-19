# User text Π λ ≤ |-> (unchanged)

~~~text
Π [j <= i], P (w j)
~~~

```rzk
-- Pi × Π. Keep this comment as written.
#define choose (II : U 0) (const : II) (Pi : II) : II := const
#assume f : Π (A : U 0), A → A
#define id : Π (A : U 0), A → A := λ (A : U 0) (x : A) ⇒ x
#assume path : ⟨ Π [i : 𝕀 | i ≤ j], A | i ≡ 0 ↦ a, i ≡ 1 ↦ b ⟩
#assume move : ⟨ Π [i : 𝕀], Σ (x : A), D ⟩ᵐ(y ↦ snd y)
#define msg : T := "Pi (x : A), A → B" {- do not rewrite <= or |-> -}
```

Non-code λ and Π are still here.
