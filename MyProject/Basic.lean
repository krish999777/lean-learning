variable (P Q R : Prop)

example :(P → Q) → (Q → R) → (P → R):=
  fun (hpq : P → Q) (hqr : Q → R) (hp : P) => hqr (hpq hp)

example (hp : P) (hpq : P → Q) : P ∧ Q :=
  And.intro (hp) (hpq hp)
