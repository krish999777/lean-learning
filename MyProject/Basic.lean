variable (P Q R : Prop)

example (hpq : P → Q) (hqr : Q → R) : P → R :=
  fun (hp:P)=>hqr (hpq hp)
