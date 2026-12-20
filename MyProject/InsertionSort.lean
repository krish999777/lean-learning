inductive Sorted: List Nat → Prop where
| nil : Sorted []
| single (x:Nat) : Sorted [x]
| cons (x y: Nat)(ys: List Nat):
  x ≤ y → Sorted (y :: ys) → Sorted (x :: y :: ys)



