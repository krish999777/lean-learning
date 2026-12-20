inductive Sorted: List Nat → Prop where
| nil : Sorted []
| single (x:Nat) : Sorted [x]
| cons (x y: Nat)(ys: List Nat):
  x ≤ y → Sorted (y :: ys) → Sorted (x :: y :: ys)


example: Sorted [1,2,3,4,4]:= by
  apply Sorted.cons
  omega
  apply Sorted.cons
  omega
  apply Sorted.cons
  omega
  apply Sorted.cons
  omega
  apply Sorted.single
