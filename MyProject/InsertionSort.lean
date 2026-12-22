inductive Sorted: List Nat → Prop where
| nil : Sorted []
| single (x:Nat) : Sorted [x]
| cons (x y: Nat)(ys: List Nat):
  x ≤ y → Sorted (y :: ys) → Sorted (x :: y :: ys)


def insert (x:Nat):List Nat→List Nat
  | []=>[x]
  | y::ys=> if x<=y then x::y::ys else y::insert x ys

  
