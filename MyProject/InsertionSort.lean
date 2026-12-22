inductive Sorted: List Nat → Prop where
| nil : Sorted []
| single (x:Nat) : Sorted [x]
| cons (x y: Nat)(ys: List Nat):
  x ≤ y → Sorted (y :: ys) → Sorted (x :: y :: ys)


def myInsert (x:Nat):List Nat→List Nat
  | []=>[x]
  | y::ys=> if x<=y then x::y::ys else y::myInsert x ys


-- Drill 1: Prove a 3-element concrete list is sorted.
-- Just peel elements off one by one with `apply Sorted.cons`.
example : Sorted [2, 5, 9] := by
  apply Sorted.cons
  omega
  apply Sorted.cons
  omega
  apply Sorted.single

-- Drill 2: Inserting `x` into `[]` gives a sorted list.
-- First line: `simp only [insert]` to compute `insert x []`, then read the Infoview.
example (x : Nat) : Sorted (myInsert x []) := by
  simp only [myInsert]
  apply Sorted.single


-- Drill 3: Inserting `x` into a 1-element list `[y]` gives a sorted list.
-- First line: `simp only [insert]` -> read the Infoview (you'll see an `if x ≤ y ...`).
-- Second line: `split` -> breaks the `if` into two branches, one for `x ≤ y` and one for `¬x ≤ y`.
-- Note: After `split`, the Infoview shows a hypothesis with a dagger like `h✝ : x ≤ y`
-- (that dagger just means Lean auto-named it). `omega` reads `h✝` automatically.
example (x y : Nat) : Sorted (myInsert x [y]) := by
  simp only[myInsert]
  split
  · apply Sorted.cons
    omega
    apply Sorted.single
  · apply Sorted.cons
    omega
    apply Sorted.single

