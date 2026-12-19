-- Rev.lean

-- Recursive list reversal (`{α : Type}` means Lean infers the element type automatically)
def myRev {α : Type} : List α → List α
  | [] => []
  | x :: xs => myRev xs ++ [x]

-- Verify it computes as expected
#eval myRev [1, 2, 3, 4]

-- Helper lemma: MUST be proved first.
-- Why? When proving `myRev (myRev (x :: xs))`, unfolding gives `myRev (myRev xs ++ [x])`.
-- You cannot apply `ih` until you know how `myRev` distributes over `++`.
theorem myRev_append {α : Type} (xs ys : List α) :
    myRev (xs ++ ys) = myRev ys ++ myRev xs := by
    induction xs with
    | nil =>
      simp
      unfold myRev
      rfl
    | cons x xs ih=>
      unfold myRev
      cases ys with
      | nil=>  simp
      | cons y ys=>
        simp
        rw[ih]
        unfold myRev
        simp
        cases ys with
        | nil=> unfold myRev; simp
        | cons z zs =>
          simp
          unfold myRev
          simp



-- Main Theorem (Phase 2, Task 1)
theorem myRev_myRev {α : Type} (xs : List α) :
    myRev (myRev xs) = xs := by
  sorry
