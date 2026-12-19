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
      simp[myRev]
    | cons x xs ih=>
      simp[myRev]
      rw[ih]
      simp



-- Main Theorem (Phase 2, Task 1)
theorem myRev_myRev {α : Type} (xs : List α) :
    myRev (myRev xs) = xs := by
  induction xs with
  | nil => simp[myRev]
  | cons x xy ih =>
    simp[myRev]
    rw[myRev_append,ih]
    simp[myRev]

def myMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs

#eval myMap (fun x => x * 2) [1, 2, 3]

theorem myMap_append {α β : Type} (f : α → β) (xs ys : List α) :
    myMap f (xs ++ ys) = myMap f xs ++ myMap f ys := by
    induction xs with
    | nil =>
      rw[List.nil_append,List.self_eq_append_left]
      unfold myMap
      rfl
    | cons x xs ih =>
      simp only [List.cons_append, myMap, List.cons.injEq, true_and]
      exact ih



theorem myMap_myRev {α β : Type} (f : α → β) (xs : List α) :
    myMap f (myRev xs) = myRev (myMap f xs) := by
    induction xs with
    | nil => simp only [myRev, myMap]
    | cons x xs ih=>
      simp only [myRev, myMap]
      rw[←ih]
      simp only [myMap_append, List.append_cancel_left_eq]
      simp only [myMap]
