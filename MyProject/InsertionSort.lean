inductive Sorted: List Nat → Prop where
| nil : Sorted []
| single (x:Nat) : Sorted [x]
| cons (x y: Nat)(ys: List Nat):
  x ≤ y → Sorted (y :: ys) → Sorted (x :: y :: ys)


def myInsert (x:Nat):List Nat→List Nat
  | []=>[x]
  | y::ys=> if x<=y then x::y::ys else y::myInsert x ys


def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => myInsert x (insertionSort xs)

#eval insertionSort [4, 2, 5, 1, 3]

theorem myInsert_sorted (x : Nat) (xs : List Nat) (h : Sorted xs) :
    Sorted (myInsert x xs) := by
  induction h with
  | nil =>
    simp only [myInsert]
    apply Sorted.single
  | single y =>
    simp only [myInsert]
    split
    · rename_i h
      apply Sorted.cons
      exact h
      apply Sorted.single
    · rename_i h
      apply Sorted.cons
      omega
      apply Sorted.single

  | cons y z zs hyz hzs ih =>
    simp only [myInsert]
    split
    · apply Sorted.cons
      omega
      apply Sorted.cons
      exact hyz
      exact hzs
    · split
      · apply Sorted.cons
        omega
        apply Sorted.cons
        omega
        exact hzs
      · apply Sorted.cons
        omega
        rename_i hxz
        simp only [myInsert,ite_eq_right hxz] at ih
        exact ih

theorem insertionSort_sorted (xs : List Nat) :
    Sorted (insertionSort xs) := by
    induction xs with
    | nil => simp only [insertionSort,Sorted.nil]
    | cons y ys ih =>
      simp only [insertionSort]
      apply myInsert_sorted
      exact ih

def countElem (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countElem v xs



theorem countElem_insert (v x : Nat) (xs : List Nat) :
    countElem v (myInsert x xs) = (if x = v then 1 else 0) + countElem v xs := by
    induction xs with
    | nil => simp only [myInsert,countElem]
    | cons y ys ih=>
     simp only [countElem, myInsert]
     split
     · simp only [countElem]
     · simp only [countElem]
       omega

theorem insertionSort_count (v : Nat) (xs : List Nat) :
    countElem v (insertionSort xs) = countElem v xs := by
  induction xs with
  | nil => simp only [insertionSort]
  | cons y ys ih =>
    simp only [countElem,insertionSort]
    rw[←ih]
    apply countElem_insert


theorem insertionSort_correct (xs : List Nat) :
    Sorted (insertionSort xs) ∧ ∀ v, countElem v (insertionSort xs) = countElem v xs := by
    and_intros
    · apply insertionSort_sorted
    · intro n
      apply insertionSort_count
