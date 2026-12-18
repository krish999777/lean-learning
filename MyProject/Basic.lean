variable (P Q R : Prop)

-- Drill 3: Flip an AND pair (notice there are NO variables before the colon!)
-- Hint: peel off `h : P ∧ Q` with `fun`, then unpack `h.left` and `h.right`.
example : P ∧ Q → Q ∧ P :=
  fun (h:P∧Q)=>And.intro h.right h.left

-- Drill 4: Unpack an OR (you must handle BOTH cases with `Or.elim`)
-- Remember: Or.elim h (fun hp => ...) (fun hq => ...)
example (h : P ∨ Q) : Q ∨ P :=
  Or.elim h (fun (hp:P)=>Or.inr hp) (fun (hq:Q)=>Or.inl hq)

-- Drill 5: Double negation introduction
-- Reminder: ¬X is literally shorthand for (X → False).
-- So `P → ¬¬P` means `P → ((P → False) → False)`.
-- Count the arrows, take the inputs with `fun`, and call one on the other.
example : P → ¬¬P :=
  fun (hp:P)=>fun(hpp:¬P)=>hpp hp
