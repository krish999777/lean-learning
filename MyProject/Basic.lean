variable (P Q R:Prop)

-- Tactic Drill 1: Flip AND using `intro`, `constructor`, and `exact`
example : P ∧ Q → Q ∧ P := by
  intro h
  constructor
  exact h.right
  exact h.left

-- Tactic Drill 2: Introduce variables and hypothesis, then rewrite (`intro`, `rw`)
example : ∀ (a b : Nat), a = b → a + 10 = b + 10 := by
  intro a b h
  rw[h]


-- Tactic Drill 3: Prove an existential with a concrete witness
example : ∃ (n : Nat), n * 3 = 12 := by
  exists 4
