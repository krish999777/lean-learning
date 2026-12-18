variable (P Q R:Prop)

example (h:P ∨ Q):Q ∨ P := by
  cases h with
  | inl hp =>
  right
  exact hp
  | inr hq =>
  left
  exact hq
