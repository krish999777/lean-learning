------------------------------------------------------------
-- YOUR 3 DRILLS (Finish these and Chapter 5 is DONE)
------------------------------------------------------------

-- Drill 1: Case-split on a Bool (no `simp` — use `cases`, `·`, and `rfl`)
example (b : Bool) : (!(!b)) = b := by
  cases b
  rfl
  rfl

-- Drill 2: Use `unfold`, `split`, `·`, `rfl`, and `contradiction`
-- Watch the Infoview carefully — the impossible branch is NOT in the same spot as maxNat.
def minNat (a b : Nat) : Nat :=
  if a ≤ b then a else b

example (a b : Nat) (h : ¬(a ≤ b)) : minNat a b = b := by
  unfold minNat
  split
  contradiction
  rfl

-- Drill 3: Your first real induction proof (no `simp` — prove it with `induction` and `rw`)
-- Built-in lemma you can rewrite with: `Nat.add_succ` says `a + (b + 1) = (a + b) + 1`.
-- Skeleton:
--   induction n with
--   | zero => ...
--   | succ k ih => ...
example (n : Nat) : 0 + n = n := by
  induction n with
  | zero=>rw[Nat.add_zero]
  | succ k ih => rw[Nat.add_succ, ih]
