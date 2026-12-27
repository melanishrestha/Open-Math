import PairGrid
import Mathlib.Tactic.NormNum.Prime

open Erdos11 Finset
set_option autoImplicit false

-- For p=3 the zero class attains the general bound, including the copies
-- of a period in each coordinate.
example : (pairHits 12 3 0).card = 24 ∧ (pairValues 12 3 0).card = 6 := by
  unfold pairValues pairHits
  decide +kernel

-- At an ordinary prime a nonzero nonunit can saturate the general bound.
example : (pairValues 6 3 3).card = 6 ∧ (pairValues 6 3 1).card = 3 := by
  unfold pairValues pairHits
  decide +kernel

example : (pairValues 0 1093 2).card = 0 := by
  simp [pairValues, pairHits]

-- Exponent zero contributes the pair (0,0).
example : pairHits 1 1093 2 = {(0,0)} := by
  unfold pairHits
  decide +kernel

example (L : ℕ) : (pairValues L 1093 2).card ≤ 182 := by
  have hw : Wieferich 1093 := ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩
  have h := pairValues_le_half (r := 2) hw (by decide +kernel) L
  rw [known_square_orders.1] at h
  omega
