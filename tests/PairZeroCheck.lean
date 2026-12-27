import PairZero
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
open Finset Erdos11

#print axioms pair_zero_half_period
#print axioms pair_zero_iff_half_period
#print axioms pair_residue_card
#print axioms pair_half_period_card
#print axioms pair_zero_card

-- The offset works when i < j and when the smaller exponent is zero.
example : ∃ k, squareOrder 3 = 2 * k ∧ 0 ≡ 9 + k [MOD 2 * k] :=
  pair_zero_half_period Nat.prime_three (by decide) (by decide)

-- No exponent can cancel itself.
example {p i : ℕ} (hp : p.Prime) (ho : Odd p) :
    ¬ 2 ^ i + 2 ^ i ≡ 0 [MOD p ^ 2] := by
  intro h
  obtain ⟨k, hk, he⟩ := pair_zero_half_period hp ho h
  have hd : 2 * k ∣ k := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_left_cancel' i (by rw [Nat.add_zero]; exact he.symm)
  have := squareOrder_pos hp ho
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd

-- The complete-period estimate also covers an empty range.
example {k L : ℕ} (hd : 2 * k ∣ L) :
    #{a ∈ range L ×ˢ range L | a.1 ≡ a.2 + k [MOD 2 * k]} * (2 * k) ≤ L ^ 2 :=
  (pair_half_period_card hd).le

example : #{a ∈ range 0 ×ˢ range 0 | a.1 ≡ a.2 + 0 [MOD 2 * 0]} * (2 * 0) = 0 ^ 2 :=
  pair_half_period_card (dvd_zero _)

-- Direct numerical check of the two complete periods for p = 3.
example : #{a ∈ range 12 ×ˢ range 12 | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD 3 ^ 2]} = 24 := by
  decide +kernel

-- The two classical Wieferich orders have opposite parities.
example : #{a ∈ range 728 ×ˢ range 728 | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD 1093 ^ 2]} = 1456 := by
  have h := pair_zero_card (p := 1093) (L := 728) (by norm_num)
    (by decide) (by rw [known_square_orders.1]; decide)
  rw [known_square_orders.1, ite_eq_left (by decide : 2 ∣ 364)] at h
  exact (show ∀ n : ℕ, n * 364 = 728 ^ 2 → n = 1456 by omega) _ h

example (i j : ℕ) : ¬ 2 ^ i + 2 ^ j ≡ 0 [MOD 3511 ^ 2] := by
  intro h
  obtain ⟨k, hk, _⟩ := pair_zero_half_period (by norm_num) (by decide) h
  rw [known_square_orders.2] at hk
  omega

example {p L : ℕ} (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) :
    #{a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} * squareOrder p ≤ L ^ 2 := by
  rw [pair_zero_card hp ho hd]
  split <;> simp
