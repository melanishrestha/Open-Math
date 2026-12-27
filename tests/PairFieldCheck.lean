import PairField
import Mathlib.Tactic.NormNum.Prime

open Erdos11
set_option autoImplicit false

#print axioms wieferich_prime_order_eq
#print axioms wieferich_isUnit_pow_sub_pow
#print axioms wieferich_hit_isUnit_or_zero
#print axioms wieferich_squareOrder_le
#print axioms wieferich_squareOrder_succ_ne_zero

private theorem w1093 : Wieferich 1093 :=
  ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩

private theorem w3511 : Wieferich 3511 :=
  ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩

-- Both parities of order occur.
example : orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod 3511) = 1755 :=
  ⟨(wieferich_prime_order_eq w1093).trans known_square_orders.1,
    (wieferich_prime_order_eq w3511).trans known_square_orders.2⟩

-- Two exponents on opposite sides of a period boundary.
example : IsUnit ((2 : ZMod (1093 ^ 2)) ^ 363 - 2 ^ 364) := by
  apply wieferich_isUnit_pow_sub_pow w1093
  rw [known_square_orders.1]
  decide

-- Use divisibility by the prime alone to establish cancellation modulo its square.
example : 2 ^ 182 + 2 ^ 0 ≡ 0 [MOD 1093 ^ 2] := by
  apply (wieferich_hit_isUnit_or_zero w1093 (i := 182) (j := 0) (Nat.ModEq.refl _)).resolve_left
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow w1093.1 (by decide)]
  decide +kernel

-- The unit branch at exponent zero, with a target outside the first period.
example : IsUnit ((3511 ^ 2 + 2 : ℕ) : ZMod (3511 ^ 2)) := by
  have hit : 2 ^ 0 + 2 ^ 0 ≡ 3511 ^ 2 + 2 [MOD 3511 ^ 2] := by decide
  exact (wieferich_hit_isUnit_or_zero w3511 hit).resolve_right (by decide)

-- A forbidden nonunit target for arbitrary exponents.
example (i j : ℕ) : ¬ 2 ^ i + 2 ^ j ≡ 1093 [MOD 1093 ^ 2] := by
  intro h
  have hu := (wieferich_hit_isUnit_or_zero w1093 h).resolve_right (by decide)
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow w1093.1 (by decide)).mp hu dvd_rfl

-- The Wieferich hypothesis matters already at the odd prime 3.
example : 2 ^ 0 + 2 ^ 1 ≡ 3 [MOD 3 ^ 2] ∧
    ¬ (IsUnit ((3 : ℕ) : ZMod (3 ^ 2)) ∨ 3 ≡ 0 [MOD 3 ^ 2]) := by
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3) (by decide)]
  decide

example (p : ℕ) (hw : Wieferich p) :
    squareOrder p + 1 ≤ p ∧ ((squareOrder p + 1 : ℕ) : ZMod (p ^ 2)) ≠ 0 := by
  refine ⟨?_, wieferich_squareOrder_succ_ne_zero hw⟩
  have hle := wieferich_squareOrder_le hw
  have hp := hw.1.one_lt
  omega
