module

public import Erdos11
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# A power-of-two primality test for long patterns

A single modular power establishes primality of the successful difference.
The bound is chosen so that counting all residues suffices.
-/

@[expose] public section
namespace Erdos11

open Mathlib.Tactic.Primality

/-- A large power-of-two order modulo every divisor rules out a proper factor. -/
theorem power_test_prime {n z r : ℕ} (hn : 1 < n) (ho : n%2 = 1)
    (hb : n < (2^(r+1))^2) (ht : powMod z (2^r) n = n-1) : n.Prime := by
  by_contra h
  let q := n.minFac
  have hd : q ∣ n := Nat.minFac_dvd n
  have hp : q.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hq : 2 < q := by
    have h2 := hp.two_le
    by_contra! hle
    have he : q = 2 := by omega
    rw [he] at hd
    omega
  have hne : NeZero q := ⟨by omega⟩
  have hneg : (z : ZMod q)^(2^r : ℕ) = -1 := by
    rw [powMod_def] at ht
    have eq : z^(2^r : ℕ) ≡ n-1 [MOD n] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (show n-1 < n by omega)]
      exact ht
    rw [← Nat.cast_pow, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (eq.of_dvd hd),
      Nat.cast_pred (by omega : 0 < n), (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_sub]
  have hfull : (z : ZMod q) ^ (2^(r+1) : ℕ) = 1 := by
    rw [pow_succ, pow_mul, hneg, neg_one_sq]
  have horder : orderOf (z : ZMod q) = 2^(r+1) := by
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_of_pow_eq_one hfull)
    by_cases hh : j = r+1
    · exact hh ▸ he
    have hdv : orderOf (z : ZMod q) ∣ (2:ℕ)^r := by
      rw [he]
      exact Nat.pow_dvd_pow 2 (by omega)
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hdv
    have h2 : q ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat, ← one_add_one_eq_two]
      calc
        (1 : ZMod q) + 1 = (z : ZMod q) ^ (2^r : ℕ) + 1 := by rw [h1]
        _ = 0 := by rw [hneg, neg_add_cancel]
    exact False.elim ((Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq) h2)
  have hle := orderOf_le_card_univ (x := (z : ZMod q))
  rw [ZMod.card, horder] at hle
  exact (not_le_of_gt hb) ((Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < n) h))

end Erdos11

#print axioms Erdos11.power_test_prime
