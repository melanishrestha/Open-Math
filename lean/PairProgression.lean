module

public import OrderCount

/-!
# Two-power covers from a fixed progression

Doubling each shift rules out the prime two while keeping the original step.
Counting prime squares then gives a step bound with separate allowances for
1093 and 3511.
-/

@[expose] public section

namespace Erdos11
open Finset

/-- Every odd prime in this cover has square dividing the given step.
Only the initial term is assumed odd. -/
theorem two_progression_cover {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d * t)) :
    ∃ P, OddPrimes P ∧ (∀ p ∈ P, p ^ 2 ∣ d) ∧
      ∃ r, SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r := by
  let f := fun ij : ℕ × ℕ => 2 * (2 ^ ij.1 + 2 ^ ij.2)
  have hav : ∀ t : ℕ, Avoids f (a + d * t) := by
    rintro t ⟨i, j⟩ k hk he
    apply h t
    refine ⟨k, i + 1, j + 1, hk, ?_⟩
    rw [he, add_assoc, pow_succ', pow_succ', ← mul_add]
  have hh := (avoids_progression_iff f a hd).mp hav
  let P := d.primeFactors.filter (fun p => Odd p ∧ p ^ 2 ∣ d)
  have hp : OddPrimes P := fun _ h =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  refine ⟨P, hp, fun _ h => (mem_filter.mp h).2.2, fun p => (a + p ^ 2) / 2, ?_⟩
  intro ij
  obtain ⟨p, hprime, hdiv, hm⟩ := hh ij
  have ho : Odd p := by
    apply hprime.odd_of_ne_two
    rintro rfl
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
      ((hm.dvd_iff (by decide : 2 ∣ (2 : ℕ) ^ 2)).mp (dvd_mul_right 2 _))
  have hpd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hmem : p ∈ P := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpd, hd.ne'⟩, ho, hdiv⟩
  refine ⟨p, hmem, ?_⟩
  have ho2 : Odd (p ^ 2) := ho.pow
  apply Nat.ModEq.cancel_left_of_coprime ho2.coprime_two_right
  rw [Nat.mul_div_cancel' (ha.add_odd ho2).two_dvd]
  exact Nat.modEq_add_modulus_iff.mpr hm

/-- Each square contributes a factor exceeding ten to the tenth power,
except for 1093 and 3511, whose squares exceed ten to powers six and seven.
The two deductions apply only to primes present in the set. -/
theorem wieferich_step_gt_exact {d : ℕ} (hd : 0 < d) {W : Finset ℕ}
    (hw : ∀ p ∈ W, Wieferich p) (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hne : W.Nonempty) :
    10 ^ (W.card * 10 - (if 1093 ∈ W then 4 else 0) - (if 3511 ∈ W then 3 else 0)) < d := by
  let w := fun p : ℕ => if p = 1093 then 6 else if p = 3511 then 7 else 10
  have hsq (p : ℕ) (hp : p ∈ W) : 10 ^ w p < p ^ 2 := by
    by_cases h1 : p = 1093
    · subst p
      decide
    by_cases h2 : p = 3511
    · subst p
      decide
    rw [show w p = 10 by simp [w, h1, h2]]
    exact Nat.pow_lt_pow_left (wieferich_gt (hw p hp) h1 h2) (by decide : 2 ≠ 0)
  have hsum : (∑ p ∈ W, w p) + (∑ p ∈ W, if p = 1093 then 4 else 0) +
      (∑ p ∈ W, if p = 3511 then 3 else 0) = W.card * 10 := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p _ => ?_
    unfold w
    split_ifs <;> omega
  rw [sum_ite_eq', sum_ite_eq'] at hsum
  calc
    _ = 10 ^ (∑ p ∈ W, w p) := by congr 1; omega
    _ = ∏ p ∈ W, 10 ^ w p := (prod_pow_eq_pow_sum W w 10).symm
    _ < ∏ p ∈ W, p ^ 2 := prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity) hsq hne
    _ ≤ d := Nat.le_of_dvd hd (prime_sq_product W (fun p hp => (hw p hp).1) hdiv)

/-- Even when both small primes occur, their squares contribute over
thirteen powers of ten together. -/
theorem wieferich_step_gt_of_card {d : ℕ} (hd : 0 < d) {W : Finset ℕ}
    (hw : ∀ p ∈ W, Wieferich p) (hdiv : ∀ p ∈ W, p ^ 2 ∣ d)
    {N : ℕ} (hN : 2 ≤ N) (hc : N ≤ W.card) :
    10 ^ ((N - 2) * 10 + 13) < d := by
  refine lt_of_le_of_lt ?_ (wieferich_step_gt_exact hd hw hdiv (card_pos.mp (by omega)))
  apply Nat.pow_le_pow_right (by decide)
  split_ifs <;> omega

theorem wieferich_step_gt_415 {d : ℕ} (hd : 0 < d) {W : Finset ℕ}
    (hw : ∀ p ∈ W, Wieferich p) (hdiv : ∀ p ∈ W, p ^ 2 ∣ d)
    (hc : 415 ≤ W.card) : 10 ^ 4142 < d := by
  refine lt_of_le_of_lt ?_ (wieferich_step_gt_of_card hd hw hdiv (by decide) hc)
  apply Nat.pow_le_pow_right (by decide)
  decide

#print axioms two_progression_cover
#print axioms wieferich_step_gt_exact
#print axioms wieferich_step_gt_of_card
#print axioms wieferich_step_gt_415

end Erdos11
