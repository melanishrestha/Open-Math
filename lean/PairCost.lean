module

public import Gap

/-!
# Counting indices with a separate charge for zero targets

Only distinct even orders below 728 can contribute an excess over 1/728.
The resulting count is sharp for these numerical hypotheses alone.
-/

@[expose] public section

open Finset
namespace Erdos11

/-- Convert a bound of ⌊(t+1)/2⌋ pairs into a bound on the fraction of the grid.
At t = 364 the integral count matters, and t = 365 already gives
365² = 728 · 183 + 1. -/
theorem pairCost_nonzero_le {t n : ℕ} (ht : 364 ≤ t) (hn : 2 * n ≤ t + 1) :
    (n : ℚ) / (t : ℚ)^2 ≤ 1 / 728 := by
  have h : n * 728 ≤ 1 * t^2 := by
    rw [one_mul, pow_two]
    rcases ht.eq_or_lt with rfl | hl
    · omega
    · refine le_trans ?_ (Nat.mul_le_mul_left t (show 365 ≤ t by omega))
      omega
  have ht0 : 0 < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
  apply (div_le_div_iff₀ (pow_pos ht0 2) (by norm_num : (0 : ℚ) < 728)).mpr
  exact_mod_cast h

private def excessPrefix : ℕ → ℚ
  | 0 => 0
  | n + 1 => excessPrefix n + (1 / (2 * ((182 + n : ℕ) : ℚ)) - 1 / 728)

private theorem excessPrefix_eq (n : ℕ) :
    ∑ j ∈ range n, ((1 : ℚ) / (2 * ((182 + j : ℕ) : ℚ)) - 1 / 728) =
      excessPrefix n := by
  induction n with
  | zero => simp [excessPrefix]
  | succ n ih => rw [sum_range_succ, ih, excessPrefix]

/-- Exact rational computation at the two sides of the cardinality threshold. -/
theorem pairCost_excess_bounds :
    9726 / 100000 < ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) ∧
    (∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728)) < 9727 / 100000 := by
  rw [sum_Ico_eq_sum_range, excessPrefix_eq]
  decide +kernel

variable {W Z : Finset ℕ} {t : ℕ → ℕ} {c : ℕ → ℚ}

/-- Above the base cost only marked indices with order in [364,728) matter.
Their half-orders inject into [182,364). -/
theorem pairCost_sum_le (hZW : Z ⊆ W) (ht : ∀ p ∈ W, 364 ≤ t p)
    (he : ∀ p ∈ Z, 2 ∣ t p) (hi : Set.InjOn t ↑Z)
    (hz : ∀ p ∈ Z, c p ≤ 1 / (t p : ℚ))
    (hn : ∀ p ∈ W, p ∉ Z → c p ≤ 1 / 728) :
    (∑ p ∈ W, c p) ≤ (W.card : ℚ) / 728 +
      ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) := by
  let S := Z.filter fun p => t p < 728
  have hS : S ⊆ Z := filter_subset _ _
  have hhalf (p : ℕ) (hp : p ∈ S) : 2 * (t p / 2) = t p :=
    Nat.mul_div_cancel' (he p (hS hp))
  calc
    _ = (W.card : ℚ) / 728 + ∑ p ∈ W, (c p - 1 / 728) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, add_sub_cancel]
    _ ≤ (W.card : ℚ) / 728 + ∑ p ∈ S, (c p - 1 / 728) := by
      refine add_le_add_right (sum_le_sum_of_subset_of_nonpos (hS.trans hZW) ?_) _
      intro p hp hps
      apply sub_nonpos.mpr
      by_cases h : p ∈ Z
      · have hl : 728 ≤ t p := le_of_not_gt fun hlt => hps (mem_filter.mpr ⟨h,hlt⟩)
        exact (hz p h).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl))
      · exact hn p hp h
    _ ≤ _ := by
      refine add_le_add_right (sum_le_sum_of_injOn (fun p => t p / 2) ?_ ?_ ?_ ?_) _
      · intro p hp q hq h
        exact hi (hS hp) (hS hq)
          ((hhalf p hp).symm.trans ((congrArg (2 * ·) h).trans (hhalf q hq)))
      · intro k hk
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
        have hl := ht p (hZW (hS hp))
        have hu : t p < 728 := (mem_filter.mp hp).2
        exact mem_Ico.mpr (by omega)
      · intro p hp
        have hd : 2 * ((t p / 2 : ℕ) : ℚ) = t p := by exact_mod_cast hhalf p hp
        rw [hd]
        exact sub_le_sub (hz p (hS hp)) le_rfl
      · intro k hk _
        obtain ⟨hl, hu⟩ := mem_Ico.mp hk
        apply sub_nonneg.mpr
        apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < 2 * k by omega)
        · exact_mod_cast (show 2 * k ≤ 728 by omega)

/-- The strict mass requirement forces at least 415 indices. -/
theorem pairCost_card (hZW : Z ⊆ W) (ht : ∀ p ∈ W, 364 ≤ t p)
    (he : ∀ p ∈ Z, 2 ∣ t p) (hi : Set.InjOn t ↑Z)
    (hz : ∀ p ∈ Z, c p ≤ 1 / (t p : ℚ))
    (hn : ∀ p ∈ W, p ∉ Z → c p ≤ 1 / 728)
    (hm : 667 / 1000 < ∑ p ∈ W, c p) :
    415 ≤ W.card := by
  by_contra! h
  have hc : (W.card : ℚ) ≤ 414 := by exact_mod_cast (show W.card ≤ 414 by omega)
  have hs := pairCost_sum_le hZW ht he hi hz hn
  linarith only [hc, hs, hm, pairCost_excess_bounds.2]

#print axioms pairCost_nonzero_le
#print axioms pairCost_excess_bounds
#print axioms pairCost_sum_le
#print axioms pairCost_card

end Erdos11
