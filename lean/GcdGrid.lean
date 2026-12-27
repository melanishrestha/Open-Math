module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# GCD weights on a square grid

Writing a pair as `(di,dj)` with `d = gcd m n` cancels the squared gcd.
Dropping coprimality leaves at most `⌊M / max i j⌋` copies of each weight.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

private theorem gcd_grid_reindex (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      ∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M,
        (↑(M / max i j) : ℝ) * (1 / i * (1 / j)) := by
  let S := Icc 1 M ×ˢ Icc 1 M
  let T := S.sigma (fun p ↦ Icc 1 (M / max p.1 p.2))
  let f : ℕ × ℕ → (Σ _ : ℕ × ℕ, ℕ) := fun p ↦
    let d := p.1.gcd p.2
    ⟨(p.1 / d, p.2 / d), d⟩
  let g : (Σ _ : ℕ × ℕ, ℕ) → ℕ × ℕ := fun q ↦ (q.2 * q.1.1, q.2 * q.1.2)
  let w : (Σ _ : ℕ × ℕ, ℕ) → ℝ := fun q ↦ 1 / q.1.1 * (1 / q.1.2)
  have left : Function.LeftInverse g f := by
    rintro ⟨m,n⟩
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n))
  have sub : S.image f ⊆ T := by
    intro q hq
    obtain ⟨⟨m,n⟩, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hm, hn⟩ := mem_product.mp hp
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    have hd := Nat.gcd_pos_of_pos_left n hm₁
    have hi := Nat.div_pos (Nat.gcd_le_left n hm₁) hd
    have hj := Nat.div_pos (Nat.gcd_le_right m hn₁) hd
    refine mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.div_le_self _ _).trans hm₂⟩,
      mem_Icc.mpr ⟨hj, (Nat.div_le_self _ _).trans hn₂⟩⟩,
      mem_Icc.mpr ⟨hd, (Nat.le_div_iff_mul_le (lt_max_of_lt_left hi)).mpr ?_⟩⟩
    change m.gcd n * max (m / m.gcd n) (n / m.gcd n) ≤ M
    rw [← Nat.mul_max_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left m n),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
    exact max_le hm₂ hn₂
  calc
    _ = ∑ q ∈ S.image f, w q := by
      rw [sum_image left.injective.injOn, ← sum_product']
      refine sum_congr rfl ?_
      rintro ⟨m,n⟩ hp
      have hm := (mem_Icc.mp (mem_product.mp hp).1).1
      have hd : 0 < (m.gcd n : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left n hm)
      have hi : ((m / m.gcd n : ℕ) : ℝ) = m / (m.gcd n : ℝ) := by
        rw [eq_div_iff hd.ne']
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
      have hj : ((n / m.gcd n : ℕ) : ℝ) = n / (m.gcd n : ℝ) := by
        rw [eq_div_iff hd.ne']
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
      simp only [w, f, hi, hj, one_div, inv_div, div_mul_div_comm, sq]
    _ ≤ ∑ q ∈ T, w q := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold w; positivity)
    _ = _ := by
      unfold T S
      rw [sum_sigma, sum_product]
      simp only [w, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- A direct estimate obtained by forgetting the dependence of the gcd range on the pair. -/
theorem gcd_grid_le_harmonic (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      (M : ℝ) * (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^2 := by
  refine (gcd_grid_reindex M).trans ?_
  rw [sq, sum_mul, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by positivity)

/-- The elementary estimate for the harmonic sum, also valid at zero. -/
theorem grid_harmonic_le_log (M : ℕ) :
    (∑ i ∈ Icc 1 M, (1 : ℝ) / i) ≤ 1 + Real.log M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos M)]
    by_cases hM : M = 0
    · simp [hM]
    have hm : 0 < (M : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) / (M + 1) by positivity)
    rw [Real.log_div hm.ne' (by positivity)] at h
    have he : (M : ℝ) / (M + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by
      field_simp
      ring
    rw [he] at h
    push_cast
    linarith only [ih, h]

theorem gcd_grid_le_log (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      (M : ℝ) * (1 + Real.log M)^2 :=
  (gcd_grid_le_harmonic M).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (grid_harmonic_le_log M) 2)
    (Nat.cast_nonneg _))

private def gridTerm (i j : ℕ) : ℝ :=
  1 / (max i j : ℕ) * (1 / i * (1 / j))

private theorem gridTerm_step (M : ℕ) :
    (∑ i ∈ Icc 1 (M+1), ∑ j ∈ Icc 1 (M+1), gridTerm i j) =
      (∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M, gridTerm i j) +
      (2 * (∑ i ∈ Icc 1 M, (1 : ℝ) / i) / ((M : ℝ) + 1)^2 +
        1 / ((M : ℝ) + 1)^3) := by
  have col : (∑ i ∈ Icc 1 M, gridTerm i (M+1)) =
      (∑ i ∈ Icc 1 M, (1 : ℝ) / i) * (1 / ((M : ℝ) + 1)^2) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [gridTerm, max_eq_right ((mem_Icc.mp hi).2.trans (Nat.le_succ M))]
    push_cast
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have swap (i : ℕ) : gridTerm (M+1) i = gridTerm i (M+1) := by
    rw [gridTerm, gridTerm, max_comm, mul_comm (1 / (↑(M+1) : ℝ)) (1 / i)]
  simp_rw [sum_Icc_succ_top (Nat.succ_pos M)]
  rw [sum_add_distrib, col, sum_congr rfl (fun i _ ↦ swap i), col, gridTerm, max_self,
    Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private theorem gridTerm_tail_step (x H : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ H) :
    (2 * H / (x+1)^2 + 1 / (x+1)^3) + 6 * (H + 1 / (x+1) + 1) / (3*(x+1)+1) ≤
      6 * (H + 1) / (3*x+1) := by
  field_simp
  linarith only [show 0 ≤ 2*H*(x+1)*(3*x+5) + 3*x^2 + 9*x + 8 by positivity]

/-- Each shell is paid for by the decrease in the explicit remainder term. -/
private theorem gridTerm_with_tail (M : ℕ) (hm : 1 ≤ M) :
    (∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M, gridTerm i j) +
      6 * ((∑ i ∈ Icc 1 M, (1 : ℝ) / i) + 1) / (3*M+1) ≤ 4 := by
  induction M, hm using Nat.le_induction with
  | base => norm_num [gridTerm]
  | succ M _ ih =>
    rw [gridTerm_step, sum_Icc_succ_top (Nat.succ_pos M), Nat.cast_add, Nat.cast_one, add_assoc]
    exact (add_le_add_right (gridTerm_tail_step M _ (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ ↦ by positivity)) _).trans ih

/-- The full gcd-weighted square has linear growth, including the empty grid. -/
theorem gcd_grid_le_four_mul (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      4 * (M : ℝ) := by
  by_cases hm : M = 0
  · simp [hm]
  have h := gridTerm_with_tail M (Nat.one_le_iff_ne_zero.mpr hm)
  refine (gcd_grid_reindex M).trans ?_
  calc
    _ ≤ (M : ℝ) * (∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M, gridTerm i j) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      rw [gridTerm, ← mul_assoc (M : ℝ), mul_one_div (M : ℝ)]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
    _ ≤ 4 * (M : ℝ) := by
      rw [mul_comm 4]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (Nat.cast_nonneg _)
      have hs : 0 ≤ ∑ i ∈ Icc 1 M, (1 : ℝ) / i := sum_nonneg fun _ _ ↦ by positivity
      exact le_add_of_nonneg_right (by positivity)

end Erdos11
end

#print axioms Erdos11.gcd_grid_le_harmonic
#print axioms Erdos11.grid_harmonic_le_log
#print axioms Erdos11.gcd_grid_le_log
#print axioms Erdos11.gcd_grid_le_four_mul
