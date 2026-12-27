module
public import Bessel

/-!
# Weighted clique bounds for a family of projections

All edges are nonnegative real weights. The projection condition gives a
lower bound for each weighted subfamily, even when its support is small.
-/

@[expose] public section
noncomputable section
namespace Erdos11

open Finset
variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

private theorem phase_mul (z : 𝕜) (b : ℝ) :
    star (((b : 𝕜) / (‖z‖ : 𝕜)) * z) * z = ↑(b * ‖z‖) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [RCLike.star_def, map_mul, map_div₀,
    RCLike.conj_ofReal, RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul]
  have hn : (‖z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [RCLike.ofReal_mul, sq, ← mul_assoc, div_mul_cancel₀ _ hn]

private theorem norm_phase_le (z : 𝕜) {b : ℝ} (hb : 0 ≤ b) :
    ‖((b : 𝕜) / (‖z‖ : 𝕜)) * z‖ ≤ b := by
  by_cases hz : z = 0
  · simp [hz,hb]
  rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg hb, abs_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- A weighted projection estimate with an explicit diagonal term. -/
theorem weighted_projection (s : Finset ι) (v : ι → E) (u : E) (h : ι → ι → ℝ)
    (hu : ‖u‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫‖ ≤ h i j)
    (w : ℝ) (hw : ∀ i ∈ s, w ≤ ‖⟪v i, u⟫‖ ^ 2)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    w * (∑ i ∈ s, a i)^2 ≤
      (∑ i ∈ s, ∑ j ∈ s, a i * a j * h i j) + ∑ i ∈ s, a i ^ 2 := by
  classical
  let c : ι → 𝕜 := fun i ↦ ((a i : 𝕜) / (‖⟪v i, u⟫‖ : 𝕜)) * ⟪v i, u⟫
  let y : E := ∑ i ∈ s, c i • v i
  let Q := ∑ i ∈ s, a i * ‖⟪v i, u⟫‖
  have hQ : 0 ≤ Q := sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (norm_nonneg _)
  have he : ⟪y, u⟫ = (Q : 𝕜) := by
    unfold y Q
    rw [sum_inner, RCLike.ofReal_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left]
    exact phase_mul ⟪v i,u⟫ (a i)
  have hle : Q ≤ ‖y‖ := by
    have ht := norm_inner_le_norm (𝕜 := 𝕜) y u
    rw [he, RCLike.norm_ofReal, abs_of_nonneg hQ] at ht
    exact ht.trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have hroot : Real.sqrt w * ∑ i ∈ s, a i ≤ Q := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hw i hi⟩) (ha i hi)
  have hc' : ∀ i ∈ s, ‖c i‖ ≤ a i := fun i hi ↦ norm_phase_le _ (ha i hi)
  have hsq : w ≤ Real.sqrt w ^ 2 := by
    rcases le_total w 0 with h | h
    · exact h.trans (sq_nonneg _)
    · exact (Real.sq_sqrt h).symm.le
  calc
    _ ≤ (Real.sqrt w * ∑ i ∈ s, a i)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
      (sum_nonneg ha)) (hroot.trans hle) 2
    _ = ‖⟪y,y⟫‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖⟪c i • v i, c j • v j⟫‖ := by
      unfold y
      rw [sum_inner]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i _ ↦ ?_
      rw [inner_sum]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← show (∑ j ∈ s, if i = j then a j ^ 2 else (0:ℝ)) = a i ^ 2 by simp [hi], ← sum_add_distrib]
      refine sum_le_sum fun j hj ↦ ?_
      rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,← mul_assoc]
      have hb := mul_le_mul (hc' i hi) (hc' j hj) (norm_nonneg _) (ha i hi)
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl]
        have ht : ‖⟪v i, v i⟫‖ ≤ 1 :=
          (norm_inner_le_norm _ _).trans (by
            simpa using mul_self_le_mul_self (norm_nonneg _) (hv i hi))
        refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht).trans ?_
        rw [sq]
        exact hb.trans (le_add_of_nonneg_left
          (mul_nonneg (mul_nonneg (ha i hi) (ha i hi)) (hh i hi i hi)))
      · rw [ite_eq_right hij, add_zero]
        exact mul_le_mul hb (hc i hi j hj hij) (norm_nonneg _) (mul_nonneg (ha i hi) (ha j hj))

end Erdos11

#print axioms Erdos11.weighted_projection
