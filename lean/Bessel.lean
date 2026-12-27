module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A moment comparison for vectors with bounded pairwise inner products

At a fixed frequency modulo a prime, the vectors can be characters of
the lifts. The bounds below make no assumption about the vector space
beyond the inner product identities used in the proof.
-/

@[expose] public section
namespace Erdos11

open Finset
variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

private theorem gram_row (s : Finset ι) (v : ι → E) (a : ι → 𝕜) (δ : ℝ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫‖ ≤ δ)
    (i : ι) (hi : i ∈ s) :
    ‖⟪v i, ∑ j ∈ s, a j • v j⟫‖ ≤
      δ * (∑ j ∈ s, ‖a j‖) + (1 - δ) * ‖a i‖ := by
  classical
  rw [inner_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ s, (δ * ‖a j‖ + if i = j then (1 - δ) * ‖a j‖ else 0) := by
      refine sum_le_sum fun j hj ↦ ?_
      rw [inner_smul_right, norm_mul]
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl]
        have ht : ‖⟪v i, v i⟫‖ ≤ 1 := by
          apply (norm_inner_le_norm _ _).trans
          simpa using mul_self_le_mul_self (norm_nonneg _) (hv i hi)
        nlinarith only [mul_le_mul_of_nonneg_left ht (norm_nonneg (a i))]
      · rw [ite_eq_right hij, add_zero, mul_comm]
        exact mul_le_mul_of_nonneg_right (hc i hi j hj hij) (norm_nonneg _)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left hi]

private theorem gram_norm_bound (s : Finset ι) (v : ι → E) (a : ι → 𝕜) (δ : ℝ)
    (hd : 0 ≤ δ)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫‖ ≤ δ) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤
      (1 - δ + s.card * δ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  let y := ∑ i ∈ s, a i • v i
  let A := ∑ i ∈ s, ‖a i‖
  let Q := ∑ i ∈ s, ‖a i‖ ^ 2
  calc
    _ = ‖⟪y, y⟫‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    _ ≤ ∑ i ∈ s, ‖⟪a i • v i, y⟫‖ := by
      rw [show ⟪y, y⟫ = ∑ i ∈ s, ⟪a i • v i, y⟫ from sum_inner _ _ _]
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (δ * A * ‖a i‖ + (1 - δ) * ‖a i‖ ^ 2) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [inner_smul_left, norm_mul, RCLike.norm_conj]
      have h : ‖⟪v i, y⟫‖ ≤ δ * A + (1 - δ) * ‖a i‖ := gram_row s v a δ hv hc i hi
      nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (a i))]
    _ = δ * A ^ 2 + (1 - δ) * Q := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      change δ * A * A + (1 - δ) * Q = _
      ring
    _ ≤ _ := by
      have ht : A ^ 2 ≤ s.card * Q := sq_sum_le_card_mul_sum_sq
      change _ ≤ _ * Q
      nlinarith only [mul_le_mul_of_nonneg_left ht hd]

/-- The finite family bound, applied later to the indices above a threshold. -/
theorem bessel_subset (s : Finset ι) (v : ι → E) (u : E) (δ : ℝ)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫‖ ≤ δ) :
    ∑ i ∈ s, ‖⟪v i, u⟫‖ ^ 2 ≤ 1 - δ + s.card * δ := by
  let a : ι → 𝕜 := fun i ↦ ⟪v i, u⟫
  let y := ∑ i ∈ s, a i • v i
  let Q := ∑ i ∈ s, ‖a i‖ ^ 2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hEq : ⟪y, u⟫ = (Q : 𝕜) := by
    unfold y Q a
    rw [sum_inner, RCLike.ofReal_sum]
    exact sum_congr rfl fun i _ ↦ by
      rw [inner_smul_left, RCLike.conj_mul, RCLike.ofReal_pow]
  have hle : Q ≤ ‖y‖ := by
    have h := norm_inner_le_norm (𝕜 := 𝕜) y u
    rw [hEq, RCLike.norm_ofReal, abs_of_nonneg hQ] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg y) hu)
  have hb : Q ^ 2 ≤ (1 - δ + s.card * δ) * Q :=
    (pow_le_pow_left₀ hQ hle 2).trans (gram_norm_bound s v a δ hd hv hc)
  rcases hQ.eq_or_lt with h|h
  · change Q ≤ _
    rw [← h]
    exact add_nonneg (sub_nonneg.mpr hd1) (mul_nonneg (Nat.cast_nonneg _) hd)
  rw [sq] at hb
  exact le_of_mul_le_mul_right hb h


/-- The square excess above the coherence can be summed without a cardinality loss. -/
theorem bessel_excess (s : Finset ι) (v : ι → E) (u : E) (δ : ℝ)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫‖ ≤ δ) :
    ∑ i ∈ s, max (‖⟪v i, u⟫‖ ^ 2 - δ) 0 ≤ 1 - δ := by
  let S := s.filter fun i ↦ δ < ‖⟪v i, u⟫‖ ^ 2
  have hs : S ⊆ s := filter_subset _ _
  have hb := bessel_subset S v u δ hd hd1 hu (fun i hi ↦ hv i (hs hi))
    (fun i hi j hj ↦ hc i (hs hi) j (hs hj))
  calc
    _ = ∑ i ∈ S, (‖⟪v i, u⟫‖ ^ 2 - δ) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : δ < ‖⟪v i, u⟫‖ ^ 2
      · rw [ite_eq_left hi, max_eq_left (sub_nonneg.mpr hi.le)]
      · rw [ite_eq_right hi, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      exact sub_le_iff_le_add.mpr hb

private theorem moment_excess {x d B : ℝ} (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hxB : x ≤ B) :
    x ^ 3 ≤ d * x ^ 2 + B * max (x ^ 2 - d ^ 2) 0 := by
  rcases le_total x d with h|h
  · rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hx h 2)), mul_zero,
      add_zero, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · have hz := sub_nonneg.mpr (pow_le_pow_left₀ hd h 2)
    rw [max_eq_left hz]
    have h₁ := mul_le_mul_of_nonneg_right hxB hz
    have h₂ := mul_nonneg (mul_nonneg hx hd) (sub_nonneg.mpr h)
    nlinarith only [h₁, h₂]

/-- Cubic moment for an arbitrary finite family, including one lifted frequency fibre. -/
theorem bessel_cubic (s : Finset ι) (v : ι → E) (u : E) (d B : ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hB : 0 ≤ B) (hu : ‖u‖ ≤ 1)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫‖ ≤ d ^ 2)
    (hh : ∀ i ∈ s, ‖⟪v i, u⟫‖ ≤ B) :
    ∑ i ∈ s, ‖⟪v i, u⟫‖ ^ 3 ≤
      d * (∑ i ∈ s, ‖⟪v i, u⟫‖ ^ 2) + B * (1 - d ^ 2) := by
  have hdd : d ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hd hd1 2
  have he := bessel_excess s v u (d ^ 2) (sq_nonneg _) hdd hu hv hc
  apply le_trans (b := ∑ i ∈ s,
    (d * ‖⟪v i, u⟫‖ ^ 2 + B * max (‖⟪v i, u⟫‖ ^ 2 - d ^ 2) 0))
  · exact sum_le_sum fun i hi ↦ moment_excess hd (norm_nonneg _) (hh i hi)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hB)


/-- A recurrence for higher moments, with one exceptional direction per family. -/
theorem bessel_moment (s : Finset ι) (v : ι → E) (u : E) (δ B : ℝ) (r : ℕ)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hB : 0 ≤ B) (hu : ‖u‖ ≤ 1)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖⟪v i, v j⟫‖ ≤ δ)
    (hh : ∀ i ∈ s, ‖⟪v i, u⟫‖ ≤ B) :
    ∑ i ∈ s, ‖⟪v i, u⟫‖ ^ (r + 2) ≤
      δ * (∑ i ∈ s, ‖⟪v i, u⟫‖ ^ r) + B ^ r * (1 - δ) := by
  have he := bessel_excess s v u δ hd hd1 hu hv hc
  apply le_trans (b := ∑ i ∈ s,
    (δ * ‖⟪v i, u⟫‖ ^ r + B ^ r * max (‖⟪v i, u⟫‖ ^ 2 - δ) 0))
  · refine sum_le_sum fun i hi ↦ ?_
    rw [pow_add, mul_comm δ, ← sub_le_iff_le_add', ← mul_sub]
    refine le_trans (mul_le_mul_of_nonneg_left (le_max_left _ 0) (pow_nonneg (norm_nonneg _) _)) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hh i hi) _)
      (le_max_right _ _)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (pow_nonneg hB _))


end Erdos11

#print axioms Erdos11.bessel_subset
#print axioms Erdos11.bessel_excess
#print axioms Erdos11.bessel_cubic
#print axioms Erdos11.bessel_moment
