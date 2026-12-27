module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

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
end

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
end
end

@[expose] public section
noncomputable section
namespace Erdos11

open Finset
variable {ι α : Type*}

private def pairMass (s : Finset ι) (h : ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, a i * a j * h i j

private def Projections (s : Finset ι) (h : ι → ι → ℝ) (w : ℝ) : Prop :=
  ∀ a : ι → ℝ, (∀ i ∈ s, 0 ≤ a i) →
    w * (∑ i ∈ s, a i) ^ 2 ≤ pairMass s h a + ∑ i ∈ s, a i ^ 2

private theorem commonExtension (s : Finset ι) (h : ι → ι → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hp : Projections s h w)
    (t : Finset α) (u : α → ℝ) (a : α → ι → ℝ) (B : ℝ)
    (hu : ∀ k ∈ t, 0 ≤ u k)
    (ha : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ a k i)
    (hb : ∀ k ∈ t, ∀ i ∈ s, a k i ≤ B) :
    w * (∑ k ∈ t, u k * ∑ i ∈ s, a k i) ^ 2 ≤ (∑ k ∈ t, u k) *
      ((∑ k ∈ t, u k * pairMass s h (a k)) +
       B * ∑ k ∈ t, u k * ∑ i ∈ s, a k i) := by
  let r := fun k ↦ ∑ i ∈ s, a k i
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul t
    (r := fun k ↦ u k * r k) (g := fun k ↦ u k * (r k)^2) hu
    (fun k hk ↦ mul_nonneg (hu k hk) (sq_nonneg _)) (fun k _ ↦ by exact le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left hc hw).trans ?_
  rw [mul_left_comm w]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hu)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k hk ↦ ?_
  have hdiag : ∑ i ∈ s, (a k i)^2 ≤ B * r k := by
    unfold r
    rw [mul_sum]
    exact sum_le_sum fun i hi ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb k hk i hi) (ha k hk i hi)
  have hl : w * (r k)^2 ≤ pairMass s h (a k) + B * r k :=
    (hp (a k) (ha k hk)).trans (add_le_add le_rfl hdiag)
  rw [mul_left_comm w, mul_left_comm B, ← mul_add]
  exact mul_le_mul_of_nonneg_left hl (hu k hk)

private def c₂ (s : Finset ι) (h : ι → ι → ℝ) : ℝ := ∑ i ∈ s, ∑ j ∈ s, h i j
private def c₃ (s : Finset ι) (h : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, h i j * ∑ k ∈ s, h i k * h j k

def fourCliqueMass (s : Finset ι) (h : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, h i j * ∑ k ∈ s, ∑ l ∈ s,
    (h i k * h j k) * (h i l * h j l) * h k l

private theorem recurrence (s : Finset ι) (h : ι → ι → ℝ) (w D : ℝ)
    (hw : 0 ≤ w) (hp : Projections s h w)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, h i j ≤ D) :
    w * (s.card : ℝ)^2 ≤ c₂ s h + s.card ∧
    w * (c₂ s h)^2 ≤ s.card * (c₃ s h + D * c₂ s h) ∧
    w * (c₃ s h)^2 ≤ c₂ s h * (fourCliqueMass s h + D^2 * c₃ s h) := by
  refine ⟨?_,?_,?_⟩
  · simpa [pairMass,c₂] using hp (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  · have h1 := commonExtension s h w hw hp s (fun _ ↦ 1) h D
      (fun _ _ ↦ zero_le_one) hh hd
    have he : ∑ k ∈ s, pairMass s h (h k) = c₃ s h := by
      unfold c₃ pairMass
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    simpa only [one_mul,he,sum_const,nsmul_eq_mul,mul_one,c₂] using h1
  · have h1 := commonExtension s h w hw hp (s ×ˢ s) (fun k ↦ h k.1 k.2)
      (fun k i ↦ h k.1 i * h k.2 i) (D^2)
      (fun k hk ↦ hh k.1 (mem_product.mp hk).1 k.2 (mem_product.mp hk).2)
      (fun k hk i hi ↦ mul_nonneg (hh _ (mem_product.mp hk).1 i hi)
        (hh _ (mem_product.mp hk).2 i hi))
      (fun k hk i hi ↦ by
        rw [sq]
        exact mul_le_mul (hd _ (mem_product.mp hk).1 i hi)
          (hd _ (mem_product.mp hk).2 i hi) (hh _ (mem_product.mp hk).2 i hi)
          ((hh _ (mem_product.mp hk).1 i hi).trans (hd _ (mem_product.mp hk).1 i hi)))
    simpa only [sum_product, pairMass,c₃,c₂,fourCliqueMass] using h1

private theorem clique_scalar {w D M x y z : ℝ}
    (hw : 0 ≤ w) (hM : 0 < M) (hD : 0 ≤ D) (hx : x ≤ D * M ^ 2)
    (h2 : w * M ^ 2 ≤ x + M)
    (h3 : w * x ^ 2 ≤ M * (y + D * x))
    (h4 : w * y ^ 2 ≤ x * (z + D ^ 2 * y)) :
    w * M ≤ 2 ∨ M * w ^ 3 ≤ 16 * D ^ 2 ∨ M ^ 4 * w ^ 6 ≤ 4 * z := by
  rcases le_or_gt (w * M) 2 with h|h
  · exact Or.inl h
  right
  rcases le_or_gt (M * w ^ 3) (16 * D ^ 2) with e|e
  · exact Or.inl e
  right
  have hw' : 0 < w := by
    by_contra! t
    have := mul_nonpos_of_nonpos_of_nonneg t hM.le
    linarith
  have hd : w ≤ 2 * D := by
    apply le_of_mul_le_mul_right _ (pow_pos hM 2)
    nlinarith only [h2, hx, mul_lt_mul_of_pos_right h hM]
  have e2 : 8 * D < M * w ^ 2 := by
    apply lt_of_mul_lt_mul_right _ hw
    nlinarith only [e, mul_le_mul_of_nonneg_left hd hD]
  have e1 : 4 < M * w := by
    apply lt_of_mul_lt_mul_right _ hw
    nlinarith only [e2, hd]
  have X : 3 / 4 * M ^ 2 * w ≤ x := by
    nlinarith only [h2,mul_lt_mul_of_pos_right e1 hM]
  have xp : 0 < x :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (pow_pos hM _)) hw') X
  have Y : 5 / 8 * M * w ^ 2 * x ≤ y := by
    apply le_of_mul_le_mul_left _ hM
    nlinarith only [h3,mul_le_mul_of_nonneg_right X (mul_nonneg hw xp.le),
      mul_lt_mul_of_pos_right e2 (mul_pos hM xp)]
  have yp : 0 < y :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num) hM) (pow_pos hw' _)) xp) Y
  have Z : 9 / 16 * M * w ^ 3 * y ≤ z := by
    apply le_of_mul_le_mul_left _ xp
    nlinarith only [h4,mul_le_mul_of_nonneg_right Y (mul_nonneg hw yp.le),
      mul_lt_mul_of_pos_right e (mul_pos xp yp)]
  have X' := mul_le_mul_of_nonneg_left X
    (mul_nonneg (mul_nonneg hM.le hM.le) (pow_nonneg hw 5))
  have Y' := mul_le_mul_of_nonneg_left Y (mul_nonneg hM.le (pow_nonneg hw 3))
  nlinarith only [Z,X',Y',mul_nonneg (pow_nonneg hM.le 4) (pow_nonneg hw 6)]

theorem four_clique_rank (s : Finset ι) (hs : s.Nonempty) (h : ι → ι → ℝ)
    (w D : ℝ) (hw : 0 ≤ w)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, h i j ≤ D)
    (hp : ∀ a : ι → ℝ, (∀ i ∈ s, 0 ≤ a i) →
      w * (∑ i ∈ s, a i) ^ 2 ≤
        (∑ i ∈ s, ∑ j ∈ s, a i * a j * h i j) + ∑ i ∈ s, a i ^ 2) :
    w * s.card ≤ 2 ∨ s.card * w ^ 3 ≤ 16 * D ^ 2 ∨
    (s.card : ℝ) ^ 4 * w ^ 6 ≤ 4 * fourCliqueMass s h := by
  have hm : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hi : 0 ≤ D := by
    obtain ⟨i,hi⟩ := hs
    exact (hh i hi i hi).trans (hd i hi i hi)
  have hcap : c₂ s h ≤ D * s.card ^ 2 := by
    calc
      _ ≤ ∑ _ ∈ s, ∑ _ ∈ s, D :=
        sum_le_sum fun i hi ↦ sum_le_sum (hd i hi)
      _ = _ := by rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]; ring
  obtain ⟨h2,h3,h4⟩ := recurrence s h w D hw hp hh hd
  exact clique_scalar hw hm hi hcap h2 h3 h4

theorem four_clique_projections {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (u : E) (h : ι → ι → ℝ)
    (hu : ‖u‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖inner 𝕜 (v i) (v j)‖ ≤ h i j)
    (w D : ℝ) (hw : 0 ≤ w) (hd : ∀ i ∈ s, ∀ j ∈ s, h i j ≤ D)
    (hp : ∀ i ∈ s, w ≤ ‖inner 𝕜 (v i) u‖ ^ 2) :
    w * s.card ≤ 2 ∨ s.card * w ^ 3 ≤ 16 * D ^ 2 ∨
    (s.card : ℝ) ^ 4 * w ^ 6 ≤ 4 * fourCliqueMass s h :=
  four_clique_rank s hs h w D hw hh hd (weighted_projection s v u h hu hv hh hc w hp)

end Erdos11

#print axioms Erdos11.four_clique_rank
#print axioms Erdos11.four_clique_projections
end
end

@[expose] public section
noncomputable section
namespace Erdos11

open Finset WithLp
open scoped ComplexConjugate

variable {N m : ℕ} [NeZero N] [NeZero m]

def cyclicSum (μ : ZMod N → ℝ) (a : ZMod N) : ℂ :=
  ∑ x, (μ x : ℂ) * ZMod.stdAddChar (a * x)

private def phase (μ : ZMod N → ℝ) (a : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  toLp 2 (fun x ↦ (√(μ x) : ℂ) * ZMod.stdAddChar (-a * x))

private theorem phase_inner (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (a b : ZMod N) :
    inner ℂ (phase μ a) (phase μ b) = cyclicSum μ (a - b) := by
  rw [PiLp.inner_apply]
  unfold cyclicSum
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [phase, ofLp_toLp, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hu : ‖ZMod.stdAddChar (-a * x)‖ = 1 := Circle.norm_coe _
  have hs : (√(μ x) : ℂ) ^ 2 = (μ x : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hp x)
  rw [← Complex.inv_eq_conj hu,
    show (a - b) * x = -b * x - -a * x by ring,
    AddChar.map_sub_eq_div, div_eq_mul_inv]
  linear_combination (ZMod.stdAddChar (-b * x) * (ZMod.stdAddChar (-a * x))⁻¹) * hs

private theorem cyclic_zero (μ : ZMod N → ℝ) (hm : ∑ x, μ x = 1) :
    cyclicSum μ 0 = 1 := by
  simp only [cyclicSum, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
    hm, Complex.ofReal_one]

private theorem phase_norm (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (a : ZMod N) : ‖phase μ a‖ ≤ 1 := by
  have he := inner_self_eq_norm_sq (𝕜 := ℂ) (phase μ a)
  rw [phase_inner μ hp, sub_self, cyclic_zero μ hm, RCLike.one_re] at he
  nlinarith only [he]

private theorem transform_by_classes
    (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hmN : m ∣ N) (δ B c D : ℝ) (j k : ℕ)
    (hc : 0 ≤ c)
    (hs : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ δ)
    (hb : ∀ i : ZMod N, i ≠ 0 → ‖cyclicSum μ i‖ ≤ B)
    (hfamily : ∀ (s : Finset (ZMod N)) (v : ZMod N → EuclideanSpace ℂ (ZMod N))
        (u : EuclideanSpace ℂ (ZMod N)), ‖u‖ ≤ 1 → (∀ i ∈ s, ‖v i‖ ≤ 1) →
        (∀ i ∈ s, ∀ l ∈ s, i ≠ l → ‖inner ℂ (v i) (v l)‖ ≤ δ) →
        (∀ i ∈ s, ‖inner ℂ (v i) u‖ ≤ B) →
        ∑ i ∈ s, ‖inner ℂ (v i) u‖ ^ k ≤ c * (∑ i ∈ s, ‖inner ℂ (v i) u‖ ^ j) + D) :
    ∑ i, ‖cyclicSum μ i‖ ^ k ≤ c * (∑ i, ‖cyclicSum μ i‖ ^ j) + m * D + 1 := by
  let π := ZMod.castHom hmN (ZMod m)
  let s := (univ : Finset (ZMod N)).erase 0
  let r (q : ℕ) (i : ZMod N) := ‖cyclicSum μ i‖ ^ q
  have hf (b : ZMod m) :
      ∑ i ∈ s with π i = b, r k i ≤ c * (∑ i ∈ s with π i = b, r j i) + D := by
    let S := s.filter (fun i ↦ π i = b)
    have he : ∀ i ∈ S, i ≠ 0 := fun _ hi ↦ (mem_erase.mp (mem_filter.mp hi).1).1
    have h := hfamily S (phase μ) (phase μ 0) (phase_norm μ hp hm _)
      (fun _ _ ↦ phase_norm μ hp hm _) (by
        intro i hi l hl hil
        rw [phase_inner μ hp]
        refine hs _ (sub_ne_zero.mpr hil) ?_
        change π (i - l) = 0
        rw [map_sub, (mem_filter.mp hi).2, (mem_filter.mp hl).2, sub_self]) (by
        intro i hi
        rw [phase_inner μ hp, sub_zero]
        exact hb i (he i hi))
    simp only [phase_inner μ hp, sub_zero] at h
    exact h
  have h := sum_le_sum (s := univ) fun b _ ↦ hf b
  rw [sum_fiberwise, sum_add_distrib, ← mul_sum, sum_fiberwise, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul] at h
  have hsmall : ∑ i ∈ s, r j i ≤ ∑ i, r j i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hzero : r k 0 = 1 := by simp [r, cyclic_zero μ hm]
  change ∑ i, r k i ≤ c * (∑ i, r j i) + m * D + 1
  rw [← sum_erase_add _ (r k) (mem_univ 0), hzero]
  exact add_le_add_left (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsmall hc) (m * D))) 1

theorem cyclic_cubic (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hmN : m ∣ N) (d B : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ d ^ 2)
    (hb : ∀ i : ZMod N, i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    ∑ i, ‖cyclicSum μ i‖ ^ 3 ≤
      d * (∑ i, ‖cyclicSum μ i‖ ^ 2) + m * (B * (1 - d ^ 2)) + 1 :=
  transform_by_classes μ hp hm hmN (d ^ 2) B d (B * (1 - d ^ 2)) 2 3 hd hs hb
    (fun s v u ↦ bessel_cubic s v u d B hd hd1 hB)

theorem cyclic_moment (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hmN : m ∣ N) (δ B : ℝ) (r : ℕ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ δ)
    (hb : ∀ i : ZMod N, i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    ∑ i, ‖cyclicSum μ i‖ ^ (r + 2) ≤
      δ * (∑ i, ‖cyclicSum μ i‖ ^ r) + m * (B ^ r * (1 - δ)) + 1 :=
  transform_by_classes μ hp hm hmN δ B δ (B ^ r * (1 - δ)) r (r + 2) hd hs hb
    (fun s v u ↦ bessel_moment s v u δ B r hd hd1 hB)

omit [NeZero m] in

theorem cyclic_clique (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hmN : m ∣ N) (s : Finset (ZMod N)) (hs : s.Nonempty)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ZMod.castHom hmN (ZMod m) i = ZMod.castHom hmN (ZMod m) j)
    (w D : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ D)
    (he : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ D)
    (ha : ∀ i ∈ s, w ≤ ‖cyclicSum μ i‖ ^ 2) :
    w * s.card ≤ 2 ∨ s.card * w ^ 3 ≤ 16 * D ^ 2 ∨
    (s.card : ℝ) ^ 4 * w ^ 6 ≤
      4 * fourCliqueMass s (fun i j ↦ if i = j then 0 else ‖cyclicSum μ (i - j)‖) := by
  refine four_clique_projections (𝕜 := ℂ) s hs (phase μ) (phase μ 0) _
    (phase_norm μ hp hm 0) (fun _ _ ↦ phase_norm μ hp hm _) ?_ ?_ w D hw ?_ ?_
  · intro i _ j _
    split
    · exact le_rfl
    · exact norm_nonneg _
  · intro i _ j _ hij
    rw [phase_inner μ hp, ite_eq_right hij]
  · intro i hi j hj
    split
    · exact hd
    · next hij =>
      apply he _ (sub_ne_zero.mpr hij)
      rw [map_sub, hc i hi j hj, sub_self]
  · intro i hi
    rw [phase_inner μ hp, sub_zero]
    exact ha i hi

theorem cyclic_gram_vectors (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) :
    ∃ v : ZMod N → EuclideanSpace ℂ (ZMod N),
      (∀ i, ‖v i‖ ≤ 1) ∧ ∀ i j, inner ℂ (v i) (v j) = cyclicSum μ (i-j) :=
  ⟨phase μ, phase_norm μ hp hm, phase_inner μ hp⟩

end Erdos11
end

#print axioms Erdos11.cyclic_cubic
#print axioms Erdos11.cyclic_moment

#print axioms Erdos11.cyclic_clique
#print axioms Erdos11.cyclic_gram_vectors
end

@[expose] public section
noncomputable section
namespace Erdos11

open Finset
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

private theorem orthogonal_sum (x t : ZMod N) :
    ∑ i : ZMod N, ZMod.stdAddChar (i * x) * ZMod.stdAddChar (-i * t)
      = if x = t then (N : ℂ) else 0 := by
  calc
    _ = ∑ i : ZMod N, ZMod.stdAddChar (i * (x - t)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, mul_sub, neg_mul, sub_eq_add_neg]
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
      by_cases he : x = t <;> simp [he, sub_eq_zero]

theorem cyclic_inversion (μ : ZMod N → ℝ) (t : ZMod N) :
    ∑ i, cyclicSum μ i * ZMod.stdAddChar (-i * t) = (N : ℂ) * μ t := by
  simp only [cyclicSum, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal_sum]
  simp [mul_ite, mul_comm]

private theorem cyclic_conj (μ : ZMod N → ℝ) (i : ZMod N) :
    conj (cyclicSum μ i) = cyclicSum μ (-i) := by
  unfold cyclicSum
  rw [map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hu : ‖ZMod.stdAddChar (i * x)‖ = 1 := Circle.norm_coe _
  rw [map_mul, Complex.conj_ofReal, ← Complex.inv_eq_conj hu,
    neg_mul, AddChar.map_neg_eq_inv]

theorem cyclic_plancherel (μ : ZMod N → ℝ) :
    ∑ i, ‖cyclicSum μ i‖ ^ 2 = N * ∑ x, μ x ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ i, cyclicSum μ i * cyclicSum μ (-i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← cyclic_conj, Complex.mul_conj']
    _ = ∑ x, (μ x : ℂ) * ∑ i, cyclicSum μ i * ZMod.stdAddChar (-i * x) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      unfold cyclicSum
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      ring
    _ = _ := by
      simp_rw [cyclic_inversion, mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring

def rotatedHit (μ : ZMod N → ℝ) (s : (ZMod N)ˣ) : ℝ :=
  ∑ x, ∑ y, μ x * μ y * μ (s.val * (x + y))

private theorem rotated_inversion (μ : ZMod N → ℝ) (s : (ZMod N)ˣ) :
    (N : ℂ) * rotatedHit μ s =
      ∑ i, cyclicSum μ i * cyclicSum μ (↑(-s) * i) ^ 2 := by
  unfold rotatedHit
  push_cast
  calc
    _ = ∑ x, ∑ y, (μ x : ℂ) * μ y *
        ∑ i, cyclicSum μ i * ZMod.stdAddChar (-i * (s.val * (x+y))) := by
      simp_rw [cyclic_inversion, mul_sum]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      ring
    _ = ∑ i, ∑ x, ∑ y, (μ x : ℂ) * μ y * (cyclicSum μ i *
        ZMod.stdAddChar (-i * (s.val * (x+y)))) := by
      simp_rw [mul_sum]
      rw [sum_comm (s := univ) (t := univ)
        (f := fun i x ↦ ∑ y, (μ x : ℂ) * μ y * (cyclicSum μ i *
          ZMod.stdAddChar (-i * (s.val * (x+y)))))]
      exact sum_congr rfl fun x _ ↦ sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sq]
      conv_rhs =>
        arg 2
        unfold cyclicSum
        rw [sum_mul]
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [show -i * (s.val * (x+y)) = ↑(-s) * i * x + ↑(-s) * i * y by
        rw [Units.val_neg]
        ring, AddChar.map_add_eq_mul]
      simp only [Units.val_neg]
      ring

private theorem rotated_amgm (g : ZMod N → ℂ) (u : (ZMod N)ˣ) :
    ‖∑ i, g i * g (↑u * i) ^ 2‖ ≤ ∑ i, ‖g i‖ ^ 3 := by
  have he : ∑ i, ‖g (↑u * i)‖ ^ 3 = ∑ i, ‖g i‖ ^ 3 :=
    Fintype.sum_equiv u.mulLeft _ _ (fun _ ↦ rfl)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (‖g i‖ ^ 3 + 2 * ‖g (↑u * i)‖ ^ 3) / 3 := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, norm_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      have h := mul_nonneg (sq_nonneg (‖g i‖ - ‖g (↑u * i)‖))
        (show 0 ≤ ‖g i‖ + 2 * ‖g (↑u * i)‖ by positivity)
      linarith only [h]
    _ = _ := by
      rw [← sum_div, sum_add_distrib, ← mul_sum, he]
      ring

theorem rotated_cubic (μ : ZMod N → ℝ) (s : (ZMod N)ˣ) :
    (N : ℝ) * rotatedHit μ s ≤ ∑ i, ‖cyclicSum μ i‖ ^ 3 := by
  have h := rotated_amgm (cyclicSum μ) (-s)
  rw [← rotated_inversion μ s, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem square_hit_moment {p : ℕ} [NeZero p] (μ : ZMod (p ^ 2) → ℝ)
    (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) (s : (ZMod (p ^ 2))ˣ)
    (d B : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod (p ^ 2), i ≠ 0 →
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) i = 0 →
      ‖cyclicSum μ i‖ ≤ d ^ 2)
    (hb : ∀ i : ZMod (p ^ 2), i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    (p : ℝ) ^ 2 * rotatedHit μ s ≤
      d * (p ^ 2 * ∑ x, μ x ^ 2) + p * (B * (1 - d ^ 2)) + 1 := by
  have h := (rotated_cubic μ s).trans
    (cyclic_cubic μ hp hm (dvd_pow_self p (by decide : 2 ≠ 0)) d B hd hd1 hB hs hb)
  rw [cyclic_plancherel, Nat.cast_pow] at h
  exact h

end Erdos11
end

#print axioms Erdos11.cyclic_inversion
#print axioms Erdos11.cyclic_plancherel
#print axioms Erdos11.rotated_cubic
#print axioms Erdos11.square_hit_moment
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset
variable {N : ℕ} [NeZero N]

private theorem inversion_sum (f g : ZMod N → ℝ) :
    (N : ℂ) * (∑ x, ∑ y, g x * g y * f (x+y) : ℝ) =
      ∑ i, cyclicSum f i * cyclicSum g (-i) ^ 2 := by
  push_cast
  calc
    _ = ∑ x, ∑ y, (g x : ℂ) * g y *
        ∑ i, cyclicSum f i * ZMod.stdAddChar (-i * (x+y)) := by
      simp_rw [cyclic_inversion, mul_sum]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      ring
    _ = ∑ i, ∑ x, ∑ y, (g x : ℂ) * g y * (cyclicSum f i *
        ZMod.stdAddChar (-i * (x+y))) := by
      simp_rw [mul_sum]
      rw [sum_comm (s := univ) (t := univ)
        (f := fun i x ↦ ∑ y, (g x : ℂ) * g y * (cyclicSum f i *
          ZMod.stdAddChar (-i * (x+y))))]
      exact sum_congr rfl fun x _ ↦ sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sq]
      conv_rhs =>
        arg 2
        unfold cyclicSum
        rw [sum_mul]
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_add, AddChar.map_add_eq_mul]
      ring

private theorem normAtZero (g : ZMod N → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ‖cyclicSum g 0‖ = ∑ x, g x := by
  simp only [cyclicSum, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ ↦ hg x)]

theorem cyclic_diagonal_bound (f g : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ i, i ≠ 0 → ‖cyclicSum f i‖ ≤ B) :
    (N : ℝ) * (∑ x, ∑ y, g x * g y * f (x+y)) ≤
      (∑ x, f x) * (∑ x, g x) ^ 2 + B * (N * ∑ x, g x ^ 2) := by
  have hn := norm_sum_le (univ : Finset (ZMod N))
    (fun i ↦ cyclicSum f i * cyclicSum g (-i) ^ 2)
  rw [← inversion_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs] at hn
  refine ((le_abs_self _).trans hn).trans ?_
  calc
    _ ≤ ∑ i, ((if i = 0 then (∑ x, f x) * (∑ x, g x) ^ 2 else 0)
        + B * ‖cyclicSum g (-i)‖ ^ 2) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, norm_pow]
      by_cases hi : i = 0
      · simp only [hi, neg_zero, ite_true, normAtZero f hf, normAtZero g hg]
        exact le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg _))
      · rw [ite_eq_right hi, zero_add]
        exact mul_le_mul_of_nonneg_right (hB _ hi) (sq_nonneg _)
    _ = _ := by
      have hneg : ∑ i, ‖cyclicSum g (-i)‖ ^ 2 = ∑ i, ‖cyclicSum g i‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ ↦ rfl)
      rw [sum_add_distrib, ← mul_sum, hneg, cyclic_plancherel]
      simp

end Erdos11
end

#print axioms Erdos11.cyclic_diagonal_bound
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def multiplicityOf (s : I → J) (x : J) : ℝ := #{u | s u = x}

omit [Fintype J] in
private theorem mp_pos (s : I → J) (u : I) : 0 < multiplicityOf s (s u) := by
  unfold multiplicityOf
  rw [Nat.cast_pos]
  exact card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem multiplicity_sum (s : I → J) (f : J → ℝ) :
    ∑ j, multiplicityOf s j * f j = ∑ u, f (s u) := by
  rw [← sum_fiberwise univ s (fun u ↦ f (s u))]
  refine sum_congr rfl fun j _ ↦ ?_
  calc
    _ = ∑ _u ∈ univ.filter (fun u ↦ s u = j), f j := by
      simp [multiplicityOf]
    _ = _ := sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2]

theorem root_multiplicity_sum (s : I → J) :
    ∑ j, √(multiplicityOf s j) ≤ Fintype.card I := by
  have h := multiplicity_sum s (fun _ ↦ 1)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h
  rw [← h]
  refine sum_le_sum fun j _ ↦ ?_
  unfold multiplicityOf
  generalize #{u | s u = j} = m
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.cast_succ, Real.sqrt_le_iff]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]

variable {N : ℕ} [NeZero N]

private def ratioRoot (s : I → ZMod N) (x d : ZMod N) : ℝ :=
  √(√(multiplicityOf s (d-x)) / √(multiplicityOf s x))

omit [NeZero N] in
private theorem ratioRoot_sq (s : I → ZMod N) (x d : ZMod N) :
    multiplicityOf s x * (ratioRoot s x d)^2 =
      √(multiplicityOf s x) * √(multiplicityOf s (d-x)) := by
  unfold ratioRoot
  rw [Real.sq_sqrt (by positivity)]
  have hh : 0 ≤ multiplicityOf s x := by unfold multiplicityOf; positivity
  by_cases hx : √(multiplicityOf s x) = 0
  · rw [hx, zero_mul, div_zero, mul_zero]
  · calc
      _ = √(multiplicityOf s x) ^ 2 *
          (√(multiplicityOf s (d-x)) / √(multiplicityOf s x)) := by rw [Real.sq_sqrt hh]
      _ = _ := by field_simp

omit [NeZero N] in
private theorem ratioRoot_add (s : I → ZMod N) (u v : I) :
    2 ≤ ratioRoot s (s u) (s u+s v) + ratioRoot s (s v) (s v+s u) := by
  unfold ratioRoot
  rw [add_sub_cancel_left, add_sub_cancel_left]
  have hu := mp_pos s u
  have hv := mp_pos s v
  have h : ∀ a : ℝ, 0 < a → 2 ≤ a + a⁻¹ := by
    intro a ha
    rw [add_comm a, ← sub_le_iff_le_add, ← one_div, le_div_iff₀ ha]
    nlinarith [sq_nonneg (a-1)]
  rw [← inv_div (√(multiplicityOf s (s v))) (√(multiplicityOf s (s u))), Real.sqrt_inv]
  apply h
  positivity

omit [DecidableEq J] in
private theorem ratioRoot_total (s : I → ZMod N) (d : J → ZMod N) :
    ∑ z : I × J, ratioRoot s (s z.1) (d z.2) ^ 2 =
      ∑ x, ∑ y, √(multiplicityOf s x) * √(multiplicityOf s y) * multiplicityOf d (x+y) := by
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ = ∑ v, ∑ x, √(multiplicityOf s x) * √(multiplicityOf s (d v-x)) := by
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← multiplicity_sum s (fun x ↦ ratioRoot s x (d v) ^ 2)]
      exact sum_congr rfl fun x _ ↦ ratioRoot_sq _ _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← multiplicity_sum d (fun z ↦ √(multiplicityOf s x) * √(multiplicityOf s (z-x)))]
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
      intro z
      change _ = √(multiplicityOf s x) * √(multiplicityOf s (z-x)) * multiplicityOf d (x+(z-x))
      rw [show x + (z-x) = z by abel, mul_comm (multiplicityOf d z)]

variable {W : Type*} [Fintype W] [DecidableEq I]

theorem reversal_weight_bound (s : I → ZMod N) (d : J → ZMod N)
    (out : W → I × J) (rev : W ≃ W)
    (hrev : ∀ w, rev (rev w) = w)
    (h : ∀ w, s (out w).1 + s (out (rev w)).1 = d (out w).2) :
    (Fintype.card W : ℝ) ^ 2 ≤
      (∑ z, multiplicityOf out z ^ 2) *
        ∑ x, ∑ y, √(multiplicityOf s x) * √(multiplicityOf s y) * multiplicityOf d (x+y) := by
  let g : I × J → ℝ := fun z ↦ ratioRoot s (s z.1) (d z.2)
  have hge : (Fintype.card W : ℝ) ≤ ∑ z, multiplicityOf out z * g z := by
    rw [multiplicity_sum]
    have hl : ∑ _ : W, (2 : ℝ) ≤ ∑ w, (g (out w) + g (out (rev w))) := by
      refine sum_le_sum fun w _ ↦ ?_
      dsimp only [g]
      rw [← h w, ← h (rev w), hrev w]
      exact ratioRoot_add _ _ _
    have he : ∑ w, g (out w) = ∑ w, g (out (rev w)) :=
      Fintype.sum_equiv rev.symm _ _ (fun w ↦ by rw [rev.apply_symm_apply])
    rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← he] at hl
    linarith only [hl]
  rw [← ratioRoot_total]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hge 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (multiplicityOf out) g)

end Erdos11
end

#print axioms Erdos11.multiplicity_sum
#print axioms Erdos11.root_multiplicity_sum
#print axioms Erdos11.reversal_weight_bound
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {I J W : Type*} [Fintype I] [Fintype J] [Fintype W]
variable [DecidableEq I] [DecidableEq J] {N : ℕ} [NeZero N]

theorem reversal_fourier_bound (s : I → ZMod N) (d : J → ZMod N)
    (out : W → I × J) (rev : W ≃ W)
    (hrev : ∀ w, rev (rev w) = w)
    (h : ∀ w, s (out w).1 + s (out (rev w)).1 = d (out w).2)
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf d) i‖ ≤ B) :
    (N : ℝ) * (Fintype.card W : ℝ) ^ 2 ≤
      (∑ z, multiplicityOf out z ^ 2) *
        (Fintype.card J * (Fintype.card I : ℝ)^2 + B * (N * Fintype.card I)) := by
  let g := fun x ↦ √(multiplicityOf s x)
  have hsum : ∑ x, g x ^ 2 = Fintype.card I := by
    have h₁ := multiplicity_sum s (fun _ ↦ 1)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h₁
    rw [← h₁]
    exact sum_congr rfl fun _ _ ↦ Real.sq_sqrt (by unfold multiplicityOf; positivity)
  have hcard : ∑ x, multiplicityOf d x = Fintype.card J := by
    simpa using multiplicity_sum d (fun _ ↦ 1)
  have hmain := cyclic_diagonal_bound (multiplicityOf d) g
    (fun _ ↦ by unfold multiplicityOf; positivity) (fun _ ↦ Real.sqrt_nonneg _) B hb hB
  rw [hcard, hsum] at hmain
  refine (mul_le_mul_of_nonneg_left (reversal_weight_bound s d out rev hrev h)
    (Nat.cast_nonneg N)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hmain.trans ?_) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (root_multiplicity_sum s) 2)
    (Nat.cast_nonneg _)) _

theorem three_edge_bound (v : I → ZMod N) (c : J → ZMod N)
    (last pen : W → I) (first mid : W → J) (rev : W ≃ W)
    (hrev : ∀ w, rev (rev w) = w)
    (hf : ∀ w, c (first w) = v (last (rev w)) + v (pen (rev w)))
    (hm : ∀ w, c (mid w) = v (pen (rev w)) + v (pen w))
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf c) i‖ ≤ B) :
    (N : ℝ) * (Fintype.card W : ℝ) ^ 2 ≤
      (∑ z, multiplicityOf (fun w ↦ ((first w, last w), mid w)) z ^ 2) *
        (Fintype.card J * (Fintype.card (J × I) : ℝ)^2 +
          B * (N * Fintype.card (J × I))) := by
  refine reversal_fourier_bound (fun z ↦ c z.1 - v z.2) c
    (fun w ↦ ((first w, last w), mid w)) rev hrev ?_ B hb hB
  intro w
  change (c (first w) - v (last w)) + (c (first (rev w)) - v (last (rev w))) = c (mid w)
  rw [hf w, hf (rev w), hrev w, hm w]
  abel

end Erdos11
end

#print axioms Erdos11.reversal_fourier_bound
#print axioms Erdos11.three_edge_bound
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

private theorem degree_tangent {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    3 * t ^ 2 ≤ a * b + t ^ 3 * (a⁻¹ + b⁻¹) := by
  let u := √(a * b)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have he : u ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have ham : 0 ≤ a+b-2*u := by
    by_contra! hh
    have hsum : 0 < 2*u + (a+b) := by positivity
    nlinarith only [he, sq_nonneg (a-b), mul_neg_of_neg_of_pos hh hsum]
  field_simp
  nlinarith only [mul_nonneg ham (pow_nonneg ht 3),
    mul_nonneg (sq_nonneg (u-t)) (show 0 ≤ u * (u+2*t) by positivity),
    congrArg (fun v : ℝ ↦ v ^ 2 - 3*t^2*v) he]

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

private theorem reciprocal_sum (src : E → V) :
    ∑ e, (multiplicityOf src (src e))⁻¹ ≤ (Fintype.card V : ℝ) := by
  rw [← multiplicity_sum src (fun x ↦ (multiplicityOf src x)⁻¹)]
  calc
    _ ≤ ∑ _ : V, (1 : ℝ) := by
      refine sum_le_sum fun v _ ↦ ?_
      by_cases hv : multiplicityOf src v = 0
      · simp [hv]
      · rw [mul_inv_cancel₀ hv]
    _ = _ := by simp

theorem three_edge_degree_lower (src : E → V) (rev : E ≃ E) :
    (Fintype.card E : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 2 *
      ∑ e, multiplicityOf src (src e) * multiplicityOf src (src (rev e)) := by
  cases isEmpty_or_nonempty E with
  | inl hempty => simp
  | inr hne =>
    have : Nonempty V := hne.map src
    have hv : 0 < (Fintype.card V : ℝ) := by positivity
    let t := (Fintype.card E : ℝ) / Fintype.card V
    have ht : 0 ≤ t := by unfold t; positivity
    let f := fun e ↦ multiplicityOf src (src e)
    have hp : ∀ e, 0 < f e := by
      intro e
      unfold f multiplicityOf
      rw [Nat.cast_pos]
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have ha := sum_le_sum (s := univ) fun e _ ↦ degree_tangent (hp e) (hp (rev e)) ht
    have hperm : ∑ e, (f (rev e))⁻¹ = ∑ e, (f e)⁻¹ :=
      Fintype.sum_equiv rev _ _ fun _ ↦ rfl
    rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_add_distrib, hperm] at ha
    have hd := mul_le_mul_of_nonneg_left
      (add_le_add (reciprocal_sum src) (reciprocal_sum src)) (pow_nonneg ht 3)
    have hpw := le_trans ha (add_le_add_right hd _)
    have hfinal := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hpw)
      (sq_nonneg (Fintype.card V : ℝ))
    refine le_trans (le_of_eq ?_) hfinal
    unfold t
    field_simp
    ring

end Erdos11
end
#print axioms Erdos11.three_edge_degree_lower
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {E V J : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  [Fintype J] [DecidableEq J] {N : ℕ} [NeZero N]

abbrev ThreeWalk (src : E → V) (flip : E ≃ E) :=
  Σ e : E, {f : E // src f = src e} × {g : E // src g = src (flip e)}

omit [Fintype V] in
theorem three_walk_count (src : E → V) (flip : E ≃ E) :
    (Fintype.card (ThreeWalk src flip) : ℝ) =
      ∑ e, multiplicityOf src (src e) * multiplicityOf src (src (flip e)) := by
  unfold ThreeWalk
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_subtype, Nat.cast_sum,
    Nat.cast_mul, multiplicityOf]

private def turn (src : E → V) (flip : E ≃ E) (hi : ∀ e, flip (flip e) = e)
    (w : ThreeWalk src flip) : ThreeWalk src flip :=
  ⟨flip w.1, w.2.2, ⟨w.2.1.val, by rw [hi]; exact w.2.1.property⟩⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
private theorem turn_twice (src : E → V) (flip : E ≃ E) (hi : ∀ e, flip (flip e) = e) :
    Function.Involutive (turn src flip hi) := by
  rintro ⟨e, ⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [turn]
  have aux (e' : E) (he : e' = e) (ua : src a = src e') (ub : src b = src (flip e')) :
      (⟨e', ⟨a, ua⟩, ⟨b, ub⟩⟩ : ThreeWalk src flip) = ⟨e, ⟨a, ha⟩, ⟨b, hb⟩⟩ := by
    subst e'
    rfl
  exact aux _ (hi e) _ _

def walkOutput (src : E → V) (flip : E ≃ E) (lab : E → J)
    (w : ThreeWalk src flip) : (J × V) × J :=
  ((lab w.2.1, src (flip w.2.2)), lab w.1)

theorem edge_collision_bound (src : E → V) (flip : E ≃ E) (hi : ∀ e, flip (flip e) = e)
    (lab : E → J) (v : V → ZMod N) (c : J → ZMod N)
    (hl : ∀ e, c (lab e) = v (src e) + v (src (flip e)))
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf c) i‖ ≤ B) :
    (N : ℝ) * (Fintype.card E : ℝ) ^ 6 ≤
      (Fintype.card V : ℝ) ^ 4 * ((∑ z, multiplicityOf (walkOutput src flip lab) z ^ 2) *
        (Fintype.card J * (Fintype.card (J × V) : ℝ)^2 +
          B * (N * Fintype.card (J × V)))) := by
  let rev := Function.Involutive.toPerm (turn src flip hi) (turn_twice src flip hi)
  let last := fun w : ThreeWalk src flip ↦ src (flip w.2.2)
  let pen := fun w : ThreeWalk src flip ↦ src (flip w.1)
  let first := fun w : ThreeWalk src flip ↦ lab w.2.1
  let mid := fun w : ThreeWalk src flip ↦ lab w.1
  have hf : ∀ w, c (first w) = v (last (rev w)) + v (pen (rev w)) := by
    intro w
    change c (lab w.2.1) = v (src (flip w.2.1)) + v (src (flip (flip w.1)))
    rw [hl, hi, w.2.1.property, add_comm]
  have hm : ∀ w, c (mid w) = v (pen (rev w)) + v (pen w) := by
    intro w
    change c (lab w.1) = v (src (flip (flip w.1))) + v (src (flip w.1))
    rw [hl, hi]
  have hu := three_edge_bound v c last pen first mid rev (turn_twice src flip hi)
    hf hm B hb hB
  have hd := three_edge_degree_lower src flip
  rw [← three_walk_count] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (Fintype.card V : ℝ) ^ 4 by positivity))
  rw [mul_left_comm, show (6 : ℕ) = 3 * 2 by decide, pow_mul,
    show (4 : ℕ) = 2 * 2 by decide, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hd 2) (Nat.cast_nonneg _)

end Erdos11
end

#print axioms Erdos11.three_walk_count
#print axioms Erdos11.edge_collision_bound
end

@[expose] public section
noncomputable section
namespace Erdos11

open Finset
open scoped ComplexConjugate

private theorem polarChoice (z : ℂ) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ conj c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  refine ⟨z / ‖z‖, ?_, ?_⟩
  · simp [Complex.norm_real,
      div_self (norm_ne_zero_iff.mpr hz)]
  · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (conj z),
      Complex.mul_conj', sq, div_eq_iff h]

variable {I : Type*} [Fintype I]

theorem projection_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) (u : E) (hu : ‖u‖ ≤ 1) :
    (∑ i, ‖inner ℂ (v i) u‖) ^ 2 ≤ ∑ i, ∑ j, ‖inner ℂ (v i) (v j)‖ := by
  choose c hc he using fun i ↦ polarChoice (inner ℂ (v i) u)
  let y := ∑ i, c i • v i
  have hy : inner ℂ y u = (↑(∑ i, ‖inner ℂ (v i) u‖) : ℂ) := by
    unfold y
    rw [sum_inner, Complex.ofReal_sum]
    exact sum_congr rfl fun i _ ↦ by rw [inner_smul_left, he]
  have h : (∑ i, ‖inner ℂ (v i) u‖) ≤ ‖y‖ := by
    have hs := norm_inner_le_norm (𝕜 := ℂ) y u
    rw [hy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (sum_nonneg fun i _ ↦ norm_nonneg _)] at hs
    exact hs.trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  calc
    _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) h _
    _ = ‖inner ℂ y y‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _)]
    _ ≤ _ := by
      unfold y
      rw [sum_inner]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i _ ↦ ?_
      rw [inner_sum]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_left (by positivity) (hc i)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hc j))

variable {N : ℕ} [NeZero N]

def spectrumEnergy (s : I → ZMod N) : ℝ :=
  ∑ z, multiplicityOf (fun a : I × I ↦ s a.1 - s a.2) z ^ 2

theorem cyclic_spectrum_energy (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) (s : I → ZMod N) :
    (∑ i, ‖cyclicSum μ (s i)‖) ^ 4 ≤
      spectrumEnergy s * (∑ j, ‖cyclicSum μ j‖ ^ 2) := by
  obtain ⟨v,hv,hg⟩ := cyclic_gram_vectors μ hp hm
  have h := projection_energy (fun i ↦ v (s i)) (v 0) (hv 0)
  simp only [hg, sub_zero] at h
  let d (a : I × I) := s a.1 - s a.2
  let f (j : ZMod N) := ‖cyclicSum μ j‖
  have h' : ∑ j, multiplicityOf d j * f j =
      ∑ i, ∑ k, ‖cyclicSum μ (s i - s k)‖ := by
    rw [multiplicity_sum, Fintype.sum_prod_type]
  rw [← h'] at h
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (multiplicityOf d) f)

def spectralConvolution (a b : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  ∑ x, a x * b (z - x)

theorem spectralConvolution_mass (a b : ZMod N → ℝ) :
    ∑ z, spectralConvolution a b z = (∑ x, a x) * (∑ y, b y) := by
  unfold spectralConvolution
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ ↦ rfl)

theorem cyclicSum_convolution (a b : ZMod N → ℝ) (j : ZMod N) :
    cyclicSum (spectralConvolution a b) j = cyclicSum a j * cyclicSum b j := by
  simp only [cyclicSum, spectralConvolution, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z ↦ ?_
  change (a x : ℂ) * b (z-x) * ZMod.stdAddChar (j*z) =
    a x * ZMod.stdAddChar (j*x) * (b (z-x) * ZMod.stdAddChar (j*(z-x)))
  conv_lhs => rw [show j*z = j*x + j*(z-x) by ring, AddChar.map_add_eq_mul]
  ring

theorem spectrum_level_bound (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) (s : I → ZMod N) (r : ℝ)
    (hr : 0 ≤ r) (hs : ∀ i, r ≤ ‖cyclicSum μ (s i)‖) :
    ((Fintype.card I : ℝ) * r^3)^4 ≤
      spectrumEnergy s * (∑ j, ‖cyclicSum μ j‖ ^ 6) := by
  let ν := spectralConvolution (spectralConvolution μ μ) μ
  have hν : ∀ x, 0 ≤ ν x := by
    intro x
    exact sum_nonneg fun _ _ ↦ mul_nonneg
      (sum_nonneg fun _ _ ↦ mul_nonneg (hp _) (hp _)) (hp _)
  have hmν : ∑ x, ν x = 1 := by
    unfold ν
    rw [spectralConvolution_mass, spectralConvolution_mass, hm, one_mul, one_mul]
  have h3 (j : ZMod N) : ‖cyclicSum ν j‖ = ‖cyclicSum μ j‖ ^ 3 := by
    unfold ν
    rw [cyclicSum_convolution, cyclicSum_convolution, norm_mul, norm_mul]
    ring
  have h := cyclic_spectrum_energy ν hν hmν s
  simp only [h3, ← pow_mul, show (3:ℕ) * 2 = 6 by decide] at h
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h
  have h' := sum_le_sum (s := univ) (fun i _ ↦ pow_le_pow_left₀ hr (hs i) 3)
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h'

end Erdos11
end

#print axioms Erdos11.projection_energy
#print axioms Erdos11.cyclic_spectrum_energy
#print axioms Erdos11.spectralConvolution_mass
#print axioms Erdos11.cyclicSum_convolution
#print axioms Erdos11.spectrum_level_bound
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset
variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I]

theorem convolution_power_exists (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) (k : ℕ) (hk : 0 < k) :
    ∃ ν : ZMod N → ℝ, (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x = 1) ∧
      ∀ j, cyclicSum ν j = (cyclicSum μ j) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨μ, hp, hm, fun _ ↦ (pow_one _).symm⟩
  | succ k _ ih =>
    obtain ⟨ν, hν, hmass, hsum⟩ := ih
    refine ⟨spectralConvolution ν μ, ?_, ?_, ?_⟩
    · intro x
      exact sum_nonneg fun y _ ↦ mul_nonneg (hν y) (hp _)
    · rw [spectralConvolution_mass, hmass, hm, one_mul]
    · intro j
      rw [cyclicSum_convolution, hsum, pow_succ]

theorem cyclic_even_restriction (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) (s : I → ZMod N) (k : ℕ) (hk : 0 < k) :
    (∑ i, ‖cyclicSum μ (s i)‖ ^ k)^4 ≤
    spectrumEnergy s * ∑ j, ‖cyclicSum μ j‖ ^ (2*k) := by
  obtain ⟨ν, hν, hmass, hsum⟩ := convolution_power_exists μ hp hm k hk
  have h := cyclic_spectrum_energy ν hν hmass s
  simpa only [hsum, norm_pow, ← pow_mul, Nat.mul_comm k 2] using h

theorem unnormalized_even_restriction (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) (s : I → ZMod N) (k : ℕ) (hk : 0 < k)
    (n : ℝ) :
    (∑ i, (n * ‖cyclicSum μ (s i)‖) ^ k)^4 ≤
      n ^ (2*k) * spectrumEnergy s * ∑ j, (n * ‖cyclicSum μ j‖) ^ (2*k) := by
  have h := cyclic_even_restriction μ hp hm s k hk
  simp only [mul_pow, ← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n^k)^4)) ?_
  apply le_of_eq
  rw [show 2*k = k*2 by omega, pow_mul n]
  ring

end Erdos11
end

#print axioms Erdos11.convolution_power_exists
#print axioms Erdos11.cyclic_even_restriction
#print axioms Erdos11.unnormalized_even_restriction
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {G : Type*} [Fintype G] [AddCommGroup G]

def diffWeight (P : G → ℝ) (z : G) : ℝ :=
  ∑ x, P x * P (x - z)

def sharedWeight (H : Finset G) (P : G → ℝ) (s t : G) : ℝ :=
  ∑ h ∈ H, P (s-h) * P (t-h)

theorem diffWeight_gram (P : G → ℝ) (a b : G) :
    diffWeight P (a-b) = ∑ y, P (y+a) * P (y+b) := by
  symm
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun y ↦ ?_
  change P (y+a) * P (y+b) = P (y+a) * P (y+a-(a-b))
  rw [add_sub_assoc, sub_sub_cancel]

theorem diffWeight_eval (P f : G → ℝ) :
    ∑ z, diffWeight P z * f z = ∑ a, ∑ b, P a * P b * f (a-b) := by
  simp only [diffWeight, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun x ↦ ?_
  simp

private theorem transpose_product {A B : Type*} (a : Finset A) (b : Finset B)
    (f : A → B → ℝ) :
    ∑ s ∈ a, ∑ t ∈ a, (∑ h ∈ b, f s h * f t h)^2 =
    ∑ h ∈ b, ∑ k ∈ b, (∑ s ∈ a, f s h * f s k)^2 := by
  simp only [sq, sum_mul, mul_sum]
  simp_rw [← sum_product' b b, ← sum_product' a a]
  rw [sum_comm]
  refine sum_congr rfl fun hk _ ↦ sum_congr rfl fun st _ ↦ ?_
  ring

theorem sharedWeight_square (H : Finset G) (P : G → ℝ) :
    ∑ s, ∑ t, sharedWeight H P s t ^ 2 =
      ∑ a ∈ H, ∑ b ∈ H, diffWeight P (a-b) ^ 2 := by
  have h := transpose_product univ H (fun s a ↦ P (s-a))
  unfold sharedWeight
  refine h.trans ?_
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun y ↦ ?_
  change P y * P (y - (a-b)) = P (y+b-a) * P (y+b-b)
  rw [add_sub_cancel_right, mul_comm, sub_sub_eq_add_sub]

private theorem gram_score (P f : G → ℝ) :
    ∑ a, ∑ b, f a * f b * diffWeight P (a-b) =
      ∑ y, (∑ a, f a * P (y+a))^2 := by
  simp_rw [diffWeight_gram]
  simp only [sq, sum_mul, mul_sum]
  rw [← sum_product', sum_comm]
  simp_rw [sum_product]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

private theorem common_score (H : Finset G) (P S : G → ℝ) :
    ∑ s, ∑ t, S s * S t * sharedWeight H P s t * diffWeight P (s-t) =
    ∑ h ∈ H, ∑ y, (∑ a, S (a+h) * P a * P (y+a))^2 := by
  simp only [sharedWeight, mul_sum, sum_mul]
  rw [← sum_product', sum_comm]
  simp_rw [sum_product]
  refine sum_congr rfl fun h _ ↦ ?_
  symm
  rw [← gram_score P (fun a ↦ S (a+h) * P a)]
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun a ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun b ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_sub_add_right_eq_sub]
  ring

theorem sharedWeight_lower (H : Finset G) (P S : G → ℝ) (d : ℝ)
    (hp : ∀ a, 0 ≤ P a) (hd : 0 ≤ d)
    (hn : ∀ a, P a ≠ 0 → d ≤ ∑ h ∈ H, S (a+h)) :
    d^2 * (∑ z, diffWeight P z ^ 2) ≤
    (H.card:ℝ) * ∑ s, ∑ t, S s * S t * sharedWeight H P s t * diffWeight P (s-t) := by
  have he : ∑ z, diffWeight P z ^ 2 = ∑ y, (∑ a, P a * P (y+a))^2 := by
    rw [← gram_score P P, ← diffWeight_eval]
    simp only [sq]
  rw [he, common_score, sum_comm (s := H), mul_sum, mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  let F (h : G) := ∑ a, S (a+h) * P a * P (y+a)
  have hlow : d * (∑ a, P a * P (y+a)) ≤ ∑ h ∈ H, F h := by
    unfold F
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← sum_mul, ← sum_mul, ← mul_assoc]
    by_cases h : P a = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hn a h) (hp a)) (hp _)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hd (sum_nonneg fun a _ ↦
    mul_nonneg (hp a) (hp _))) hlow 2).trans ?_
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq H (fun _ ↦ 1) F

theorem sharedWeight_reverse [DecidableEq G] (P : Finset G) (H : G → ℝ) :
    ∑ s, ∑ t, sharedWeight P H s t ^ 2 =
      ∑ z, diffWeight (fun a ↦ if a ∈ P then 1 else 0) z * diffWeight H z ^ 2 := by
  rw [sharedWeight_square, diffWeight_eval]
  simp [ite_mul]

theorem signed_image_exponents (a δ μ m u q e : ℝ)
    (hδ : 0 ≤ δ) (ha : δ ≤ a)
    (htri : 13/9 ≤ μ →
      1+2*μ-δ ≤ 4/3 + max (15/2) ((11+3*μ-3*δ)/2) /3)
    (hm : m = 2-u) (hu : u+2*m/3 ≤ μ)
    (hq : q ≤ max (μ-1/3+14/3-2*δ/3) (max (5-δ) (11/2)))
    (he : e ≤ max (13/3+δ+4*a) (11/12+δ/2+3*a+2*m))
    (hc : 2/3+8*m/3-2*δ-2*a ≤ (e+q)/2) :
    1/162 ≤ a := by
  by_contra! h
  have hμ : μ ≤ 13/9 + δ/3 := by
    by_cases ht : 13/9 ≤ μ
    · specialize htri ht
      rw [max_eq_right (by linarith : (15:ℝ)/2 ≤ (11+3*μ-3*δ)/2)] at htri
      linarith
    · linarith
  have hm' : 5/3-δ ≤ m := by linarith
  have hq' : q ≤ 52/9-δ/3 := by
    refine le_trans hq (max_le ?_ (max_le ?_ ?_)) <;> linarith
  rcases le_max_iff.mp he with hhi|hlo <;> linarith

end Erdos11
end

#print axioms Erdos11.diffWeight_gram
#print axioms Erdos11.diffWeight_eval
#print axioms Erdos11.sharedWeight_square
#print axioms Erdos11.sharedWeight_lower
#print axioms Erdos11.sharedWeight_reverse
#print axioms Erdos11.signed_image_exponents
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {G : Type*} [Fintype G] [AddCommGroup G]

def signedPairWeight (neg : Bool) (D : G → ℝ) (v : G) : ℝ :=
  ∑ a, D a * D (if neg then a - v else v - a)

def quadWeight (D : G → ℝ) (x : G) : ℝ :=
  ∑ z, diffWeight D z * diffWeight D (x - z)

theorem signedPairWeight_diff (neg : Bool) (D : G → ℝ) (x : G) :
    diffWeight (signedPairWeight neg D) x = quadWeight D x := by
  unfold quadWeight
  rw [diffWeight_eval D (fun z ↦ diffWeight D (x - z))]
  simp only [diffWeight, signedPairWeight, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  cases neg
  · refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun v ↦ ?_
    change D a * D (v - a) * (D b * D (v - x - b)) =
      D a * D b * (D (v - a) * D (v - a - (x - (a - b))))
    rw [show v - a - (x - (a - b)) = v - x - b by abel]
    ring
  · refine Fintype.sum_equiv (Equiv.subLeft (b + x)) _ _ fun v ↦ ?_
    change D a * D (a - v) * (D b * D (b - (v - x))) =
      D a * D b * (D (b + x - v) * D (b + x - v - (x - (a - b))))
    rw [show b - (v - x) = b + x - v by abel,
      show b + x - v - (x - (a - b)) = a - v by abel]
    ring

private theorem diffWeight_nonneg {D : G → ℝ} (hd : ∀ a, 0 ≤ D a) (x : G) :
    0 ≤ diffWeight D x :=
  sum_nonneg fun a _ ↦ mul_nonneg (hd a) (hd _)

private theorem quadWeight_nonneg {D : G → ℝ} (hd : ∀ a, 0 ≤ D a) (x : G) :
    0 ≤ quadWeight D x :=
  sum_nonneg fun z _ ↦ mul_nonneg (diffWeight_nonneg hd z) (diffWeight_nonneg hd _)

theorem signed_pair_lift (neg : Bool) (D H P : G → ℝ) (h : ℝ)
    (hd : ∀ a, 0 ≤ D a) (hdh : ∀ a, D a ≤ H a)
    (hp : ∀ v, 0 ≤ P v) (hh : 0 ≤ h)
    (hlevel : ∀ v, h * P v ≤ signedPairWeight neg D v) (x : G) :
    h ^ 2 * diffWeight P x ≤ diffWeight (signedPairWeight neg D) x ∧
    diffWeight (signedPairWeight neg D) x = quadWeight D x ∧
    quadWeight D x ≤ quadWeight H x := by
  refine ⟨?_, signedPairWeight_diff neg D x, ?_⟩
  · unfold diffWeight
    rw [mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    rw [sq, mul_mul_mul_comm]
    exact mul_le_mul (hlevel v) (hlevel _) (mul_nonneg hh (hp _))
      ((mul_nonneg hh (hp v)).trans (hlevel v))
  · have hdiff (z : G) : diffWeight D z ≤ diffWeight H z :=
      sum_le_sum fun a _ ↦ mul_le_mul (hdh a) (hdh _) (hd _) ((hd a).trans (hdh a))
    exact sum_le_sum fun z _ ↦ mul_le_mul (hdiff z) (hdiff _) (diffWeight_nonneg hd _)
      ((diffWeight_nonneg hd z).trans (hdiff z))

private theorem cubic_holder {ι : Type*} [Fintype ι] (r q : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, r i ^ 2 * q i) ^ 3 ≤ (∑ i, r i ^ 3) ^ 2 * ∑ i, q i ^ 3 := by
  let A := ∑ i, r i ^ 2 * q i
  let B := ∑ i, q i ^ 2 * r i
  let R := ∑ i, r i ^ 3
  let Q := ∑ i, q i ^ 3
  have hA : 0 ≤ A := sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hq i)
  change A ^ 3 ≤ R ^ 2 * Q
  rcases hA.eq_or_lt with hz | hpos
  · rw [← hz, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ ↦ pow_nonneg (hq i) _)
  have h₁ : A ^ 2 ≤ R * B := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ ↦ pow_nonneg (hr i) 3) (fun i _ ↦ mul_nonneg (sq_nonneg _) (hr i)) ?_
    intro i _
    exact le_of_eq (by ring)
  have h₂ : B ^ 2 ≤ Q * A := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ ↦ pow_nonneg (hq i) 3) (fun i _ ↦ mul_nonneg (sq_nonneg _) (hq i)) ?_
    intro i _
    exact le_of_eq (by ring)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    A ^ 3 * A = (A ^ 2) ^ 2 := by ring
    _ ≤ (R * B) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = R ^ 2 * B ^ 2 := mul_pow _ _ _
    _ ≤ R ^ 2 * (Q * A) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = R ^ 2 * Q * A := (mul_assoc _ _ _).symm

theorem signed_sharedWeight_cube [DecidableEq G] (neg : Bool) (D H : G → ℝ)
    (P : Finset G) (h : ℝ) (hd : ∀ a, 0 ≤ D a) (hdh : ∀ a, D a ≤ H a)
    (hh : 0 ≤ h) (hlevel : ∀ v ∈ P, h ≤ signedPairWeight neg D v) :
    (h ^ 2 * ∑ s, ∑ t, sharedWeight P H s t ^ 2) ^ 3 ≤
    (∑ x, diffWeight H x ^ 3) ^ 2 * ∑ x, quadWeight H x ^ 3 := by
  let p := fun a ↦ if a ∈ P then (1 : ℝ) else 0
  have hp : ∀ a, 0 ≤ p a := fun a ↦ by unfold p; split <;> norm_num
  have hlev (v : G) : h * p v ≤ signedPairWeight neg D v := by
    by_cases hv : v ∈ P
    · simpa [p, hv] using hlevel v hv
    · simp only [p, ite_eq_right hv, mul_zero]
      exact sum_nonneg fun a _ ↦ mul_nonneg (hd a) (hd _)
  have hH (a : G) : 0 ≤ H a := (hd a).trans (hdh a)
  refine le_trans ?_ (cubic_holder _ _ (diffWeight_nonneg hH) (quadWeight_nonneg hH))
  apply pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [sharedWeight_reverse, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  obtain ⟨hl, he, hu⟩ := signed_pair_lift neg D H p h hd hdh hp hh hlev x
  rw [← mul_assoc, mul_comm _ (diffWeight H x ^ 2)]
  exact mul_le_mul_of_nonneg_left (hl.trans (he.le.trans hu)) (sq_nonneg _)

theorem signed_family_branches (a δ e m k t l E q : ℝ)
    (hm : 5/3 - δ - 3*k + 2*t ≤ m)
    (hE : E ≤ max (13/3 + δ + 4*(a+e) + 12*l) (11/12 + δ/2 + 3*(a+e) + 2*m + 6*l))
    (hq : q ≤ 52/9 - δ/3)
    (hrev : 16/9 + 2*m - 2*k - 5*δ/3 - 2*a - 8*l ≤ (E+q)/2) :
    1/18 ≤ 4*δ + 4*a + 2*e + 14*l + 8*k - 4*t ∨
    7/72 ≤ 11*δ/4 + 7*a/2 + 3*e/2 + 11*l + 5*k - 2*t := by
  rcases le_max_iff.mp hE with hhi | hlo
  · left
    linarith only [hm, hhi, hq, hrev]
  · right
    linarith only [hm, hlo, hq, hrev]

theorem signed_family_exponents (a c δ e m k t l E q : ℝ)
    (he : e = a + 2*c - δ) (he0 : 0 ≤ e)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (hl : 0 ≤ l) (hc : k + l ≤ c)
    (hm : 5/3 - δ - 3*k + 2*t ≤ m)
    (hE : E ≤ max (13/3 + δ + 4*(a+e) + 12*l) (11/12 + δ/2 + 3*(a+e) + 2*m + 6*l))
    (hq : q ≤ 52/9 - δ/3)
    (hrev : 16/9 + 2*m - 2*k - 5*δ/3 - 2*a - 8*l ≤ (E+q)/2) :
    1/144 - 11*c/4 ≤ a := by
  rcases signed_family_branches a δ e m k t l E q hm hE hq hrev with hhi | hlo
  · have h : 1/18 ≤ 8*a + 22*c := by linarith
    linarith only [h]
  · have h : 7/72 ≤ 25*a/4 + 33*c/2 := by linarith
    linarith only [h, hk, hl, hc]

theorem signed_family_from_triangle (a c δ e μ m u k t l E q : ℝ)
    (hδ : 0 ≤ δ) (he : e = a + 2*c - δ) (he0 : 0 ≤ e)
    (htri : 13/9 ≤ μ →
      1 + 2*μ - δ ≤ 4/3 + max (15/2) ((11 + 3*μ - 3*δ)/2) / 3)
    (hkdef : k = 2 - u - m) (hu : u + 2*(m+t)/3 ≤ μ)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (hl : 0 ≤ l) (hc : k + l ≤ c)
    (hE : E ≤ max (13/3 + δ + 4*(a+e) + 12*l) (11/12 + δ/2 + 3*(a+e) + 2*m + 6*l))
    (hq : q ≤ max (μ - 1/3 + 14/3 - 2*δ/3) (max (5-δ) (11/2)))
    (hrev : 2*(m + 4 - δ - 2*l) - (2 + (23/3 - δ)/3 - 2*u) -
      11/3 - 2*l + 2*(m - 1 - a - l) ≤ (E+q)/2) :
    1/144 - 11*c/4 ≤ a := by
  by_contra! h
  have hs : δ < 1/144 := by linarith only [h, he, he0, hk, hl, hc]
  have hμ : μ ≤ 13/9 + δ/3 := by
    by_cases hlarge : 13/9 ≤ μ
    · specialize htri hlarge
      rw [max_eq_right (by linarith only [hlarge, hs] :
        (15:ℝ)/2 ≤ (11 + 3*μ - 3*δ)/2)] at htri
      linarith only [htri]
    · linarith only [hlarge, hδ]
  have hm : 5/3 - δ - 3*k + 2*t ≤ m := by linarith only [hkdef, hu, hμ]
  have hq' : q ≤ 52/9 - δ/3 := by
    refine hq.trans (max_le ?_ (max_le ?_ ?_)) <;> linarith only [hμ, hδ, hs]
  apply h.not_ge
  apply signed_family_exponents a c δ e m k t l E q he he0 hk ht hl hc hm hE hq'
  linarith only [hkdef, hrev]

end Erdos11
end

#print axioms Erdos11.signedPairWeight_diff
#print axioms Erdos11.signed_pair_lift
#print axioms Erdos11.signed_sharedWeight_cube
#print axioms Erdos11.signed_family_branches
#print axioms Erdos11.signed_family_exponents
#print axioms Erdos11.signed_family_from_triangle
end
