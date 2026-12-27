module
public import ReverseWeight

/-!
# Additive energy of a family of large Fourier coefficients

Frequencies may be repeated. Their energy counts ordered pairs of ordered
pairs with the same difference. The measure is an arbitrary probability
on a cyclic group, with no primality or multiplicative closure assumption.
-/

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

/-- The sum of the absolute scalar products with a fixed unit vector is controlled
by the absolute Gram sum. -/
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

/-- The additive energy of an indexed family of frequencies. -/
def spectrumEnergy (s : I → ZMod N) : ℝ :=
  ∑ z, multiplicityOf (fun a : I × I ↦ s a.1 - s a.2) z ^ 2

/-- A phase-free estimate by the collision count of the measure and the
additive energy of the selected frequencies. -/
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


/-- Convolution of two real masses on a cyclic group. -/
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

/-- The spectral lower bound for a level of the transform of one draw.
The proof uses the law of a sum of three independent draws. -/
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
