module
public import Spectrum

/-!
# Restricting an arbitrary even Fourier moment

The frequency family can have repetitions. The degree parameter k is the
number of draws. The field argument uses 2*k as the moment order and
multiplies each normalized transform by the interval length.
-/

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
