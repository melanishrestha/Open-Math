import Spectrum

open Finset Erdos11
set_option autoImplicit false

-- Repeated frequencies have multiplicity four at their sole difference.
example {N : ℕ} [NeZero N] (x : ZMod N) :
    spectrumEnergy (fun _ : Bool ↦ x) = 16 := by
  unfold spectrumEnergy
  rw [sum_eq_single (0 : ZMod N)]
  · norm_num [multiplicityOf, Fintype.card_prod]
  · intro y _ hy
    simp [multiplicityOf, Ne.symm hy]
  · simp

-- Specialize to an actual set with a bound on the sixth moment as input.
example {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (X : Finset (ZMod N)) (r C : ℝ) (hr : 0 ≤ r)
    (hc : ∑ j, ‖cyclicSum μ j‖ ^ 6 ≤ N*C)
    (hs : ∀ i ∈ X, r ≤ ‖cyclicSum μ i‖) :
    ((X.card : ℝ) * r^3)^4 ≤
      (∑ z : ZMod N, (#{a : (↥X) × (↥X) | a.1.val - a.2.val = z} : ℝ) ^ 2) *
        (N*C) := by
  have h := spectrum_level_bound μ hp hm (fun i : ↥X ↦ i.val) r hr (fun i ↦ hs _ i.property)
  rw [Fintype.card_coe] at h
  exact h.trans (mul_le_mul_of_nonneg_left hc (sum_nonneg fun _ _ ↦ sq_nonneg _))
