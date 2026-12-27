import Restriction

open Erdos11 Finset
set_option autoImplicit false

-- Double the moment at the exact scale factor n^12.
example {N : ℕ} [NeZero N] (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) (n : ℕ) (X : Finset (ZMod N)) :
    (∑ i : ↥X, ((n:ℝ) * ‖cyclicSum μ i.val‖)^6)^4 ≤
    (n:ℝ)^12 * spectrumEnergy (fun i : ↥X ↦ i.val) *
      ∑ j, ((n:ℝ) * ‖cyclicSum μ j‖)^12 :=
  unnormalized_even_restriction μ hp hm (fun i : ↥X ↦ i.val) 6 (by decide) n

#print axioms Erdos11.convolution_power_exists
#print axioms Erdos11.cyclic_even_restriction
#print axioms Erdos11.unnormalized_even_restriction
