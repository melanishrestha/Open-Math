import Restriction
open Finset Erdos11
set_option autoImplicit false

#check @Erdos11.convolution_power_exists
#check @Erdos11.cyclic_even_restriction
#check @Erdos11.unnormalized_even_restriction

-- Combine all three substitutions in the application, including the counting energy.
theorem progression_block {p n : ℕ} [NeZero p] (hn : 0 < n)
    (g : ZMod p) (h : ℕ) (Y : Finset (ZMod p)) (k : ℕ) (hk : 0 < k) :
    (∑ i : ↥Y, ‖∑ t : Fin n, ZMod.stdAddChar (i.val * g^(h+t.val))‖ ^ k)^4 ≤
      (n:ℝ)^(2*k) *
      (∑ z : ZMod p, (#{a : (↥Y) × (↥Y) | a.1.val - a.2.val = z} : ℝ) ^ 2) *
      ∑ j : ZMod p, ‖∑ t : Fin n, ZMod.stdAddChar (j * g^(h+t.val))‖ ^ (2*k) := by
  let f : Fin n → ZMod p := fun t ↦ g^(h+t.val)
  let μ : ZMod p → ℝ := fun x ↦ multiplicityOf f x / n
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hp : ∀ x, 0 ≤ μ x := by intro x; dsimp only [μ, multiplicityOf]; positivity
  have hm : ∑ x, μ x = 1 := by
    have hv : ∑ x, multiplicityOf f x = (n:ℝ) := by
      simpa using multiplicity_sum f (fun _ ↦ 1)
    simp only [μ, ← sum_div, hv, div_self hn']
  have hs (x : ZMod p) : (n:ℝ) * μ x = multiplicityOf f x :=
    mul_div_cancel₀ _ hn'
  have hφ (j : ZMod p) : (n:ℝ) * ‖cyclicSum μ j‖ =
      ‖∑ t : Fin n, ZMod.stdAddChar (j * f t)‖ := by
    have he : ((n:ℝ):ℂ) * cyclicSum μ j = ∑ t : Fin n, ZMod.stdAddChar (j * f t) := by
      rw [← sum_fiberwise' univ f (fun x ↦ ZMod.stdAddChar (j*x)), cyclicSum, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, hs, sum_const, nsmul_eq_mul]
      simp [multiplicityOf]
    rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  have he := unnormalized_even_restriction μ hp hm (fun i : ↥Y ↦ i.val) k hk n
  simp only [hφ] at he
  exact he

#print axioms progression_block
