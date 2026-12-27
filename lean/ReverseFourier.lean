module
public import PairMoment

/-!
# A weighted comparison on a cyclic group

For nonnegative f and g, a bound on the nonconstant transforms of f
gives an upper bound on the total weight g(x) g(y) f(x+y).
No normalization of f is required.
-/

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

/-- A sum on the convolution diagonal, split into the zero and nonzero frequencies. -/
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
