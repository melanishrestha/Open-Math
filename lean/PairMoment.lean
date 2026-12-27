module
public import ResidueMoment

/-!
# A sum of two draws against a rotated copy of the same law

The parameter s below is a unit. For independent draws X, Y, Z the event
Z = s (X + Y) has probability bounded by the third Fourier moment. We
apply the residue-class comparison on the square of an integer.
-/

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

/-- Fourier inversion with counting measure. -/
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

/-- Plancherel for the positive-sign unnormalized transform on a cyclic group. -/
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

/-- Probability that a third independent draw equals s times the sum of the first two. -/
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

/-- The prime-square instance also holds with a composite base. -/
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
