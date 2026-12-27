module
public import Bessel
public import WeightedClique
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Fourier moments on residue classes

For a probability distribution on the cyclic group of order N, group
nonzero frequencies by their reductions modulo a divisor m. The character
bound on the kernel of reduction controls the off-diagonal inner products.
For N = p² and m = p this compares a ring moment to field frequencies.
-/

@[expose] public section
noncomputable section
namespace Erdos11

open Finset WithLp
open scoped ComplexConjugate

variable {N m : ℕ} [NeZero N] [NeZero m]

/-- The positive-sign transform, unnormalized. -/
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

/-- Cubic comparison with a square root bound on the coherence. -/
theorem cyclic_cubic (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hmN : m ∣ N) (d B : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ d ^ 2)
    (hb : ∀ i : ZMod N, i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    ∑ i, ‖cyclicSum μ i‖ ^ 3 ≤
      d * (∑ i, ‖cyclicSum μ i‖ ^ 2) + m * (B * (1 - d ^ 2)) + 1 :=
  transform_by_classes μ hp hm hmN (d ^ 2) B d (B * (1 - d ^ 2)) 2 3 hd hs hb
    (fun s v u ↦ bessel_cubic s v u d B hd hd1 hB)

/-- Each additional pair of factors may be charged at the field frequency bound. -/
theorem cyclic_moment (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hmN : m ∣ N) (δ B : ℝ) (r : ℕ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ δ)
    (hb : ∀ i : ZMod N, i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    ∑ i, ‖cyclicSum μ i‖ ^ (r + 2) ≤
      δ * (∑ i, ‖cyclicSum μ i‖ ^ r) + m * (B ^ r * (1 - δ)) + 1 :=
  transform_by_classes μ hp hm hmN δ B δ (B ^ r * (1 - δ)) r (r + 2) hd hs hb
    (fun s v u ↦ bessel_moment s v u δ B r hd hd1 hB)

omit [NeZero m] in
/-- Use the field bound only on differences of two distinct members of the same
residue class. The weighted clique has zero diagonal, so every nonzero term
of its expansion has four distinct indices. -/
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

/-- A probability measure gives unit vectors with its cyclic transform as Gram matrix. -/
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
