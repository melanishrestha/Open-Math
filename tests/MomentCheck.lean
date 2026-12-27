import PairMoment

open Erdos11

-- Class 0 modulo a prime consists of the field frequencies in the ring.
example (p : ℕ) [Fact p.Prime] (μ : ZMod (p ^ 2) → ℝ)
    (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) (s : (ZMod (p ^ 2))ˣ)
    (d B : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod (p ^ 2), i ≠ 0 →
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) i = 0 →
      ‖cyclicSum μ i‖ ≤ d ^ 2)
    (hb : ∀ i : ZMod (p ^ 2), i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    (∑ x, ∑ y, μ x * μ y * μ (s.val * (x + y))) ≤
      d * (∑ x, μ x ^ 2) + B / p + 1 / (p : ℝ) ^ 2 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  change rotatedHit μ s ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ) ^ 2 by positivity)
  apply (square_hit_moment μ hp hm s d B hd hd1 hB hs hb).trans
  have hm₁ : (p : ℝ) ^ 2 * (B / p) = p * B := by field_simp
  have hm₂ : (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) = 1 := by field_simp
  rw [mul_add, mul_add, hm₁, hm₂]
  nlinarith only [mul_nonneg (mul_nonneg hp'.le hB) (sq_nonneg d)]

-- The prime and ring moduli may also be the same. Test the singleton at modulus one.
example (μ : ZMod 1 → ℝ) (hm : μ 0 = 1) (s : (ZMod 1)ˣ) :
    rotatedHit μ s = 1 := by
  have hh (i : ZMod 1) : μ i = 1 := (congrArg μ (Subsingleton.elim i 0)).trans hm
  simp [rotatedHit, hh]

-- The higher-moment recurrence has effective cost B^2 at the fourth moment.
example (N m : ℕ) [NeZero N] [NeZero m] (hmN : m ∣ N)
    (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (δ B : ℝ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ δ)
    (hb : ∀ i : ZMod N, i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    ∑ i, ‖cyclicSum μ i‖ ^ 4 ≤ δ * (N * ∑ x, μ x ^ 2) + m * (B ^ 2 * (1 - δ)) + 1 := by
  rw [← cyclic_plancherel]
  exact cyclic_moment μ hp hm hmN δ B 2 hd hd1 hB hs hb
