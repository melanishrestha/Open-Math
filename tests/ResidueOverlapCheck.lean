import ResidueOverlap
import Mathlib.Tactic.NormNum

open Erdos11 Finset

-- A common period strictly larger than the lcm, with noncoprime moduli.
-- The individual point masses are 1/16 and 1/36. Their product needs a factor 4.
example (q : ZMod 24 × ZMod 24) (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) :
    residuePairMean (fun p ↦
      if residuePair h₄ p = residuePair h₄ q ∧ residuePair h₆ p = residuePair h₆ q
        then 1 else 0) = 4 * (1 / 16) * (1 / 36) := by
  rw [residuePairMean_point]
  norm_num [show Nat.lcm 4 6 = 12 by decide]

-- Singleton rectangles satisfy the same upper bound for every choice of residues.
example (a b : ZMod 4) (c d : ZMod 6) (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) :
    residuePairMean (fun p ↦ residueRectangle {a} {b} (residuePair h₄ p) *
      residueRectangle {c} {d} (residuePair h₆ p)) ≤ 1 / 144 := by
  have h := residueRectangle_overlap h₄ h₆ {a} {b} {c} {d}
  norm_num [show Nat.gcd 4 6 = 2 by decide] at h
  exact h

-- No invertibility is needed, even for a constant row condition.
example (f : ZMod 4 → ZMod 4) (b : ZMod 6) (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) :
    residuePairMean (fun p ↦ residueGraph f (residuePair h₄ p) *
      residueGraph (fun _ ↦ b) (residuePair h₆ p)) ≤ 1 / 6 := by
  have h := residueGraph_overlap h₄ h₆ f (fun _ ↦ b)
  norm_num [show Nat.gcd 4 6 = 2 by decide] at h
  exact h

-- Coprimality removes the loss, including for general nonnegative weights.
example {m n L : ℕ} [NeZero m] [NeZero n] [NeZero L]
    (hm : m ∣ L) (hn : n ∣ L) (hc : Nat.Coprime m n)
    (F : ZMod m × ZMod m → ℝ) (G : ZMod n × ZMod n → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) :
    residuePairMean (fun p ↦ F (residuePair hm p) * G (residuePair hn p)) ≤
      residuePairMean F * residuePairMean G := by
  simpa only [hc.gcd_eq_one, Nat.cast_one, one_pow, one_mul] using
    residuePairMean_overlap hm hn F G hF hG

-- The finite product estimate also applies to a dependent family of graphs.
example {ι : Type*} [Fintype ι] {L : ℕ} [NeZero L]
    (r : ι → ℕ) [∀ i, NeZero (r i)] (h : ∀ i, r i ∣ L)
    (f : ∀ i, ZMod (r i) → ZMod (r i)) :
    residuePairMean (fun p ↦ ∏ i, residueGraph (f i) (residuePair (h i) p)) ≤
      ((∏ i, (r i : ℝ)) / (↑(univ.lcm r) : ℝ))^2 * ∏ i, (1 : ℝ) / r i := by
  simpa only [residuePairMean_graph] using
    residuePairMean_prod r h (fun i ↦ residueGraph (f i))
      (by intro i p; unfold residueGraph; split <;> simp)
