module

public import GcdGrid
public import ResidueOverlap
public import Mathlib.Algebra.BigOperators.Field

/-!
# Second moments over a grid of moduli

The squared sum of residue tests expands over ordered pairs of moduli.
A mean bound of `C / m` on the test at modulus `m` makes the second
moment at most `C²` times the gcd grid. The full grid has linear size
in the largest modulus after weighting.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {L : ℕ}

/-- Evaluate each test on the reductions of a common residue pair. -/
def residueSum (s : Finset ℕ) (F : ∀ m, ZMod m × ZMod m → ℝ) (p : ZMod L × ZMod L) : ℝ :=
  ∑ m ∈ s, F m (p.1.val, p.2.val)

private theorem residueSum_square [NeZero L] (s : Finset ℕ)
    (F : ∀ m, ZMod m × ZMod m → ℝ) :
    residuePairMean (m := L) (fun p ↦ residueSum s F p ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, residuePairMean (m := L)
        (fun p ↦ F m (p.1.val, p.2.val) * F n (p.1.val, p.2.val)) := by
  simp only [residuePairMean, residueSum, sq, sum_mul_sum, ← sum_div]
  rw [sum_comm]
  exact congrArg (· / ((L : ℝ) * L)) (sum_congr rfl fun _ _ ↦ sum_comm)

/-- All ordered overlaps are included, with no independence assumption. -/
theorem residueSum_secondMoment_grid [NeZero L] (s : Finset ℕ) (hs : ∀ m ∈ s, m ∣ L)
    (F : ∀ m, ZMod m × ZMod m → ℝ) (C : ℝ)
    (hF : ∀ m ∈ s, ∀ p, 0 ≤ F m p)
    (hmean : ∀ m ∈ s, ∀ [NeZero m], residuePairMean (F m) ≤ C / m) :
    residuePairMean (m := L) (fun p ↦ residueSum s F p ^ 2) ≤
      C^2 * ∑ m ∈ s, ∑ n ∈ s, (m.gcd n : ℝ)^2 / (m * (n : ℝ)) := by
  have hnonneg (m) (hm : m ∈ s) [NeZero m] : 0 ≤ residuePairMean (F m) :=
    div_nonneg (sum_nonneg fun p _ ↦ hF m hm p) (sq_nonneg _)
  have hpos (m) (hm : m ∈ s) : NeZero m :=
    ⟨(Nat.pos_of_dvd_of_pos (hs m hm) (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  rw [residueSum_square, mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  have : NeZero m := hpos m hm
  have : NeZero n := hpos n hn
  calc
    _ ≤ (m.gcd n : ℝ)^2 * residuePairMean (F m) * residuePairMean (F n) := by
      simpa only [residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
        residuePairMean_overlap (hs m hm) (hs n hn) (F m) (F n) (hF m hm) (hF n hn)
    _ ≤ (m.gcd n : ℝ)^2 * (C / m) * (C / n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hmean m hm) (sq_nonneg _)) (hmean n hn)
        (hnonneg n hn) (mul_nonneg (sq_nonneg _) ((hnonneg m hm).trans (hmean m hm)))
    _ = _ := by
      rw [mul_assoc, div_mul_div_comm, ← sq, ← mul_div_assoc, ← mul_div_assoc, mul_comm _ (C^2)]

/-- Linear second moment for arbitrary nonnegative weights over the full interval. -/
theorem residueSum_secondMoment [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (F : ∀ m, ZMod m × ZMod m → ℝ) (C : ℝ)
    (hF : ∀ m ∈ Icc 1 M, ∀ p, 0 ≤ F m p)
    (hmean : ∀ m ∈ Icc 1 M, ∀ [NeZero m], residuePairMean (F m) ≤ C / m) :
    residuePairMean (m := L) (fun p ↦ residueSum (Icc 1 M) F p ^ 2) ≤
      4 * M * C^2 := by
  rw [mul_comm (4 * (M : ℝ))]
  exact (residueSum_secondMoment_grid _ hL F C hF hmean).trans
    (mul_le_mul_of_nonneg_left (gcd_grid_le_four_mul M) (sq_nonneg C))

/-- Number of moduli where the second residue equals a prescribed function
of the first. The functions may be different for every modulus. -/
def residueGraphCount (s : Finset ℕ) (f : ∀ m, ZMod m → ZMod m)
    (p : ZMod L × ZMod L) : ℝ :=
  residueSum s (fun m ↦ residueGraph (f m)) p

theorem residueGraphCount_mean [NeZero L] (s : Finset ℕ) (hs : ∀ m ∈ s, m ∣ L)
    (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (residueGraphCount s f) = ∑ m ∈ s, (1 : ℝ) / m := by
  unfold residuePairMean residueGraphCount residueSum
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  have : NeZero m := ⟨(Nat.pos_of_dvd_of_pos (hs m hm) (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  simpa only [residuePairMean, residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
    (residuePairMean_reduce (hs m hm) (residueGraph (f m))).trans (residuePairMean_graph (f m))

/-- A single graph condition per modulus gives the bound `4 M`. -/
theorem residueGraphCount_secondMoment [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      4 * (M : ℝ) := by
  simpa only [residueGraphCount, one_pow, mul_one] using
    residueSum_secondMoment M hL (fun m ↦ residueGraph (f m)) 1
      (by intro m _ p; unfold residueGraph; split <;> simp)
      (by intro m _ _; rw [residuePairMean_graph])

end Erdos11
end

#print axioms Erdos11.residueSum_secondMoment_grid
#print axioms Erdos11.residueSum_secondMoment
#print axioms Erdos11.residueGraphCount_mean
#print axioms Erdos11.residueGraphCount_secondMoment
