module
public import ReverseWeight

/-!
# Counting three-edge walks

For a list of oriented edges equipped with a permutation that reverses the
edges, the sum over edges of the product of the two endpoint degrees is at
least the cube of the number of edges divided by the square of the number
of vertices. We keep the inequality valid for the empty graph as well.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

private theorem degree_tangent {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    3 * t ^ 2 ≤ a * b + t ^ 3 * (a⁻¹ + b⁻¹) := by
  let u := √(a * b)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have he : u ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have ham : 0 ≤ a+b-2*u := by
    by_contra! hh
    have hsum : 0 < 2*u + (a+b) := by positivity
    nlinarith only [he, sq_nonneg (a-b), mul_neg_of_neg_of_pos hh hsum]
  field_simp
  nlinarith only [mul_nonneg ham (pow_nonneg ht 3),
    mul_nonneg (sq_nonneg (u-t)) (show 0 ≤ u * (u+2*t) by positivity),
    congrArg (fun v : ℝ ↦ v ^ 2 - 3*t^2*v) he]

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

private theorem reciprocal_sum (src : E → V) :
    ∑ e, (multiplicityOf src (src e))⁻¹ ≤ (Fintype.card V : ℝ) := by
  rw [← multiplicity_sum src (fun x ↦ (multiplicityOf src x)⁻¹)]
  calc
    _ ≤ ∑ _ : V, (1 : ℝ) := by
      refine sum_le_sum fun v _ ↦ ?_
      by_cases hv : multiplicityOf src v = 0
      · simp [hv]
      · rw [mul_inv_cancel₀ hv]
    _ = _ := by simp

/-- Both orientations are counted. The permutation can be any pairing of
edge sources with targets, keeping the two marginal lists the same. -/
theorem three_edge_degree_lower (src : E → V) (rev : E ≃ E) :
    (Fintype.card E : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 2 *
      ∑ e, multiplicityOf src (src e) * multiplicityOf src (src (rev e)) := by
  cases isEmpty_or_nonempty E with
  | inl hempty => simp
  | inr hne =>
    have : Nonempty V := hne.map src
    have hv : 0 < (Fintype.card V : ℝ) := by positivity
    let t := (Fintype.card E : ℝ) / Fintype.card V
    have ht : 0 ≤ t := by unfold t; positivity
    let f := fun e ↦ multiplicityOf src (src e)
    have hp : ∀ e, 0 < f e := by
      intro e
      unfold f multiplicityOf
      rw [Nat.cast_pos]
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have ha := sum_le_sum (s := univ) fun e _ ↦ degree_tangent (hp e) (hp (rev e)) ht
    have hperm : ∑ e, (f (rev e))⁻¹ = ∑ e, (f e)⁻¹ :=
      Fintype.sum_equiv rev _ _ fun _ ↦ rfl
    rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_add_distrib, hperm] at ha
    have hd := mul_le_mul_of_nonneg_left
      (add_le_add (reciprocal_sum src) (reciprocal_sum src)) (pow_nonneg ht 3)
    have hpw := le_trans ha (add_le_add_right hd _)
    have hfinal := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hpw)
      (sq_nonneg (Fintype.card V : ℝ))
    refine le_trans (le_of_eq ?_) hfinal
    unfold t
    field_simp
    ring

end Erdos11
end
#print axioms Erdos11.three_edge_degree_lower
