module
public import WalkLower
public import WalkBound

/-!
# Oriented three-edge walks

An oriented edge e has source src e and target src (flip e).
Each walk specifies its middle edge and two edges pointing out from
its ends. This encoding includes all backtracks. We combine the lower
bound from the degrees and the upper bound from the Fourier comparison.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {E V J : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  [Fintype J] [DecidableEq J] {N : ℕ} [NeZero N]

/-- A middle edge, an outward edge at its source and one at its target. -/
abbrev ThreeWalk (src : E → V) (flip : E ≃ E) :=
  Σ e : E, {f : E // src f = src e} × {g : E // src g = src (flip e)}

omit [Fintype V] in
theorem three_walk_count (src : E → V) (flip : E ≃ E) :
    (Fintype.card (ThreeWalk src flip) : ℝ) =
      ∑ e, multiplicityOf src (src e) * multiplicityOf src (src (flip e)) := by
  unfold ThreeWalk
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_subtype, Nat.cast_sum,
    Nat.cast_mul, multiplicityOf]

private def turn (src : E → V) (flip : E ≃ E) (hi : ∀ e, flip (flip e) = e)
    (w : ThreeWalk src flip) : ThreeWalk src flip :=
  ⟨flip w.1, w.2.2, ⟨w.2.1.val, by rw [hi]; exact w.2.1.property⟩⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
private theorem turn_twice (src : E → V) (flip : E ≃ E) (hi : ∀ e, flip (flip e) = e) :
    Function.Involutive (turn src flip hi) := by
  rintro ⟨e, ⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [turn]
  have aux (e' : E) (he : e' = e) (ua : src a = src e') (ub : src b = src (flip e')) :
      (⟨e', ⟨a, ua⟩, ⟨b, ub⟩⟩ : ThreeWalk src flip) = ⟨e, ⟨a, ha⟩, ⟨b, hb⟩⟩ := by
    subst e'
    rfl
  exact aux _ (hi e) _ _

/-- Record the first sum, last vertex and central sum. -/
def walkOutput (src : E → V) (flip : E ≃ E) (lab : E → J)
    (w : ThreeWalk src flip) : (J × V) × J :=
  ((lab w.2.1, src (flip w.2.2)), lab w.1)

/-- A bound on the sixth power of the number of oriented edges. -/
theorem edge_collision_bound (src : E → V) (flip : E ≃ E) (hi : ∀ e, flip (flip e) = e)
    (lab : E → J) (v : V → ZMod N) (c : J → ZMod N)
    (hl : ∀ e, c (lab e) = v (src e) + v (src (flip e)))
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf c) i‖ ≤ B) :
    (N : ℝ) * (Fintype.card E : ℝ) ^ 6 ≤
      (Fintype.card V : ℝ) ^ 4 * ((∑ z, multiplicityOf (walkOutput src flip lab) z ^ 2) *
        (Fintype.card J * (Fintype.card (J × V) : ℝ)^2 +
          B * (N * Fintype.card (J × V)))) := by
  let rev := Function.Involutive.toPerm (turn src flip hi) (turn_twice src flip hi)
  let last := fun w : ThreeWalk src flip ↦ src (flip w.2.2)
  let pen := fun w : ThreeWalk src flip ↦ src (flip w.1)
  let first := fun w : ThreeWalk src flip ↦ lab w.2.1
  let mid := fun w : ThreeWalk src flip ↦ lab w.1
  have hf : ∀ w, c (first w) = v (last (rev w)) + v (pen (rev w)) := by
    intro w
    change c (lab w.2.1) = v (src (flip w.2.1)) + v (src (flip (flip w.1)))
    rw [hl, hi, w.2.1.property, add_comm]
  have hm : ∀ w, c (mid w) = v (pen (rev w)) + v (pen w) := by
    intro w
    change c (lab w.1) = v (src (flip (flip w.1))) + v (src (flip w.1))
    rw [hl, hi]
  have hu := three_edge_bound v c last pen first mid rev (turn_twice src flip hi)
    hf hm B hb hB
  have hd := three_edge_degree_lower src flip
  rw [← three_walk_count] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (Fintype.card V : ℝ) ^ 4 by positivity))
  rw [mul_left_comm, show (6 : ℕ) = 3 * 2 by decide, pow_mul,
    show (4 : ℕ) = 2 * 2 by decide, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hd 2) (Nat.cast_nonneg _)

end Erdos11
end

#print axioms Erdos11.three_walk_count
#print axioms Erdos11.edge_collision_bound
