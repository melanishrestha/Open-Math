module
public import Deletion
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A clique of low labels

Apply a family of high deletion inequalities and a union estimate.
The probabilities need only satisfy the stated algebraic bounds.
-/

@[expose] public section
namespace Erdos11

open Finset
variable {ι L : Type*} [DecidableEq ι]

/-- Avoiding one further family of events. No independence is needed
between the low events themselves. -/
theorem low_union_bound
    (a q : Finset ι → ℝ) (w : ι → ℝ) (K : ι → Finset ι)
    (hq : ∀ t, 0 < q t) (hw : ∀ i, 0 ≤ w i)
    (del : ∀ (i : ι) (t : Finset ι), i ∈ t →
      q t = q (t.erase i) - w i * q (t.erase i ∩ K i))
    (avoid : ∀ (i : ι) (t : Finset ι), i ∈ t →
      a (t.erase i) - w i * a (t.erase i ∩ K i) ≤ a t)
    (base : q ∅ ≤ a ∅)
    (t : Finset ι) (s : Finset L) (v : L → ℝ) (A : L → Finset ι)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hA : ∀ i ∈ s, A i ⊆ t)
    (P : ℝ) (hp : 0 ≤ P) (h : a t - ∑ i ∈ s, v i * a (A i) ≤ P) :
    q t - ∑ i ∈ s, v i * q (A i) ≤ P := by
  have hr := avoidance_ratio a q w K hq hw del avoid t
  have hq0 : q t ≤ a t := by
    apply le_of_mul_le_mul_right _ (hq ∅)
    rw [mul_comm (q t)]
    exact (mul_le_mul_of_nonneg_right base (hq t).le).trans (hr ∅ (empty_subset t))
  apply le_of_mul_le_mul_right _ ((hq t).trans_le hq0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq0 hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (hq t).le)
  rw [sub_mul, sub_mul, mul_comm (q t) (a t), sum_mul, sum_mul]
  refine sub_le_sub_left (sum_le_sum ?_) _
  intro i hi
  rw [mul_assoc, mul_assoc, mul_comm (q (A i))]
  exact mul_le_mul_of_nonneg_left (hr _ (hA i hi)) (hv i hi)

end Erdos11

#print axioms Erdos11.low_union_bound
