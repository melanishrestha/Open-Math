module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Deletion ratios on a finite graph

We work directly with the deletion identity.  For an independence polynomial
with alternating signs, w is the nonnegative weight of a vertex and K its
set of compatible vertices.  The inequality also holds for arbitrary K
when a positive function with this identity exists.
-/

@[expose] public section
namespace Erdos11

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- On enlarging a family, the quotient of its value by the value on
a fixed compatible part can only decrease.  The division-free version
is convenient for the mixed terms in the probability bound. -/
theorem deletion_comparison
    (q : Finset ι → ℝ) (w : ι → ℝ) (K : ι → Finset ι)
    (hq : ∀ t, 0 < q t) (hw : ∀ i, 0 ≤ w i)
    (del : ∀ (i : ι) (t : Finset ι), i ∈ t →
      q t = q (t.erase i) - w i * q (t.erase i ∩ K i))
    (t s k : Finset ι) (hs : s ⊆ t) :
    q (s ∩ k) * q t ≤ q s * q (t ∩ k) := by
  induction t using Finset.strongInductionOn generalizing s k with
  | _ t ih =>
    by_cases he : t ⊆ s
    · rw [Subset.antisymm hs he, mul_comm]
    obtain ⟨i,hit,his⟩ := Finset.exists_of_ssubset (show s ⊂ t from ⟨hs,he⟩)
    let r := t.erase i
    have hr : r ⊂ t := erase_ssubset hit
    have hsr : s ⊆ r := by
      intro j hj
      exact mem_erase.mpr ⟨fun h ↦ his (h ▸ hj),hs hj⟩
    have h0 := ih r hr s k hsr
    have hstep : q t * q (r ∩ k) ≤ q r * q (t ∩ k) := by
      by_cases him : i ∈ k
      · have hd := del i (t ∩ k) (mem_inter.mpr ⟨hit,him⟩)
        have ht : (t ∩ k).erase i = r ∩ k := by
          ext j
          simp only [r,mem_erase,mem_inter,and_assoc]
        rw [ht] at hd
        have hc := ih r hr (r ∩ k) (K i) inter_subset_left
        rw [del i t hit, hd]
        change (q r - w i * q (r ∩ K i)) * q (r ∩ k) ≤ _
        linarith only [mul_le_mul_of_nonneg_left hc (hw i)]
      · have ht : t ∩ k = r ∩ k := by
          ext j
          simp only [r,mem_erase,mem_inter]
          exact ⟨fun h ↦ ⟨⟨fun e ↦ him (e ▸ h.2), h.1⟩,h.2⟩,
            fun h ↦ ⟨h.1.2,h.2⟩⟩
        rw [ht]
        apply mul_le_mul_of_nonneg_right _ (hq _).le
        exact (del i t hit).le.trans (sub_le_self _ (mul_nonneg (hw i) (hq _).le))
    apply le_of_mul_le_mul_right _ (hq r)
    calc
      q (s ∩ k) * q t * q r = (q (s ∩ k) * q r) * q t := by ring
      _ ≤ (q s * q (r ∩ k)) * q t := mul_le_mul_of_nonneg_right h0 (hq _).le
      _ = q s * (q t * q (r ∩ k)) := by ring
      _ ≤ q s * (q r * q (t ∩ k)) := mul_le_mul_of_nonneg_left hstep (hq _).le
      _ = q s * q (t ∩ k) * q r := by ring


/-- A family with lower deletion inequalities dominates the given
positive solution of the deletion identities in every nested ratio. -/
theorem avoidance_ratio
    (a q : Finset ι → ℝ) (w : ι → ℝ) (K : ι → Finset ι)
    (hq : ∀ t, 0 < q t) (hw : ∀ i, 0 ≤ w i)
    (del : ∀ (i : ι) (t : Finset ι), i ∈ t →
      q t = q (t.erase i) - w i * q (t.erase i ∩ K i))
    (avoid : ∀ (i : ι) (t : Finset ι), i ∈ t →
      a (t.erase i) - w i * a (t.erase i ∩ K i) ≤ a t)
    (t s : Finset ι) (hs : s ⊆ t) :
    a s * q t ≤ a t * q s := by
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    by_cases he : t ⊆ s
    · rw [Subset.antisymm hs he]
    obtain ⟨i,hit,his⟩ := Finset.exists_of_ssubset (show s ⊂ t from ⟨hs,he⟩)
    let r := t.erase i
    have hr : r ⊂ t := erase_ssubset hit
    have hsr : s ⊆ r := by
      intro j hj
      exact mem_erase.mpr ⟨fun h ↦ his (h ▸ hj),hs hj⟩
    have h0 := ih r hr s hsr
    have heach : a r * q t ≤ a t * q r := by
      have h1 := ih r hr (r ∩ K i) inter_subset_left
      rw [del i t hit]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (avoid i t hit) (hq r).le)
      change a r * (q r - w i * q (r ∩ K i)) ≤ (a r - w i * a (r ∩ K i)) * q r
      linarith only [mul_le_mul_of_nonneg_left h1 (hw i)]
    apply le_of_mul_le_mul_right _ (hq r)
    calc
      a s * q t * q r = (a s * q r) * q t := by ring
      _ ≤ (a r * q s) * q t := mul_le_mul_of_nonneg_right h0 (hq t).le
      _ = (a r * q t) * q s := by ring
      _ ≤ (a t * q r) * q s := mul_le_mul_of_nonneg_right heach (hq s).le
      _ = a t * q s * q r := by ring

end Erdos11

#print axioms Erdos11.deletion_comparison
#print axioms Erdos11.avoidance_ratio
