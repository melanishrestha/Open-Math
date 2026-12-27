import Common

set_option autoImplicit false
open Finset Erdos11

-- Both directions use unnormalized counts, even when the two sets differ.
example {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (P H : Finset G) :
    ∑ s, ∑ t, (∑ x ∈ P, (if s-x ∈ H then (1:ℝ) else 0) *
      (if t-x ∈ H then (1:ℝ) else 0))^2 =
    ∑ z, diffWeight (fun a ↦ if a ∈ P then 1 else 0) z *
      diffWeight (fun b ↦ if b ∈ H then 1 else 0) z ^ 2 :=
  sharedWeight_reverse P (fun b ↦ if b ∈ H then 1 else 0)

-- Lower estimate for a minimum degree bound on the surviving vertices.
example {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (P H S : Finset G) (d : ℕ)
    (hn : ∀ a ∈ P, d ≤ #{h ∈ H | a+h ∈ S}) :
    let p : G → ℝ := fun x ↦ if x ∈ P then 1 else 0
    let w : G → ℝ := fun x ↦ if x ∈ S then 1 else 0
    (d:ℝ)^2 * (∑ z, diffWeight p z ^ 2) ≤
      (H.card:ℝ) * ∑ s, ∑ t, w s * w t * sharedWeight H p s t * diffWeight p (s-t) := by
  intro p w
  apply sharedWeight_lower H p w d
  · intro a
    simp only [p]
    split <;> norm_num
  · positivity
  · intro a ha
    have ha' : a ∈ P := by simpa [p] using ha
    have h := hn a ha'
    simpa [w] using (Nat.cast_le.mpr h : (d:ℝ) ≤ (#{h ∈ H | a+h ∈ S} : ℝ))

#print axioms Erdos11.signed_image_exponents
