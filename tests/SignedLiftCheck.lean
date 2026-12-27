import SignedLift

set_option autoImplicit false
open Finset Erdos11

-- Unfold the two signs separately, without any symmetry assumption on D.
example {G : Type*} [Fintype G] [AddCommGroup G] (D : G → ℝ) (x : G) :
    diffWeight (fun v ↦ ∑ a, D a * D (v-a)) x =
    ∑ z, diffWeight D z * diffWeight D (x-z) :=
  signedPairWeight_diff false D x

example {G : Type*} [Fintype G] [AddCommGroup G] (D : G → ℝ) (x : G) :
    diffWeight (diffWeight D) x = ∑ z, diffWeight D z * diffWeight D (x-z) :=
  signedPairWeight_diff true D x

-- At shift zero lift the singleton difference level, retaining its full height.
example {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (D H : G → ℝ) (hd : ∀ a, 0 ≤ D a) (hdh : ∀ a, D a ≤ H a) :
    (∑ a, D a ^ 2) ^ 2 ≤ quadWeight H 0 := by
  let p := fun v : G ↦ if v = 0 then (1 : ℝ) else 0
  have hp (v : G) : 0 ≤ p v := by unfold p; split <;> norm_num
  have hlev (v : G) : (∑ a, D a ^ 2) * p v ≤ signedPairWeight true D v := by
    by_cases hv : v = 0
    · simp [p, hv, signedPairWeight, sq]
    · simp only [p, ite_eq_right hv, mul_zero]
      exact sum_nonneg fun a _ ↦ mul_nonneg (hd a) (hd _)
  obtain ⟨hl, he, hu⟩ := signed_pair_lift true D H p _ hd hdh hp
    (sum_nonneg fun _ _ ↦ sq_nonneg _) hlev 0
  have h0 : diffWeight p 0 = 1 := by simp [diffWeight, p]
  rw [h0, mul_one] at hl
  exact hl.trans (he.le.trans hu)

-- A shell given only by an integer representation count. P can be empty.
example {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (neg : Bool) (D H P : Finset G) (h : ℕ) (hdh : D ⊆ H)
    (hlev : ∀ v ∈ P, h ≤ #{a ∈ D | (if neg then a-v else v-a) ∈ D}) :
    let w : G → ℝ := fun a ↦ if a ∈ H then 1 else 0
    ((h : ℝ)^2 * ∑ s, ∑ t, sharedWeight P w s t ^ 2) ^ 3 ≤
    (∑ x, diffWeight w x ^ 3) ^ 2 * ∑ x, quadWeight w x ^ 3 := by
  intro w
  let d := fun a ↦ if a ∈ D then (1 : ℝ) else 0
  apply signed_sharedWeight_cube neg d w P h
  · intro a
    unfold d
    split <;> norm_num
  · intro a
    by_cases ha : a ∈ D
    · simp [w, d, ha, hdh ha]
    · unfold d w
      split_ifs <;> norm_num
  · positivity
  · intro v hv
    simpa only [d, signedPairWeight, ite_mul, one_mul, zero_mul, sum_ite_mem,
      univ_inter, sum_boole] using
      (Nat.cast_le.mpr (hlev v hv) :
        (h : ℝ) ≤ (#{a ∈ D | (if neg then a-v else v-a) ∈ D} : ℝ))

-- High-branch equality for every loss through the Cauchy crossover.
example (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/108) :
    let a := 1/144 - 11*c/4
    let δ := a + 2*c
    let m := 5/3 - δ
    let E := 13/3 + δ + 4*a + 12*c
    let q := 52/9 - δ/3
    (16/9 + 2*m - 5*δ/3 - 2*a - 8*c = (E+q)/2) ∧ 1/144 - 11*c/4 ≤ a := by
  intro a δ m E q
  let μ := 13/9 + δ/3
  let u := 2 - m
  constructor
  · unfold q E m δ a
    ring
  apply signed_family_from_triangle a c δ 0 μ m u 0 0 c E q
  · unfold δ a
    linarith
  · unfold δ
    ring
  · exact le_rfl
  · intro _
    have h := le_max_right ((15 : ℝ)/2) ((11 + 3*μ - 3*δ)/2)
    unfold μ at *
    linarith only [h]
  · unfold u
    ring
  · unfold μ u m
    exact le_of_eq (by ring)
  · exact le_rfl
  · exact le_rfl
  · exact hc
  · simp
  · apply le_max_of_le_left
    simp [E]
  · apply le_max_of_le_left
    unfold q μ
    exact le_of_eq (by ring)
  · unfold q E u m δ a
    exact le_of_eq (by ring)

-- Dense with e=a>0. Only the second energy bound is large enough.
example :
    (13/3 + 4*(1/18 + 1/18) : ℝ) < 89/18 ∧ (1/144 : ℝ) ≤ 1/18 := by
  constructor
  · norm_num
  have h := signed_family_exponents (1/18) 0 0 (1/18) (133/72) 0 0 0 (89/18) (52/9)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
    (le_max_of_le_right (by norm_num)) (by norm_num) (by norm_num)
  simpa using h

-- The dense mass bound uses a alone. The defined dilation loss can be positive.
example (a δ m E q : ℝ) (ha : δ ≤ a) (hm : 5/3 - δ ≤ m)
    (hE : E ≤ max (13/3 + δ + 4*a) (11/12 + δ/2 + 3*a + 2*m))
    (hq : q ≤ 52/9 - δ/3)
    (hrev : 16/9 + 2*m - 5*δ/3 - 2*a ≤ (E+q)/2) :
    1/144 ≤ a := by
  have h := signed_family_exponents a 0 δ (a - δ) m 0 0 0 E q
    (by ring) (sub_nonneg.mpr ha) le_rfl le_rfl le_rfl (by norm_num)
    (by simpa using hm)
    (hE.trans (max_le_max (by linarith only [ha]) (by linarith only [ha]))) hq
    (by simpa using hrev)
  simpa using h
