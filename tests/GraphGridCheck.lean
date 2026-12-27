import GraphGrid

open Erdos11 Finset
set_option autoImplicit false

-- The period can exceed the lcm. The two identity maps attain the bound.
example (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) (f : ZMod 4 → ZMod 4) (b : ZMod 6) :
    residuePairMean (fun p ↦ residueGraph f (residuePair h₄ p) *
      residueGraph (fun _ ↦ b) (residuePair h₆ p)) ≤ 1 / 12 ∧
    residuePairMean (fun p ↦ residueGraph id (residuePair h₄ p) *
      residueGraph id (residuePair h₆ p)) = 1 / 12 := by
  have h := residueGraph_overlap_le_lcm h₄ h₆ f (fun _ ↦ b)
  have he := residueGraph_overlap_id h₄ h₆
  norm_num [show Nat.lcm 4 6 = 12 by decide] at h he
  exact ⟨h, he⟩

-- Both diagonal terms and both ordered off-diagonal terms occur.
example (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (fun p ↦ residueGraphCount {4,6} f p ^ 2) ≤ 7 / 12 ∧
    residuePairMean (m := 24) (fun p ↦ residueGraphCount {4,6} (fun _ ↦ id) p ^ 2) =
      7 / 12 := by
  have hs : ∀ m ∈ ({4,6} : Finset ℕ), m ∣ 24 := by decide
  have h := residueGraphCount_secondMoment_lcm_grid _ hs f
  have he := residueGraphCount_secondMoment_id _ hs
  norm_num [show Nat.lcm 4 6 = 12 by decide, show Nat.lcm 6 4 = 12 by decide] at h he
  exact ⟨h, he⟩

-- A numerical harmonic cube for four moduli.
example (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (fun p ↦ residueGraphCount (Icc 1 4) f p ^ 2) ≤
      15625 / 1728 := by
  have h := residueGraphCount_secondMoment_harmonic_cube 4
    (L := 24) (by decide) f
  norm_num [show Icc 1 (4 : ℕ) = {1,2,3,4} by decide] at h
  exact h

-- Either the linear or the logarithmic bound can be used.
example {L : ℕ} [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      min (4 * (M : ℝ)) ((1 + Real.log M)^3) :=
  le_min (residueGraphCount_secondMoment M hL f)
    (residueGraphCount_secondMoment_log_cube M hL f)

-- There is no positivity requirement on the size of the grid.
example : (∑ m ∈ Icc 1 (0 : ℕ), ∑ n ∈ Icc 1 (0 : ℕ), (1 : ℝ) / (m.lcm n : ℝ)) ≤ 0 := by
  exact (lcm_grid_le_harmonic_cube 0).trans (by simp)
