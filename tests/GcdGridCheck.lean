import GcdGrid

open Erdos11 Finset
set_option autoImplicit false

-- A real denominator can be cast from the product of the two natural numbers.
example (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / ↑(m * n)) ≤
      min ((M : ℝ) * (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^2) (4 * M) := by
  simp only [Nat.cast_mul]
  exact le_min (gcd_grid_le_harmonic M) (gcd_grid_le_four_mul M)

-- The logarithmic bound applies to arbitrary subgrids, including disjoint index sets.
example (M : ℕ) (A B : Finset ℕ) (ha : A ⊆ Icc 1 M) (hb : B ⊆ Icc 1 M) :
    (∑ m ∈ A, ∑ n ∈ B, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      (M : ℝ) * (1 + Real.log M)^2 := by
  refine le_trans ?_ (gcd_grid_le_log M)
  calc
    _ ≤ ∑ m ∈ A, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ)) :=
      sum_le_sum fun _ _ ↦ sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ ↦ by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha
      (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)

-- The two boundary grids have weights zero and one.
example : (∑ m ∈ Icc 1 (0 : ℕ), ∑ n ∈ Icc 1 (0 : ℕ),
    (m.gcd n : ℝ)^2 / (m * (n : ℝ))) = 0 := by simp

example : (∑ m ∈ Icc 1 (1 : ℕ), ∑ n ∈ Icc 1 (1 : ℕ),
    (m.gcd n : ℝ)^2 / (m * (n : ℝ))) = 1 := by simp

#print axioms Erdos11.gcd_grid_le_harmonic
#print axioms Erdos11.grid_harmonic_le_log
#print axioms Erdos11.gcd_grid_le_log
#print axioms Erdos11.gcd_grid_le_four_mul
