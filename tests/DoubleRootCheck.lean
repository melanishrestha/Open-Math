import DoubleRoot
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
open Erdos11 Finset Polynomial

-- Modulo 25, t+1 = 5 is nonzero but is a zero divisor.
example : 2 * ({1, 7} : Finset (ZMod 25)).card ≤ 4 + 1 := by
  let : Fact (1 < (25 : ℕ)) := ⟨by decide⟩
  have hr : IsUnit (8 : ZMod 25) := (ZMod.isUnit_iff_coprime 8 25).mpr (by decide)
  have ha : IsUnit ((1 : ZMod 25) - 7) := by
    rw [show (1 : ZMod 25) - 7 = (19 : ℕ) by decide]
    exact (ZMod.isUnit_iff_coprime 19 25).mpr (by decide)
  apply shifted_root_bound (t := 4) _ (by decide) (by decide) hr
  · intro x hx y hy hne
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact ha
    · simpa only [neg_sub] using ha.neg
    · exact (hne rfl).elim
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide

-- The coefficient condition cannot be dropped over a prime field.
example : (7 : ZMod 7) = 0 ∧
    (∀ x ∈ ({2, 3, 4, 5, 6} : Finset (ZMod 7)), x^6 = 1 ∧ (1 - x)^6 = 1) ∧
    6 + 1 < 2 * ({2, 3, 4, 5, 6} : Finset (ZMod 7)).card := by
  refine ⟨by decide, ?_, by decide⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
