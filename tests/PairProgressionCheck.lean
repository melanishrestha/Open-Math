import PairProgression
import Mathlib.Tactic.NormNum.Prime

open Erdos11 Finset
set_option autoImplicit false

-- Test the row with one exponent zero, including the corner (0, 0).
example {a d : ℕ} (hd : 0 < d) (ha : Odd a) (h : ∀ t : ℕ, ¬ Two (a + d * t)) :
    ∃ r : ℕ → ℕ, ∀ i : ℕ, ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ p ^ 2 ∣ d ∧ 2 ^ i + 1 ≡ r p [MOD p ^ 2] := by
  obtain ⟨P, hp, hdiv, r, he⟩ := two_progression_cover hd ha h
  refine ⟨r, fun i => ?_⟩
  obtain ⟨p, hm, hi⟩ := he (i, 0)
  exact ⟨p, (hp p hm).1, (hp p hm).2, hdiv p hm, by simpa using hi⟩

-- Test the two deductions independently and together on genuine prime squares.
private theorem known : Wieferich 1093 ∧ Wieferich 3511 := by
  constructor <;> exact ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩

example : 10 ^ 6 < (1093 : ℕ) ^ 2 := by
  have h := wieferich_step_gt_exact (d := 1093 ^ 2) (W := {1093}) (by decide)
    (by simpa using known.1) (by simp) (by simp)
  simpa only [card_singleton, mem_singleton, ite_true,
    ite_eq_right (by decide : (3511 : ℕ) ≠ 1093)] using h

example : 10 ^ 7 < (3511 : ℕ) ^ 2 := by
  have h := wieferich_step_gt_exact (d := 3511 ^ 2) (W := {3511}) (by decide)
    (by simpa using known.2) (by simp) (by simp)
  simpa only [card_singleton, mem_singleton, ite_true,
    ite_eq_right (by decide : (1093 : ℕ) ≠ 3511)] using h

example : 10 ^ 13 < (1093 : ℕ) ^ 2 * 3511 ^ 2 ∧
    (1093 : ℕ) ^ 2 * 3511 ^ 2 < 10 ^ 14 := by
  refine ⟨?_, by decide⟩
  exact wieferich_step_gt_of_card (W := {1093, 3511}) (N := 2) (by decide)
    (by simpa using known) (by simp) (by decide) (by decide)

-- Without either known prime there are no deductions.
example {d : ℕ} (hd : 0 < d) {W : Finset ℕ} (hw : ∀ p ∈ W, Wieferich p)
    (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hne : W.Nonempty) (h1 : 1093 ∉ W) (h2 : 3511 ∉ W) :
    10 ^ (W.card * 10) < d := by
  simpa [h1, h2] using wieferich_step_gt_exact hd hw hdiv hne

example {d : ℕ} (hd : 0 < d) {W : Finset ℕ} (hw : ∀ p ∈ W, Wieferich p)
    (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hc : 2 ≤ W.card) :
    10 ^ ((W.card - 2) * 10 + 12) < d := by
  refine lt_of_le_of_lt ?_ (wieferich_step_gt_of_card hd hw hdiv hc le_rfl)
  apply Nat.pow_le_pow_right (by decide)
  omega

example {d : ℕ} (hd : 0 < d) {W : Finset ℕ} (hw : ∀ p ∈ W, Wieferich p)
    (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hc : 415 ≤ W.card) :
    10 ^ 4142 < d ∧ 10 ^ 4143 < d := by
  have h := wieferich_step_gt_of_card hd hw hdiv (by decide) hc
  rw [show (415 - 2 : ℕ) * 10 + 13 = 4143 by decide] at h
  exact ⟨wieferich_step_gt_415 hd hw hdiv hc, h⟩
