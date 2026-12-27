import Clipping
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

open Finset Erdos11
noncomputable section

-- Two independent rare large charges. The pointwise polynomial is 9 when
-- both occur, although the available bound on avoidance is then just 0.
private def p (a : Bool) : ℝ := if a then 1 / 8 else 7 / 8
private def x (a : Bool) (_ : ℕ) : ℝ := if a then 4 else 0
private def z (a b : Bool) : ℝ := if a || b then 0 else 1
private def k (_ _ : ℕ) : ℝ := 1
private def w (_ : ℕ) : ℝ := 1 / 2
private def outcomes : Finset Bool := {true, false}

example : z true true < crossBound {0} {0} k (x true) (x true) := by
  norm_num [z, crossBound, k, x]

example : (1 : ℝ) / 4 ≤ ∑ a ∈ outcomes, p a * ∑ b ∈ outcomes, p b * z a b := by
  have unit : ∑ a ∈ outcomes, p a = 1 := by norm_num [outcomes, p]
  have pw : ∀ a ∈ outcomes, 0 ≤ p a := by
    intro a _
    cases a <;> norm_num [p]
  have pos : ∀ a ∈ outcomes, ∀ i ∈ ({0} : Finset ℕ), 0 ≤ x a i := by
    intro a _ i _
    cases a <;> norm_num [x]
  have price : ∀ i ∈ ({0} : Finset ℕ), ∑ a ∈ outcomes, p a * x a i ≤ w i := by
    intro i _
    norm_num [outcomes, p, x, w]
  have fac : ∑ i ∈ ({0} : Finset ℕ), w i ≤ 1 := by norm_num [w]
  have lower : (1 : ℝ) / 4 = crossBound {0} {0} k w w := by norm_num [crossBound, k, w]
  rw [lower]
  refine clipped_cross_bound {0} {0} k (fun _ _ _ _ ↦ le_rfl)
    outcomes outcomes p p unit unit pw pw x x pos pos w w price price fac fac z ?_ ?_
  · intro a _ b _
    cases a <;> cases b <;> norm_num [z]
  · intro a _ ha b _
    cases a
    · cases b <;> norm_num [x, k, z, crossBound]
    · norm_num [x] at ha

end
