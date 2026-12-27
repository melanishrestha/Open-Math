import LocalBudget

open Erdos11.Ordered Finset

noncomputable section

-- Two coincident scores. Their common trigger is the second draw, but each
-- score also uses the earlier draw outside its support. The budget is tight.
private def law (_ b : Bool) : ℝ := if b then 1 / 8 else 7 / 8
private def scope (_ : Bool) : Finset Bool := {true}
private def score (_ : Bool) (y : Bool → Bool) : ℝ :=
  if y true = true ∧ y false = true then 1 / 2 else 0

private theorem law_nonneg (a b : Bool) : 0 ≤ law a b := by
  cases b <;> norm_num [law]

private theorem law_mass (a : Bool) : ∑ b, law a b = 1 := by
  norm_num [Fintype.univ_bool, law]

private theorem score_nonneg (i : Bool) (y : Bool → Bool) : 0 ≤ score i y := by
  unfold score
  split <;> norm_num

private theorem bound (i : Bool) :
    OrderedScore (B := fun _ ↦ Bool) law [false, true] (scope i) (score i) (1 / 16) := by
  refine ⟨[false], true, [], rfl, by simp [scope], by simp [scope], by simp [Stable], ?_⟩
  intro y
  cases h : y false <;> norm_num [mean, Fintype.univ_bool, score, law, h]

private theorem load (a : Bool) : ∑ j with a ∈ scope j, (1 : ℝ) / 4 ≤ 1 / 2 := by
  cases a <;> norm_num [scope, Fintype.univ_bool]

-- The weighted lower bound is (1 - 1/4)^2 for any starting assignment.
example (y : Bool → Bool) :
    9 / 16 ≤ success (B := fun _ ↦ Bool) (compatible scope) law score [false, true] y := by
  have h := ordered_local_lemma_of_budget (B := fun _ ↦ Bool)
    (w := fun _ ↦ 1 / 4) (c := fun _ ↦ 1 / 2) (p := fun _ ↦ 1 / 16)
    (S := scope) (F := score) law_nonneg law_mass score_nonneg bound
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    load (by intros; norm_num [scope]) y
  norm_num [Fintype.univ_bool] at h
  exact h

private theorem exp_bound (i : Bool) :
    1 / 16 ≤ 1 / 4 * Real.exp (-(∑ _a ∈ scope i, 2 * (1 / 2 : ℝ))) := by
  have h : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2))]
  have hh := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h
  rw [← Real.exp_add] at hh
  norm_num [scope] at hh ⊢
  linarith

-- Each singleton is automatically good. The conclusion for the whole
-- clique gives actual avoidance of the simultaneous trigger.
example : ∃ y : Bool → Bool, ¬ (y true = true ∧ y false = true) := by
  obtain ⟨y, hy⟩ := exists_ordered_assignment_of_exp_budget (B := fun _ ↦ Bool)
    (w := fun _ ↦ 1 / 4) (c := fun _ ↦ 1 / 2) (p := fun _ ↦ 1 / 16)
    (S := scope) (F := score) law_nonneg law_mass score_nonneg bound
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    load exp_bound
  refine ⟨y, fun he ↦ ?_⟩
  have hc : Clique (compatible scope) univ := by simp [Clique, compatible, scope]
  have h := hy univ hc
  norm_num [Fintype.univ_bool, score, he] at h

-- A neighbor counted at both coordinates is only needed once in the result.
example {ι A : Type*} [Fintype ι] [DecidableEq A] {S : ι → Finset A}
    {w : ι → ℝ} {c : A → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i < 1)
    (hc : ∀ a, c a < 1) (hl : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (a b : A) (hab : a ≠ b) {t : Finset ι} (ht : ∀ j ∈ t, a ∈ S j ∨ b ∈ S j) :
    (1 - c a) * (1 - c b) ≤ ∏ j ∈ t, (1 - w j) := by
  have hh (j : ι) (hj : j ∈ t) : ¬ Disjoint ({a, b} : Finset A) (S j) := by
    rw [not_disjoint_iff]
    rcases ht j hj with ha | hb
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩
  simpa [hab] using budget_product hw hw' hc hl hh

end
