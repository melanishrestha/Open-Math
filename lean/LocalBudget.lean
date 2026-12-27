module
public import OrderedLemma
public import Mathlib.Analysis.Complex.Exponential

/-!
# Coordinate budgets for the ordered local lemma

A coordinate pays for every score whose designated support contains it.
Products over coordinates may charge the same score several times, which
only decreases the product. No finiteness assumption on the coordinate
type is needed.
-/

@[expose] public section
noncomputable section
namespace Erdos11.Ordered

open Finset

variable {ι A : Type*} {w : ι → ℝ} {c : A → ℝ}

private theorem union_bound_product (hw : ∀ j, 0 ≤ w j) (hw' : ∀ j, w j < 1)
    (t : Finset ι) : 1 - ∑ j ∈ t, w j ≤ ∏ j ∈ t, (1 - w j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [sum_insert hj, prod_insert hj]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hw' j).le))
    linarith [mul_nonneg (hw j) (sum_nonneg (s := t) (fun k _ ↦ hw k))]

variable [Fintype ι] [DecidableEq A] {S : ι → Finset A}

/-- The product over a support is at most the product over any family of
scores meeting it. We can omit neighbors, including the score itself. -/
theorem budget_product (hw : ∀ j, 0 ≤ w j) (hw' : ∀ j, w j < 1)
    (hc : ∀ a, c a < 1) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    {s : Finset A} {t : Finset ι} (ht : ∀ j ∈ t, ¬ Disjoint s (S j)) :
    (∏ a ∈ s, (1 - c a)) ≤ ∏ j ∈ t, (1 - w j) := by
  calc
    _ ≤ ∏ a ∈ s, ∏ j ∈ t with a ∈ S j, (1 - w j) := by
      refine prod_le_prod₀ (fun a _ ↦ sub_nonneg.mpr (hc a).le) fun a _ ↦ ?_
      refine le_trans (sub_le_sub_left (le_trans ?_ (hload a)) 1) (union_bound_product hw hw' _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ t))
        (fun j _ _ ↦ hw j)
    _ = ∏ j ∈ t, ∏ a ∈ s with a ∈ S j, (1 - w j) := by
      simp_rw [prod_filter]
      exact prod_comm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun j _ ↦ prod_nonneg (fun _ _ ↦ sub_nonneg.mpr (hw' j).le))
        fun j hj ↦ ?_
      obtain ⟨a, ha, ha'⟩ := not_disjoint_iff.mp (ht j hj)
      have hs : {a} ⊆ s.filter (· ∈ S j) := singleton_subset_iff.mpr (mem_filter.mpr ⟨ha, ha'⟩)
      simpa only [prod_singleton] using prod_le_prod_of_subset_of_le_one₀ hs
        (fun _ _ ↦ sub_nonneg.mpr (hw' j).le) (fun _ _ _ ↦ sub_le_self 1 (hw j))

variable [DecidableEq ι] {p : ι → ℝ}

/-- Conversion from coordinate budgets to both numerical hypotheses of
the ordered local lemma. A single coordinate of each support bounds its weight. -/
theorem budget_criterion (hs : ∀ i, (S i).Nonempty) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a < 1) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * ∏ a ∈ S i, (1 - c a)) :
    (∀ i, w i < 1) ∧
    ∀ i, p i ≤ w i * ∏ j ∈ univ.erase i \ compatible S i, (1 - w j) := by
  have hw' (i : ι) : w i < 1 := by
    obtain ⟨a, ha⟩ := hs i
    exact lt_of_le_of_lt ((single_le_sum (fun j _ ↦ hw j)
      (mem_filter.mpr ⟨mem_univ i, ha⟩)).trans (hload a)) (hc a)
  refine ⟨hw', fun i ↦ (hb i).trans (mul_le_mul_of_nonneg_left
    (budget_product hw hw' hc hload ?_) (hw i))⟩
  exact fun j hj hd ↦ (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j, hd⟩)

variable {B : A → Type*} [∀ a, Fintype (B a)] {μ : ∀ a, B a → ℝ}
    {l : List A} {F : ι → (∀ a, B a) → ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem ordered_nonempty (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (i : ι) : (S i).Nonempty := by
  obtain ⟨_, a, _, _, ha, _⟩ := ho i
  exact ⟨a, ha⟩

/-- Probability of simultaneous success under separate coordinate budgets. -/
theorem ordered_local_lemma_of_budget (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a < 1) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * ∏ a ∈ S i, (1 - c a)) (y : ∀ a, B a) :
    (∏ i, (1 - w i)) ≤ success (compatible S) μ F l y := by
  obtain ⟨hw', hb'⟩ := budget_criterion (ordered_nonempty ho) hw hc hload hb
  exact ordered_local_lemma hμ h1 hf ho hp hw hw' hb' y

/-- Coordinate budgets guarantee an assignment with all clique sums below one. -/
theorem exists_ordered_assignment_of_budget (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a < 1) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * ∏ a ∈ S i, (1 - c a)) :
    ∃ y, Good (compatible S) F y := by
  obtain ⟨hw', hb'⟩ := budget_criterion (ordered_nonempty ho) hw hc hload hb
  exact exists_ordered_assignment hμ h1 hf ho hp hw hw' hb'

omit [DecidableEq A] in
/-- The exponential lower bound for the product holds up to and including half. -/
theorem exp_neg_sum_le_budget (hc₀ : ∀ a, 0 ≤ c a) (hc : ∀ a, c a ≤ 1 / 2)
    (s : Finset A) : Real.exp (-(∑ a ∈ s, 2 * c a)) ≤ ∏ a ∈ s, (1 - c a) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun a _ ↦ ?_
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (show 0 ≤ 1 - c a by linarith [hc a]))
  linarith [mul_nonneg (hc₀ a) (sub_nonneg.mpr (hc a))]

omit [DecidableEq ι] in
private theorem budget_of_exp (hw : ∀ i, 0 ≤ w i) (hc : ∀ a, c a ≤ 1 / 2)
    (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * Real.exp (-(∑ a ∈ S i, 2 * c a))) (i : ι) :
    p i ≤ w i * ∏ a ∈ S i, (1 - c a) := by
  have hc₀ (a : A) := (sum_nonneg (fun j _ ↦ hw j)).trans (hload a)
  exact (hb i).trans (mul_le_mul_of_nonneg_left (exp_neg_sum_le_budget hc₀ hc _) (hw i))

/-- The exponential form of the coordinate budget probability bound. -/
theorem ordered_local_lemma_of_exp_budget (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a ≤ 1 / 2) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * Real.exp (-(∑ a ∈ S i, 2 * c a))) (y : ∀ a, B a) :
    (∏ i, (1 - w i)) ≤ success (compatible S) μ F l y :=
  ordered_local_lemma_of_budget hμ h1 hf ho hp hw (fun a ↦ by linarith [hc a])
    hload (budget_of_exp hw hc hload hb) y

/-- The exponential form of the coordinate budget existence theorem. -/
theorem exists_ordered_assignment_of_exp_budget
    (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a ≤ 1 / 2) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * Real.exp (-(∑ a ∈ S i, 2 * c a))) :
    ∃ y, Good (compatible S) F y :=
  exists_ordered_assignment_of_budget hμ h1 hf ho hp hw (fun a ↦ by linarith [hc a])
    hload (budget_of_exp hw hc hload hb)

end Erdos11.Ordered
end

#print axioms Erdos11.Ordered.budget_product
#print axioms Erdos11.Ordered.budget_criterion
#print axioms Erdos11.Ordered.ordered_local_lemma_of_budget
#print axioms Erdos11.Ordered.exists_ordered_assignment_of_budget
#print axioms Erdos11.Ordered.exp_neg_sum_le_budget
#print axioms Erdos11.Ordered.ordered_local_lemma_of_exp_budget
#print axioms Erdos11.Ordered.exists_ordered_assignment_of_exp_budget
