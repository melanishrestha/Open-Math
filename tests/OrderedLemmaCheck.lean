import OrderedLemma

open Erdos11.Ordered Finset

-- The failed branch of a simultaneous update really has nonpositive full value.
example {ι : Type*} [DecidableEq ι] [Fintype ι]
    {K : ι → Finset ι} (hk : ∀ i j, j ∈ K i ↔ i ∈ K j)
    {J T : Finset ι} (hc : Clique K J) (ht : Clique K T)
    {w v : ι → ℝ} (he : ∀ i ∉ J, v i = w i)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hz : ∀ s, 0 < Z K w s)
    (hbad : 1 ≤ ∑ i ∈ T, v i) : Z K v univ ≤ 0 := by
  by_contra! h
  have hp := Z_clique_positive hk hc he hw hv hz h T (subset_univ _)
  rw [Z_clique hk ht] at hp
  exact (sub_pos.mp hp).not_ge hbad

noncomputable section

-- Two fair draws. Both scores are activated by the second coordinate.
-- They coincide and depend on the earlier draw, outside their support.
private def coin (_ _ : Bool) : ℝ := 1 / 2

private def support (_ : Bool) : Finset Bool := {true}

private def score (_ : Bool) (y : Bool → Bool) : ℝ :=
  if y true = y false then 1 / 2 else 0

private theorem coin_mass (a : Bool) : ∑ b, coin a b = 1 := by
  simp [Fintype.univ_bool, coin]

private theorem score_bound (i : Bool) :
    OrderedScore (B := fun _ ↦ Bool) coin [false, true] (support i) (score i) (1 / 4) := by
  refine ⟨[false], true, [], rfl, by simp [support], by simp [support], by simp [Stable], ?_⟩
  intro y
  cases h : y false <;> norm_num [mean, Fintype.univ_bool, score, coin, h]

private theorem product_bound (i : Bool) :
    (1 : ℝ) / 4 ≤ 1 / 2 * ∏ _j ∈ univ.erase i \ compatible support i, (1 - (1 : ℝ) / 2) := by
  have h : compatible support i = ∅ := by
    ext j
    simp [compatible, support]
  cases i <;> norm_num [h, Fintype.univ_bool]

example (y : Bool → Bool) :
    1 / 4 ≤ success (B := fun _ ↦ Bool) (compatible support) coin score [false, true] y := by
  have h := ordered_local_lemma (B := fun _ ↦ Bool) (x := fun _ ↦ 1 / 2)
    (p := fun _ ↦ 1 / 4) (S := support) (F := score)
    (by intros; norm_num [coin]) coin_mass (by intros; unfold score; split <;> norm_num)
    score_bound (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    product_bound y
  norm_num [Fintype.univ_bool] at h
  exact h

example : ∃ y : Bool → Bool, y true ≠ y false := by
  obtain ⟨y, hy⟩ := exists_ordered_assignment (B := fun _ ↦ Bool) (x := fun _ ↦ 1 / 2)
    (p := fun _ ↦ 1 / 4) (S := support) (F := score)
    (by intros; norm_num [coin]) coin_mass (by intros; unfold score; split <;> norm_num)
    score_bound (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    product_bound
  refine ⟨y, fun he ↦ ?_⟩
  have hc : Clique (compatible support) univ := by
    simp [Clique, compatible, support]
  have h := hy univ hc
  norm_num [Fintype.univ_bool, score, he] at h

end
