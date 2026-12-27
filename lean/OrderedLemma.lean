module
public import Deletion
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic

/-!
# An ordered local lemma for nonnegative scores

The finite graph is specified by the compatible vertices K i, i.e. the
non-neighbours of i. A step can change every weight in one clique. Comparing
deletion ratios before the step controls all induced polynomials afterwards.
-/

@[expose] public section
noncomputable section
namespace Erdos11.Ordered

open Finset

variable {ι : Type*}

def independent (K : ι → Finset ι) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∈ K i

/-- Distinct vertices of a clique are incompatible. -/
def Clique (K : ι → Finset ι) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∉ K i

open scoped Classical in
/-- The independent-set polynomial evaluated at the negatives of the weights. -/
def Z (K : ι → Finset ι) (w : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ t ∈ s.powerset, if independent K t then ∏ i ∈ t, -w i else 0

private theorem Z_empty (K : ι → Finset ι) (w : ι → ℝ) : Z K w ∅ = 1 := by
  simp [Z, independent]

private theorem Z_congr {K : ι → Finset ι} {v w : ι → ℝ} {s : Finset ι}
    (he : ∀ i ∈ s, v i = w i) : Z K v s = Z K w s := by
  unfold Z
  refine sum_congr rfl fun t ht ↦ ?_
  rw [prod_congr (s₂ := t) rfl (fun i hi ↦ congrArg Neg.neg (he i (mem_powerset.mp ht hi)))]

variable [DecidableEq ι] {K : ι → Finset ι}

private theorem independent_insert (hk : ∀ i j, j ∈ K i ↔ i ∈ K j)
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    independent K (insert i s) ↔ independent K s ∧ s ⊆ K i := by
  constructor
  · intro h
    exact ⟨fun j hj k hl ↦ h j (mem_insert_of_mem hj) k (mem_insert_of_mem hl),
      fun j hj ↦ h i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun e ↦ hi (e.symm ▸ hj))⟩
  · rintro ⟨hs, h⟩ j hj k hl hne
    rcases mem_insert.mp hj with rfl | hj₁ <;> rcases mem_insert.mp hl with rfl | hl₁
    · exact (hne rfl).elim
    · exact h hl₁
    · exact (hk _ _).mpr (h hj₁)
    · exact hs j hj₁ k hl₁ hne

private theorem Z_insert (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) (w : ι → ℝ)
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    Z K w (insert i s) = Z K w s - w i * Z K w (s ∩ K i) := by
  classical
  unfold Z
  rw [sum_powerset_insert hi, sub_eq_add_neg, ← neg_mul, mul_sum]
  congr 1
  have he : (s ∩ K i).powerset = s.powerset.filter (· ⊆ K i) := by
    ext t
    simp [subset_inter_iff]
  rw [he, sum_filter]
  refine sum_congr rfl fun t ht ↦ ?_
  have hit := notMem_of_mem_powerset_of_notMem ht hi
  rw [independent_insert hk hit, prod_insert hit]
  by_cases h : t ⊆ K i <;> simp [h, mul_ite]

/-- Delete a vertex, splitting the sum according to whether the vertex occurs. -/
theorem Z_delete (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) (w : ι → ℝ)
    (i : ι) (s : Finset ι) (hi : i ∈ s) :
    Z K w s = Z K w (s.erase i) - w i * Z K w (s.erase i ∩ K i) := by
  simpa only [insert_erase hi] using Z_insert hk w (notMem_erase i s)

/-- Simultaneous affine expansion. Every coefficient uses only unchanged weights. -/
theorem Z_clique_update (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) {J : Finset ι}
    (hc : Clique K J) {w v : ι → ℝ} (he : ∀ i ∉ J, v i = w i) (s : Finset ι) :
    Z K v s = Z K w (s \ J) - ∑ i ∈ s ∩ J, v i * Z K w ((s \ J) ∩ K i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : (s ∩ J).Nonempty
    · obtain ⟨i, hi⟩ := h
      obtain ⟨hs, hj⟩ := mem_inter.mp hi
      have her : s.erase i \ J = s \ J := by
        ext k
        simp only [mem_sdiff, mem_erase]
        exact ⟨fun a ↦ ⟨a.1.2, a.2⟩, fun a ↦ ⟨⟨fun e ↦ a.2 (e.symm ▸ hj), a.1⟩, a.2⟩⟩
      have hcomp : s.erase i ∩ K i = (s \ J) ∩ K i := by
        ext k
        simp only [mem_inter, mem_erase, mem_sdiff]
        exact ⟨fun a ↦ ⟨⟨a.1.2, fun b ↦ hc i hj k b (Ne.symm a.1.1) a.2⟩, a.2⟩,
          fun a ↦ ⟨⟨fun e ↦ a.1.2 (e.symm ▸ hj), a.1.1⟩, a.2⟩⟩
      have hw : Z K v ((s \ J) ∩ K i) = Z K w ((s \ J) ∩ K i) :=
        Z_congr fun k hk' ↦ he k (mem_sdiff.mp (mem_inter.mp hk').1).2
      rw [Z_delete hk v i s hs, ih _ (erase_ssubset hs), her, hcomp, hw, erase_inter,
        ← add_sum_erase (s ∩ J) _ hi]
      ring
    · have heq : s \ J = s := by
        exact Subset.antisymm sdiff_subset fun i hi ↦
          mem_sdiff.mpr ⟨hi, fun hj ↦ h ⟨i, mem_inter.mpr ⟨hi, hj⟩⟩⟩
      rw [heq, not_nonempty_iff_eq_empty.mp h, sum_empty, sub_zero]
      exact Z_congr fun i hi ↦ he i (fun hj ↦ h ⟨i, mem_inter.mpr ⟨hi, hj⟩⟩)

/-- Positivity of the new full polynomial suffices. The ratio comparison
is applied exclusively to the old polynomials, all of which are positive. -/
theorem Z_clique_positive (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) {J : Finset ι}
    (hc : Clique K J) {w v : ι → ℝ} (he : ∀ i ∉ J, v i = w i)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hz : ∀ s, 0 < Z K w s)
    {t : Finset ι} (ht : 0 < Z K v t) (s : Finset ι) (hs : s ⊆ t) :
    0 < Z K v s := by
  have hr : Z K v t * Z K w (s \ J) ≤ Z K v s * Z K w (t \ J) := by
    rw [Z_clique_update hk hc he t, Z_clique_update hk hc he s,
      sub_mul, sub_mul, mul_comm (Z K w (t \ J)), sub_le_sub_iff_left, sum_mul, sum_mul]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (show s ∩ J ⊆ t ∩ J from inter_subset_inter hs (Subset.refl _)) ?_)
    · intro i _
      have h := deletion_comparison (Z K w) w K hz hw (Z_delete hk w)
        _ _ (K i) (sdiff_subset_sdiff_left J hs)
      rw [mul_assoc, mul_assoc, mul_comm (Z K w ((t \ J) ∩ K i))]
      exact mul_le_mul_of_nonneg_left h (hv i)
    · exact fun i _ _ ↦ mul_nonneg (mul_nonneg (hv i) (hz _).le) (hz _).le
  exact pos_of_mul_pos_left ((mul_pos ht (hz _)).trans_le hr) (hz _).le

/-- One finite draw can update a whole clique with dependent weights.
Only the separate mean bounds are needed. -/
theorem Z_clique_mean (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) {J : Finset ι}
    (hc : Clique K J) {w : ι → ℝ} (hz : ∀ s, 0 < Z K w s)
    {α : Type*} [Fintype α] (μ : α → ℝ) (hμ : ∑ a, μ a = 1)
    (v : α → ι → ℝ) (he : ∀ a, ∀ i ∉ J, v a i = w i)
    (hm : ∀ i ∈ J, ∑ a, μ a * v a i ≤ w i) (s : Finset ι) :
    Z K w s ≤ ∑ a, μ a * Z K (v a) s := by
  rw [Z_clique_update hk hc (w := w) (v := w) (fun _ _ ↦ rfl) s]
  simp_rw [fun a ↦ Z_clique_update hk hc (he a) s, mul_sub, mul_sum]
  rw [sum_sub_distrib, ← sum_mul, hμ, one_mul, sub_le_sub_iff_left, sum_comm]
  refine sum_le_sum fun i hi ↦ ?_
  simp_rw [← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm i (mem_inter.mp hi).2) (hz _).le

private theorem Z_le_one (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ s, 0 < Z K w s) (s : Finset ι) : Z K w s ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact (Z_empty K w).le
  | @insert i s hi ih =>
    rw [Z_insert hk w hi]
    exact (sub_le_self _ (mul_nonneg (hw i) (hz _).le)).trans ih

theorem Z_clique (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) {s : Finset ι}
    (hc : Clique K s) (w : ι → ℝ) : Z K w s = 1 - ∑ i ∈ s, w i := by
  rw [Z_clique_update hk hc (w := w) (v := w) (fun _ _ ↦ rfl) s]
  simp [Z_empty]

variable [Fintype ι]

/-- The product criterion gives lower bounds on every nested deletion ratio. -/
theorem Z_initial (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) {p x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hp : ∀ i, p i ≤ x i * ∏ j ∈ univ.erase i \ K i, (1 - x j))
    (t s : Finset ι) (hs : s ⊆ t) :
    (∏ j ∈ t \ s, (1 - x j)) * Z K p s ≤ Z K p t := by
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    by_cases he : t ⊆ s
    · rw [Subset.antisymm hs he]
      simp
    obtain ⟨i, hi, his⟩ := exists_of_ssubset (show s ⊂ t from ⟨hs, he⟩)
    let r := t.erase i
    have hr : r ⊂ t := erase_ssubset hi
    have hsr : s ⊆ r := fun j hj ↦ mem_erase.mpr ⟨fun e ↦ his (e ▸ hj), hs hj⟩
    have hq : r ∩ K i ⊂ t := Finset.ssubset_of_subset_of_ssubset inter_subset_left hr
    have hpos := ih _ hq ∅ (empty_subset _)
    rw [sdiff_empty, Z_empty, mul_one] at hpos
    have h0 : 0 ≤ Z K p (r ∩ K i) :=
      (prod_nonneg (fun j _ ↦ (sub_pos.mpr (hx' j)).le)).trans hpos
    have hsub : r \ (r ∩ K i) ⊆ univ.erase i \ K i := by
      intro j hj
      obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩,
        fun h ↦ hn (mem_inter.mpr ⟨hj, h⟩)⟩
    have hprod := prod_le_prod_of_subset_of_le_one₀ hsub
      (fun j _ ↦ (sub_pos.mpr (hx' j)).le) (fun j _ _ ↦ sub_le_self _ (hx j))
    have hd : p i * Z K p (r ∩ K i) ≤ x i * Z K p r := by
      refine (mul_le_mul_of_nonneg_right ((hp i).trans
        (mul_le_mul_of_nonneg_left hprod (hx i))) h0).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih r hr _ inter_subset_left) (hx i)
    have ht : t \ s = insert i (r \ s) := by
      ext j
      simp only [r, mem_sdiff, mem_insert, mem_erase]
      by_cases h : j = i <;> simp [h, hi, his]
    have hn : i ∉ r \ s := fun h ↦ notMem_erase i t (mem_sdiff.mp h).1
    rw [ht, prod_insert hn, mul_assoc, Z_delete hk p i t hi]
    refine (mul_le_mul_of_nonneg_left (ih r hr s hsr) (sub_pos.mpr (hx' i)).le).trans ?_
    rw [sub_mul, one_mul]
    exact sub_le_sub_left hd _

variable {A : Type*} [DecidableEq A] {B : A → Type*} [∀ a, Fintype (B a)]

/-- Starting with assignment y, redraw the coordinates in the given order.
Each draw uses the fixed law μ a, independently of the earlier values. -/
def mean (μ : ∀ a, B a → ℝ) (f : (∀ a, B a) → ℝ) :
    List A → (∀ a, B a) → ℝ
  | [], y => f y
  | a :: l, y => ∑ b, μ a b * mean μ f l (Function.update y a b)

/-- Later coordinates outside S cannot affect the score. -/
def Stable (S : Finset A) (f : (∀ a, B a) → ℝ) (l : List A) : Prop :=
  ∀ a ∈ l, a ∉ S → ∀ y b, f (Function.update y a b) = f y

/-- Cut the order at the first coordinate in S. For every earlier history,
the mean over that coordinate and the remaining ones is bounded by p. -/
def OrderedScore (μ : ∀ a, B a → ℝ) (l : List A) (S : Finset A)
    (f : (∀ a, B a) → ℝ) (p : ℝ) : Prop :=
  ∃ u a t, l = u ++ a :: t ∧ a ∈ S ∧ (∀ k ∈ u, k ∉ S) ∧
    Stable S f t ∧ ∀ y, mean μ f (a :: t) y ≤ p

private theorem mean_nonneg {μ : ∀ a, B a → ℝ} (hμ : ∀ a b, 0 ≤ μ a b)
    {f : (∀ a, B a) → ℝ} (hf : ∀ y, 0 ≤ f y) (l : List A) (y : ∀ a, B a) :
    0 ≤ mean μ f l y := by
  induction l generalizing y with
  | nil => exact hf y
  | cons a l ih =>
    rw [mean]
    exact sum_nonneg fun b _ ↦ mul_nonneg (hμ a b) (ih _)

private theorem mean_update (μ : ∀ a, B a → ℝ) {f : (∀ a, B a) → ℝ} {a : A}
    (hf : ∀ y b, f (Function.update y a b) = f y)
    (l : List A) (y : ∀ a, B a) (b : B a) :
    mean μ f l (Function.update y a b) = mean μ f l y := by
  induction l generalizing y with
  | nil => exact hf y b
  | cons k l ih =>
    rw [mean, mean]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases h : a = k
    · subst k
      rw [Function.update_idem]
    · rw [Function.update_comm h, ih]

private def Bound (μ : ∀ a, B a → ℝ) (l : List A) (y : ∀ a, B a)
    (S : Finset A) (f : (∀ a, B a) → ℝ) (w : ℝ) : Prop :=
  OrderedScore μ l S f w ∨ Stable S f l ∧ mean μ f l y ≤ w

private theorem hit {μ : ∀ a, B a → ℝ} {l : List A} {y : ∀ a, B a}
    {S : Finset A} {f : (∀ a, B a) → ℝ} {w : ℝ} {a : A}
    (h : Bound μ (a :: l) y S f w) (ha : a ∈ S) :
    Stable S f l ∧ mean μ f (a :: l) y ≤ w := by
  rcases h with ⟨u, k, t, he, _, hu, ht, hm⟩ | ⟨ht, hm⟩
  · cases u with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact ⟨ht, hm _⟩
    | cons j u =>
      obtain ⟨rfl, _⟩ := List.cons.inj he
      exact (hu _ List.mem_cons_self ha).elim
  · exact ⟨fun i hi ↦ ht i (List.mem_cons_of_mem _ hi), hm⟩

private theorem miss {μ : ∀ a, B a → ℝ} (hμ : ∀ a, ∑ b, μ a b = 1)
    {l : List A} {y : ∀ a, B a} {S : Finset A} {f : (∀ a, B a) → ℝ}
    {w : ℝ} {a : A} (h : Bound μ (a :: l) y S f w) (ha : a ∉ S) (b : B a) :
    Bound μ l (Function.update y a b) S f w := by
  rcases h with ⟨u, k, t, he, hk, hu, ht, hm⟩ | ⟨ht, hm⟩
  · cases u with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj he
      exact (ha hk).elim
    | cons j u =>
      exact .inl ⟨u, k, t, (List.cons.inj he).2, hk,
        fun i hi ↦ hu i (List.mem_cons_of_mem _ hi), ht, hm⟩
  · refine .inr ⟨fun i hi ↦ ht i (List.mem_cons_of_mem _ hi), ?_⟩
    have he := mean_update μ (ht a List.mem_cons_self ha) l y
    rw [mean] at hm
    simp_rw [he] at hm
    rw [← sum_mul, hμ, one_mul] at hm
    rwa [he]

/-- All clique sums are strictly below one at the given assignment. -/
def Good (K : ι → Finset ι) (F : ι → (∀ a, B a) → ℝ) (y : ∀ a, B a) : Prop :=
  ∀ s, Clique K s → ∑ i ∈ s, F i y < 1

open scoped Classical in
/-- Probability that every clique is good after the indicated draws. -/
def success (K : ι → Finset ι) (μ : ∀ a, B a → ℝ)
    (F : ι → (∀ a, B a) → ℝ) (l : List A) (y : ∀ a, B a) : ℝ :=
  mean μ (fun z ↦ if Good K F z then 1 else 0) l y

private theorem probability_aux (hk : ∀ i j, j ∈ K i ↔ i ∈ K j)
    {μ : ∀ a, B a → ℝ} (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    {S : ι → Finset A} (hc : ∀ a, Clique K {i | a ∈ S i})
    {F : ι → (∀ a, B a) → ℝ} (hf : ∀ i y, 0 ≤ F i y)
    (l : List A) (y : ∀ a, B a) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ s, 0 < Z K w s)
    (hb : ∀ i, Bound μ l y (S i) (F i) (w i)) :
    Z K w univ ≤ success K μ F l y := by
  classical
  induction l generalizing y w with
  | nil =>
    have hg : Good K F y := by
      intro s hs
      have h := hz s
      rw [Z_clique hk hs] at h
      refine lt_of_le_of_lt (sum_le_sum ?_) (sub_pos.mp h)
      intro i _
      rcases hb i with ⟨u, k, t, he, _⟩ | ⟨_, hm⟩
      · simp at he
      · exact hm
    rw [success, mean, ite_eq_left hg]
    exact Z_le_one hk hw hz _
  | cons a l ih =>
    let J : Finset ι := {i | a ∈ S i}
    let v (b : B a) (i : ι) :=
      if i ∈ J then mean μ (F i) l (Function.update y a b) else w i
    have hv : ∀ b i, 0 ≤ v b i := by
      intro b i
      unfold v
      split
      · exact mean_nonneg hμ (hf i) _ _
      · exact hw i
    have he : ∀ b, ∀ i ∉ J, v b i = w i := fun _ _ hi ↦ ite_eq_right hi
    have hm : ∀ i ∈ J, ∑ b, μ a b * v b i ≤ w i := by
      intro i hi
      simp only [v, ite_eq_left hi]
      exact (hit (hb i) (mem_filter.mp hi).2).2
    refine (Z_clique_mean hk (hc a) hz (μ a) (h1 a) v he hm univ).trans ?_
    rw [success, mean]
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ a b)
    by_cases hp : 0 < Z K (v b) univ
    · have hp' := fun s ↦ Z_clique_positive hk (hc a) (he b) hw (hv b) hz hp s (subset_univ _)
      refine ih _ (v b) (hv b) hp' ?_
      intro i
      by_cases hi : i ∈ J
      · exact .inr ⟨(hit (hb i) (mem_filter.mp hi).2).1, (ite_eq_left hi).symm.le⟩
      · rw [he b i hi]
        exact miss h1 (hb i) (fun h ↦ hi (mem_filter.mpr ⟨mem_univ i, h⟩)) b
    · exact (not_lt.mp hp).trans (mean_nonneg hμ (fun _ ↦ by split <;> simp) _ _)

/-- The compatibility graph for designated supports. -/
def compatible (S : ι → Finset A) (i : ι) : Finset ι :=
  univ.filter fun j ↦ Disjoint (S i) (S j)

omit [DecidableEq ι] in
private theorem compatible_symm (S : ι → Finset A) (i j : ι) :
    j ∈ compatible S i ↔ i ∈ compatible S j := by
  simp only [compatible, mem_filter, mem_univ, true_and]
  exact disjoint_comm

omit [DecidableEq ι] in
private theorem compatible_clique (S : ι → Finset A) (a : A) :
    Clique (compatible S) {i | a ∈ S i} := by
  intro i hi j hj _ h
  exact disjoint_left.mp (mem_filter.mp h).2 (mem_filter.mp hi).2 (mem_filter.mp hj).2

/-- Ordered weighted local lemma. The product excludes the vertex itself
and runs over the other supports intersecting S i. -/
theorem ordered_local_lemma {μ : ∀ a, B a → ℝ}
    (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    {l : List A} {S : ι → Finset A} {F : ι → (∀ a, B a) → ℝ}
    {p x : ι → ℝ} (hf : ∀ i y, 0 ≤ F i y)
    (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, p i ≤ x i * ∏ j ∈ univ.erase i \ compatible S i, (1 - x j))
    (y : ∀ a, B a) : (∏ i, (1 - x i)) ≤ success (compatible S) μ F l y := by
  have hk := compatible_symm S
  have hinit (s : Finset ι) : (∏ i ∈ s, (1 - x i)) ≤ Z (compatible S) p s := by
    simpa only [sdiff_empty, Z_empty, mul_one] using Z_initial hk hx hx' hb s ∅ (empty_subset s)
  have hz := fun s ↦ lt_of_lt_of_le (prod_pos fun i _ ↦ sub_pos.mpr (hx' i)) (hinit s)
  exact (hinit univ).trans (probability_aux hk hμ h1 (compatible_clique S) hf l y p hp hz
    (fun i ↦ .inl (ho i)))

private theorem mean_zero (μ : ∀ a, B a → ℝ) (l : List A) (y : ∀ a, B a) :
    mean μ (fun _ ↦ 0) l y = 0 := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => simp [mean, ih]

/-- Existence follows even when no default assignment is given. -/
theorem exists_ordered_assignment {μ : ∀ a, B a → ℝ}
    (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    {l : List A} {S : ι → Finset A} {F : ι → (∀ a, B a) → ℝ}
    {p x : ι → ℝ} (hf : ∀ i y, 0 ≤ F i y)
    (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, p i ≤ x i * ∏ j ∈ univ.erase i \ compatible S i, (1 - x j)) :
    ∃ y, Good (compatible S) F y := by
  classical
  have hne (a : A) : Nonempty (B a) := by
    by_contra h
    have h0 : ∑ b, μ a b = 0 := sum_eq_zero fun b _ ↦ (h ⟨b⟩).elim
    exact zero_ne_one (h0.symm.trans (h1 a))
  have hb' := ordered_local_lemma hμ h1 hf ho hp hx hx' hb (fun a ↦ Classical.choice (hne a))
  by_contra! h
  simp only [success, ite_eq_right (h _), mean_zero] at hb'
  exact (prod_pos fun i _ ↦ sub_pos.mpr (hx' i)).not_ge hb'

end Erdos11.Ordered
end

#print axioms Erdos11.Ordered.Z_delete
#print axioms Erdos11.Ordered.Z_clique_update
#print axioms Erdos11.Ordered.Z_clique_positive
#print axioms Erdos11.Ordered.Z_clique_mean
#print axioms Erdos11.Ordered.Z_clique
#print axioms Erdos11.Ordered.Z_initial
#print axioms Erdos11.Ordered.ordered_local_lemma
#print axioms Erdos11.Ordered.exists_ordered_assignment
