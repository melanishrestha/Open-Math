import Pressure
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset Erdos11.Ordered

-- The threshold itself is charged to the first score.
example : splitScore (1/8) (fun _ : Unit ↦ 1) (fun _ ↦ 1/8) none = 1 := by
  norm_num [splitScore]

-- Two old indicators can trigger overflow together even when each is light.
example :
    splitScore (3/4) (fun i : Bool ↦ if i then 1 else 0)
      (fun _ ↦ 1/2) none = 0 ∧
    ∑ p : Bool × Bool, splitScore (3/4) (fun i : Bool ↦ if i then 1 else 0)
      (fun _ ↦ 1/2) (some p) = 4/3 := by
  rw [splitScore_overflow]
  norm_num [splitScore, Fintype.univ_bool]

-- Biased coins. The first draw determines the conditional cost of a hit.
private def law (_ b : Bool) : ℝ := if b then 1/8 else 7/8
private def f (_ : Unit) (z : Bool → Bool) : ℝ :=
  if z true then (if z false then 1 else 1/4) else 0
private def h (_ : Unit) (z : Bool → Bool) : ℝ :=
  if z false then 1/8 else 1/32
private def cost (v : Option (Unit × Unit)) (z : Bool → Bool) : ℝ :=
  splitScore (1/16) (fun i ↦ f i z) (fun i ↦ h i z) v
private def bound : Option (Unit × Unit) → ℝ
  | none => 1/16
  | some _ => 23/512
private def support : Option (Unit × Unit) → Finset Bool
  | none => {true}
  | some _ => univ

private theorem h_nonneg (i : Unit) (z : Bool → Bool) : 0 ≤ h i z := by
  unfold h
  split <;> norm_num

private theorem law_nonneg (a b : Bool) : 0 ≤ law a b := by
  cases b <;> norm_num [law]

private theorem stable (i : Unit) (k : Bool) (hk : k ∈ [true]) (z : Bool → Bool) (b : Bool) :
    h i (Function.update z k b) = h i z := by
  simp at hk
  simp [h, hk]

private theorem first (i : Unit) (z : Bool → Bool) :
    mean (B := fun _ ↦ Bool) law (f i) [true] z ≤ h i z := by
  cases hz : z false <;> norm_num [mean, law, h, f, hz, Fintype.univ_bool]

private theorem ordered (v : Option (Unit × Unit)) :
    OrderedScore (B := fun _ ↦ Bool) law [false,true] (support v) (cost v) (bound v) := by
  rcases v with _ | ⟨i,j⟩
  · exact ordered_light (u := [false]) (t := []) (a := true) rfl
      (by simp [support]) (by simp [support]) (by norm_num [bound])
      (fun i ↦ by simp [Stable]) stable first
  · refine ordered_pair (u := []) (t := [true]) (a := false) (v := [false]) (r := [true])
      rfl (by simp [support]) (by simp) rfl law_nonneg (by norm_num) stable h_nonneg
      first i j (by simp [support, Stable]) (by simp [support, Stable]) ?_
    intro z
    norm_num [mean, Fintype.univ_bool, h, law, bound]

private theorem hit_nonneg (i : Unit) (z : Bool → Bool) : 0 ≤ f i z := by
  unfold f
  split_ifs <;> norm_num

private theorem both (v : Option (Unit × Unit)) : true ∈ support v := by
  cases v <;> simp [support]

private theorem neighbor (i : Option (Unit × Unit)) :
    bound i ≤ 1/4 * ∏ _j ∈ univ.erase i \ compatible support i, (1 - (1 : ℝ)/4) := by
  have he : compatible support i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact disjoint_left.mp (mem_filter.mp hj).2 (both i) (both j)
  rw [he, sdiff_empty, prod_const, card_erase_of_mem (mem_univ _), card_univ]
  cases i <;> norm_num [bound, Fintype.card_option, Fintype.card_prod]

-- Same second draw, distinct first draws, different light scores.
example : cost none (fun b ↦ b) = 1/4 ∧ cost none (fun _ ↦ true) = 0 := by
  norm_num [cost, splitScore, f, h]

example (y : Bool → Bool) :
    mean (B := fun _ ↦ Bool) law (cost (some ((),()))) [false,true] y = 23/512 := by
  norm_num [mean, Fintype.univ_bool, cost, splitScore, f, h, law]

-- The two scores refer to a single trial. One depends on a coordinate
-- outside its scope. The pair contribution has expectation exactly 23/512.
example : ∃ y : Bool → Bool, ¬(y false = true ∧ y true = true) := by
  obtain ⟨y, _, hy⟩ := exists_split_avoidance (B := fun _ ↦ Bool) (I := Unit)
    (K := Unit) (μ := law) (l := [false,true]) (U := support) (F := cost)
    (p := bound) (x := fun _ ↦ 1/4) (v := fun _ ↦ id) (a := fun _ ↦ true)
    (d := fun _ ↦ 1/16) (f := fun _ ↦ f) (h := fun _ ↦ h)
    law_nonneg (by intro a; norm_num [Fintype.univ_bool, law])
    (fun j z ↦ splitScore_nonneg (by norm_num) (fun i ↦ hit_nonneg i z) (fun i ↦ h_nonneg i z) j)
    ordered (by intro i; cases i <;> norm_num [bound]) (by intros; norm_num)
    (by intros; norm_num) neighbor (fun _ ↦ Function.injective_id) (fun _ ↦ both)
    (by intros; norm_num) (fun _ ↦ hit_nonneg) (fun _ ↦ h_nonneg) (fun _ _ _ ↦ rfl)
  refine ⟨y, fun bad ↦ ?_⟩
  simpa [f, bad.1, bad.2] using hy () ()

end
