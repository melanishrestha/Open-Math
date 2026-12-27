module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos11

noncomputable def bitEntropy (d : ℝ) : ℝ :=
  (-d * Real.log d - (1 - d) * Real.log (1 - d)) / Real.log 2

private theorem log_of_count {a b r s : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hc : 2 ^ ((a+b)*r) * a^(a*s) * b^(b*s) < (a+b)^((a+b)*s)) :
    (r:ℝ) / s < bitEntropy (a / ((a:ℝ) + b)) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hq : 0 < (b:ℝ) := by exact_mod_cast hb
  have ht : 0 < (s:ℝ) := by exact_mod_cast hs
  have hh : (2:ℝ) ^ ((a+b)*r) * (a:ℝ)^(a*s) * (b:ℝ)^(b*s) <
      ((a:ℝ)+b)^((a+b)*s) := by exact_mod_cast hc
  have h := Real.log_lt_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : 0 < (a:ℝ)+b := by positivity
  have he : 1 - a/((a:ℝ)+b) = b/((a:ℝ)+b) := by field_simp; ring
  unfold bitEntropy
  rw [he, Real.log_div hp.ne' hsum.ne', Real.log_div hq.ne' hsum.ne']
  field_simp
  linarith only [h]

theorem word_entropy_bounds :
    (1:ℝ)/2 < bitEntropy (11003/100000) ∧
    (24:ℝ)/55 < bitEntropy (9/100) ∧
    (3:ℝ)/8 < bitEntropy (3623/50000) ∧
    (2:ℝ)/9 < bitEntropy (3571/100000) := by
  have h₁ := log_of_count (a:=11003) (b:=88997) (s:=2) (r:=1)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₂ := log_of_count (a:=9) (b:=91) (s:=55) (r:=24)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₃ := log_of_count (a:=3623) (b:=46377) (s:=8) (r:=3)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₄ := log_of_count (a:=3571) (b:=96429) (s:=9) (r:=2)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂ h₃ h₄ ⊢
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem four_block_weight :
    (2/7:ℝ)*(11003/100000) + (31/81-2/7)*(9/100) + (5/11-31/81)*(3623/50000) +
      (1/2-5/11)*(3571/100000) < 47/1000 := by norm_num

#print axioms word_entropy_bounds
#print axioms four_block_weight

theorem sphere_entropy_bounds :
    (2:ℝ)/5 < bitEntropy (2/25) ∧
    (79:ℝ)/200 < bitEntropy (39/500) ∧
    (9:ℝ)/20 < bitEntropy (941/10000) ∧
    (1:ℝ)/3 < bitEntropy (123/2000) := by
  have h₁ := log_of_count (a:=2) (b:=23) (s:=5) (r:=2)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₂ := log_of_count (a:=39) (b:=461) (s:=200) (r:=79)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₃ := log_of_count (a:=941) (b:=9059) (s:=20) (r:=9)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₄ := log_of_count (a:=123) (b:=1877) (s:=3) (r:=1)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂ h₃ h₄ ⊢
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem sphere_weight :
    (10/21:ℝ)*(941/10000) + (1/2-10/21)*(123/2000) = 3887/84000 ∧
    (3887:ℝ)/84000 < 4628/100000 := by norm_num

theorem rounded_sphere_weight {M : ℝ} {l m w v : ℕ} (hle : l ≤ m)
    (hl : (l:ℝ) ≤ 10*M/21) (hm : (m:ℝ) ≤ M/2)
    (hw : (w:ℝ) ≤ (941/10000)*(l:ℝ))
    (hv : (v:ℝ) ≤ (123/2000)*((m-l:ℕ):ℝ)) :
    ((w+v:ℕ):ℝ) ≤ 3887/84000*M := by
  rw [Nat.cast_sub hle] at hv
  rw [Nat.cast_add]
  linarith only [hl, hm, hw, hv]

#print axioms sphere_entropy_bounds
#print axioms sphere_weight
#print axioms rounded_sphere_weight

end Erdos11
end

@[expose] public section
namespace Erdos11

open Finset

variable {ι : Type*} [DecidableEq ι]

theorem deletion_comparison
    (q : Finset ι → ℝ) (w : ι → ℝ) (K : ι → Finset ι)
    (hq : ∀ t, 0 < q t) (hw : ∀ i, 0 ≤ w i)
    (del : ∀ (i : ι) (t : Finset ι), i ∈ t →
      q t = q (t.erase i) - w i * q (t.erase i ∩ K i))
    (t s k : Finset ι) (hs : s ⊆ t) :
    q (s ∩ k) * q t ≤ q s * q (t ∩ k) := by
  induction t using Finset.strongInductionOn generalizing s k with
  | _ t ih =>
    by_cases he : t ⊆ s
    · rw [Subset.antisymm hs he, mul_comm]
    obtain ⟨i,hit,his⟩ := Finset.exists_of_ssubset (show s ⊂ t from ⟨hs,he⟩)
    let r := t.erase i
    have hr : r ⊂ t := erase_ssubset hit
    have hsr : s ⊆ r := by
      intro j hj
      exact mem_erase.mpr ⟨fun h ↦ his (h ▸ hj),hs hj⟩
    have h0 := ih r hr s k hsr
    have hstep : q t * q (r ∩ k) ≤ q r * q (t ∩ k) := by
      by_cases him : i ∈ k
      · have hd := del i (t ∩ k) (mem_inter.mpr ⟨hit,him⟩)
        have ht : (t ∩ k).erase i = r ∩ k := by
          ext j
          simp only [r,mem_erase,mem_inter,and_assoc]
        rw [ht] at hd
        have hc := ih r hr (r ∩ k) (K i) inter_subset_left
        rw [del i t hit, hd]
        change (q r - w i * q (r ∩ K i)) * q (r ∩ k) ≤ _
        linarith only [mul_le_mul_of_nonneg_left hc (hw i)]
      · have ht : t ∩ k = r ∩ k := by
          ext j
          simp only [r,mem_erase,mem_inter]
          exact ⟨fun h ↦ ⟨⟨fun e ↦ him (e ▸ h.2), h.1⟩,h.2⟩,
            fun h ↦ ⟨h.1.2,h.2⟩⟩
        rw [ht]
        apply mul_le_mul_of_nonneg_right _ (hq _).le
        exact (del i t hit).le.trans (sub_le_self _ (mul_nonneg (hw i) (hq _).le))
    apply le_of_mul_le_mul_right _ (hq r)
    calc
      q (s ∩ k) * q t * q r = (q (s ∩ k) * q r) * q t := by ring
      _ ≤ (q s * q (r ∩ k)) * q t := mul_le_mul_of_nonneg_right h0 (hq _).le
      _ = q s * (q t * q (r ∩ k)) := by ring
      _ ≤ q s * (q r * q (t ∩ k)) := mul_le_mul_of_nonneg_left hstep (hq _).le
      _ = q s * q (t ∩ k) * q r := by ring

theorem avoidance_ratio
    (a q : Finset ι → ℝ) (w : ι → ℝ) (K : ι → Finset ι)
    (hq : ∀ t, 0 < q t) (hw : ∀ i, 0 ≤ w i)
    (del : ∀ (i : ι) (t : Finset ι), i ∈ t →
      q t = q (t.erase i) - w i * q (t.erase i ∩ K i))
    (avoid : ∀ (i : ι) (t : Finset ι), i ∈ t →
      a (t.erase i) - w i * a (t.erase i ∩ K i) ≤ a t)
    (t s : Finset ι) (hs : s ⊆ t) :
    a s * q t ≤ a t * q s := by
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    by_cases he : t ⊆ s
    · rw [Subset.antisymm hs he]
    obtain ⟨i,hit,his⟩ := Finset.exists_of_ssubset (show s ⊂ t from ⟨hs,he⟩)
    let r := t.erase i
    have hr : r ⊂ t := erase_ssubset hit
    have hsr : s ⊆ r := by
      intro j hj
      exact mem_erase.mpr ⟨fun h ↦ his (h ▸ hj),hs hj⟩
    have h0 := ih r hr s hsr
    have heach : a r * q t ≤ a t * q r := by
      have h1 := ih r hr (r ∩ K i) inter_subset_left
      rw [del i t hit]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (avoid i t hit) (hq r).le)
      change a r * (q r - w i * q (r ∩ K i)) ≤ (a r - w i * a (r ∩ K i)) * q r
      linarith only [mul_le_mul_of_nonneg_left h1 (hw i)]
    apply le_of_mul_le_mul_right _ (hq r)
    calc
      a s * q t * q r = (a s * q r) * q t := by ring
      _ ≤ (a r * q s) * q t := mul_le_mul_of_nonneg_right h0 (hq t).le
      _ = (a r * q t) * q s := by ring
      _ ≤ (a t * q r) * q s := mul_le_mul_of_nonneg_right heach (hq s).le
      _ = a t * q s * q r := by ring

end Erdos11

#print axioms Erdos11.deletion_comparison
#print axioms Erdos11.avoidance_ratio
end

@[expose] public section
namespace Erdos11

open Finset
variable {ι L : Type*} [DecidableEq ι]

theorem low_union_bound
    (a q : Finset ι → ℝ) (w : ι → ℝ) (K : ι → Finset ι)
    (hq : ∀ t, 0 < q t) (hw : ∀ i, 0 ≤ w i)
    (del : ∀ (i : ι) (t : Finset ι), i ∈ t →
      q t = q (t.erase i) - w i * q (t.erase i ∩ K i))
    (avoid : ∀ (i : ι) (t : Finset ι), i ∈ t →
      a (t.erase i) - w i * a (t.erase i ∩ K i) ≤ a t)
    (base : q ∅ ≤ a ∅)
    (t : Finset ι) (s : Finset L) (v : L → ℝ) (A : L → Finset ι)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hA : ∀ i ∈ s, A i ⊆ t)
    (P : ℝ) (hp : 0 ≤ P) (h : a t - ∑ i ∈ s, v i * a (A i) ≤ P) :
    q t - ∑ i ∈ s, v i * q (A i) ≤ P := by
  have hr := avoidance_ratio a q w K hq hw del avoid t
  have hq0 : q t ≤ a t := by
    apply le_of_mul_le_mul_right _ (hq ∅)
    rw [mul_comm (q t)]
    exact (mul_le_mul_of_nonneg_right base (hq t).le).trans (hr ∅ (empty_subset t))
  apply le_of_mul_le_mul_right _ ((hq t).trans_le hq0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq0 hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (hq t).le)
  rw [sub_mul, sub_mul, mul_comm (q t) (a t), sum_mul, sum_mul]
  refine sub_le_sub_left (sum_le_sum ?_) _
  intro i hi
  rw [mul_assoc, mul_assoc, mul_comm (q (A i))]
  exact mul_le_mul_of_nonneg_left (hr _ (hA i hi)) (hv i hi)

end Erdos11

#print axioms Erdos11.low_union_bound
end

@[expose] public section
noncomputable section
namespace Erdos11

open Finset
variable {A B U V : Type*}

def crossBound (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (x : A → ℝ) (y : B → ℝ) : ℝ :=
  1 - ∑ i ∈ s, x i - ∑ j ∈ t, y j +
    ∑ i ∈ s, ∑ j ∈ t, x i * y j * k i j

private theorem cross_swap (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (x : A → ℝ) (y : B → ℝ) :
    crossBound s t k x y = crossBound t s (fun j i ↦ k i j) y x := by
  unfold crossBound
  rw [sum_comm (s := s) (t := t)]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

private theorem cross_line (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (x : A → ℝ) (y : B → ℝ) :
    crossBound s t k x y = 1 - ∑ j ∈ t, y j -
      ∑ i ∈ s, x i * (1 - ∑ j ∈ t, y j * k i j) := by
  simp only [crossBound, mul_sub, mul_one, mul_sum, sum_sub_distrib, mul_assoc]
  ring

private theorem cross_left (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ t, k i j ≤ 1)
    {x X : A → ℝ} (y : B → ℝ) (h : ∀ i ∈ s, x i ≤ X i)
    (hy : ∀ j ∈ t, 0 ≤ y j) (hY : ∑ j ∈ t, y j ≤ 1) :
    crossBound s t k X y ≤ crossBound s t k x y := by
  rw [cross_line, cross_line s t k x]
  apply sub_le_sub_left
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (h i hi) ?_
  apply sub_nonneg.mpr
  refine le_trans (sum_le_sum ?_) hY
  exact fun j hj ↦ mul_le_of_le_one_right (hy j hj) (hk i hi j hj)

private theorem cross_zero (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ t, k i j ≤ 1)
    (x : A → ℝ) (y : B → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ j ∈ t, 0 ≤ y j) (hX : ∑ i ∈ s, x i = 1) :
    crossBound s t k x y ≤ 0 := by
  rw [cross_swap, cross_line, hX, sub_self]
  apply sub_nonpos.mpr
  refine sum_nonneg fun j hj ↦ mul_nonneg (hy j hj) (sub_nonneg.mpr ?_)
  refine le_trans (sum_le_sum ?_) hX.le
  exact fun i hi ↦ mul_le_of_le_one_right (hx i hi) (hk i hi j hj)

private theorem cross_mean (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (u : Finset U) (p : U → ℝ) (hp : ∑ a ∈ u, p a = 1)
    (x : U → A → ℝ) (y : B → ℝ) :
    crossBound s t k (fun i ↦ ∑ a ∈ u, p a * x a i) y =
      ∑ a ∈ u, p a * crossBound s t k (x a) y := by
  let d := 1 - ∑ j ∈ t, y j
  let r := fun i ↦ 1 - ∑ j ∈ t, y j * k i j
  have e (z : A → ℝ) : crossBound s t k z y = d - ∑ i ∈ s, z i * r i :=
    cross_line s t k z y
  simp only [e, mul_sub, sum_sub_distrib]
  rw [← sum_mul, hp, one_mul]
  congr 1
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem cross_independent (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (u : Finset U) (v : Finset V) (p : U → ℝ) (r : V → ℝ)
    (hp : ∑ a ∈ u, p a = 1) (hr : ∑ b ∈ v, r b = 1)
    (x : U → A → ℝ) (y : V → B → ℝ) :
    crossBound s t k (fun i ↦ ∑ a ∈ u, p a * x a i)
        (fun j ↦ ∑ b ∈ v, r b * y b j) =
      ∑ a ∈ u, p a * ∑ b ∈ v, r b * crossBound s t k (x a) (y b) := by
  rw [cross_mean s t k u p hp]
  refine sum_congr rfl fun a _ ↦ congrArg (p a * ·) ?_
  rw [cross_swap, cross_mean _ _ _ v r hr]
  exact sum_congr rfl fun b _ ↦ congrArg (r b * ·) (cross_swap s t k _ _).symm

theorem clipped_cross_bound (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ t, k i j ≤ 1)
    (u : Finset U) (v : Finset V) (p : U → ℝ) (r : V → ℝ)
    (hp : ∑ a ∈ u, p a = 1) (hr : ∑ b ∈ v, r b = 1)
    (hp0 : ∀ a ∈ u, 0 ≤ p a) (hr0 : ∀ b ∈ v, 0 ≤ r b)
    (x : U → A → ℝ) (y : V → B → ℝ)
    (hx : ∀ a ∈ u, ∀ i ∈ s, 0 ≤ x a i)
    (hy : ∀ b ∈ v, ∀ j ∈ t, 0 ≤ y b j)
    (X : A → ℝ) (Y : B → ℝ)
    (hX : ∀ i ∈ s, ∑ a ∈ u, p a * x a i ≤ X i)
    (hY : ∀ j ∈ t, ∑ b ∈ v, r b * y b j ≤ Y j)
    (hXt : ∑ i ∈ s, X i ≤ 1) (hYt : ∑ j ∈ t, Y j ≤ 1)
    (z : U → V → ℝ)
    (hz : ∀ a ∈ u, ∀ b ∈ v, 0 ≤ z a b)
    (small : ∀ a ∈ u, ∑ i ∈ s, x a i < 1 → ∀ b ∈ v,
      crossBound s t k (x a) (y b) ≤ z a b) :
    crossBound s t k X Y ≤ ∑ a ∈ u, p a * ∑ b ∈ v, r b * z a b := by
  let d (a : U) := ∑ i ∈ s, x a i
  let f (a : U) (i : A) := x a i / max 1 (d a)
  have one (a : U) : 1 ≤ max 1 (d a) := le_max_left _ _
  have fp (a : U) (ha : a ∈ u) (i : A) (hi : i ∈ s) :
      0 ≤ f a i :=
    div_nonneg (hx a ha i hi) (zero_le_one.trans (one a))
  have hF (i : A) (hi : i ∈ s) : ∑ a ∈ u, p a * f a i ≤ X i := by
    refine le_trans (sum_le_sum ?_) (hX i hi)
    exact fun a ha ↦ mul_le_mul_of_nonneg_left
      (div_le_self (hx a ha i hi) (one a)) (hp0 a ha)
  have Xp (i : A) (hi : i ∈ s) : 0 ≤ X i :=
    le_trans (sum_nonneg fun a ha ↦ mul_nonneg (hp0 a ha) (hx a ha i hi)) (hX i hi)
  let G (j : B) := ∑ b ∈ v, r b * y b j
  have gp (j : B) (hj : j ∈ t) : 0 ≤ G j :=
    sum_nonneg fun b hb ↦ mul_nonneg (hr0 b hb) (hy b hb j hj)
  have hG : ∑ j ∈ t, G j ≤ 1 := (sum_le_sum hY).trans hYt
  have h1 : crossBound s t k X Y ≤ crossBound s t k X G := by
    rw [cross_swap, cross_swap s t k X G]
    exact cross_left _ _ _ (fun j hj i hi ↦ hk i hi j hj) X hY Xp hXt
  refine le_trans (h1.trans (cross_left s t k hk G hF gp hG)) ?_
  unfold G
  rw [cross_independent s t k u v p r hp hr]
  refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left ?_ (hr0 b hb)) (hp0 a ha)
  by_cases low : d a < 1
  · have fe : f a = x a := by
      funext i
      simp [f, max_eq_left low.le]
    rw [fe]
    exact small a ha low b hb
  · have dh : 1 ≤ d a := not_lt.mp low
    have hf : ∑ i ∈ s, f a i = 1 := by
      simp only [f, max_eq_right dh, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ (zero_lt_one.trans_le dh).ne'
    exact (cross_zero _ _ _ hk (f a) (y b) (fp a ha) (hy b hb) hf).trans (hz a ha b hb)

end Erdos11
end

#print axioms Erdos11.cross_independent
#print axioms Erdos11.clipped_cross_bound
end

@[expose] public section
noncomputable section
namespace Erdos11.Ordered

open Finset

variable {ι : Type*}

def independent (K : ι → Finset ι) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∈ K i

def Clique (K : ι → Finset ι) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∉ K i

open scoped Classical in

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

theorem Z_delete (hk : ∀ i j, j ∈ K i ↔ i ∈ K j) (w : ι → ℝ)
    (i : ι) (s : Finset ι) (hi : i ∈ s) :
    Z K w s = Z K w (s.erase i) - w i * Z K w (s.erase i ∩ K i) := by
  simpa only [insert_erase hi] using Z_insert hk w (notMem_erase i s)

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

def mean (μ : ∀ a, B a → ℝ) (f : (∀ a, B a) → ℝ) :
    List A → (∀ a, B a) → ℝ
  | [], y => f y
  | a :: l, y => ∑ b, μ a b * mean μ f l (Function.update y a b)

def Stable (S : Finset A) (f : (∀ a, B a) → ℝ) (l : List A) : Prop :=
  ∀ a ∈ l, a ∉ S → ∀ y b, f (Function.update y a b) = f y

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

def Good (K : ι → Finset ι) (F : ι → (∀ a, B a) → ℝ) (y : ∀ a, B a) : Prop :=
  ∀ s, Clique K s → ∑ i ∈ s, F i y < 1

open scoped Classical in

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
end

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

theorem ordered_local_lemma_of_budget (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a < 1) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * ∏ a ∈ S i, (1 - c a)) (y : ∀ a, B a) :
    (∏ i, (1 - w i)) ≤ success (compatible S) μ F l y := by
  obtain ⟨hw', hb'⟩ := budget_criterion (ordered_nonempty ho) hw hc hload hb
  exact ordered_local_lemma hμ h1 hf ho hp hw hw' hb' y

theorem exists_ordered_assignment_of_budget (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a < 1) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * ∏ a ∈ S i, (1 - c a)) :
    ∃ y, Good (compatible S) F y := by
  obtain ⟨hw', hb'⟩ := budget_criterion (ordered_nonempty ho) hw hc hload hb
  exact exists_ordered_assignment hμ h1 hf ho hp hw hw' hb'

omit [DecidableEq A] in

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

theorem ordered_local_lemma_of_exp_budget (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, c a ≤ 1 / 2) (hload : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (hb : ∀ i, p i ≤ w i * Real.exp (-(∑ a ∈ S i, 2 * c a))) (y : ∀ a, B a) :
    (∏ i, (1 - w i)) ≤ success (compatible S) μ F l y :=
  ordered_local_lemma_of_budget hμ h1 hf ho hp hw (fun a ↦ by linarith [hc a])
    hload (budget_of_exp hw hc hload hb) y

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
end

@[expose] public section
noncomputable section
namespace Erdos11.Ordered
open Finset

variable {I : Type*} [Fintype I]

def splitScore (d : ℝ) (f h : I → ℝ) : Option (I × I) → ℝ
  | none => if ∑ j, h j ≤ d then ∑ i, f i else 0
  | some (i,j) => f i * h j / d

theorem splitScore_nonneg {d : ℝ} {f h : I → ℝ}
    (hd : 0 < d) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i)
    (v : Option (I × I)) : 0 ≤ splitScore d f h v := by
  rcases v with _ | ⟨i,j⟩
  · simp only [splitScore]
    split
    · exact sum_nonneg fun i _ ↦ hf i
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (hf i) (hh j)) hd.le

theorem splitScore_overflow (d : ℝ) (f h : I → ℝ) :
    ∑ p : I × I, splitScore d f h (some p) = (∑ i, f i) * (∑ j, h j) / d := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [splitScore, div_eq_mul_inv, sum_mul, mul_sum]

theorem splitScore_majorant {d : ℝ} {f h : I → ℝ}
    (hd : 0 < d) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i) :
    ∑ i, f i ≤ ∑ v, splitScore d f h v := by
  rw [Fintype.sum_option, splitScore_overflow]
  have hf0 : 0 ≤ ∑ i, f i := sum_nonneg fun i _ ↦ hf i
  simp only [splitScore]
  split
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hf0 (sum_nonneg fun j _ ↦ hh j)) hd.le)
  · rename_i ht
    rw [zero_add]
    exact (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (not_le.mp ht).le hf0)

variable {A : Type*} [DecidableEq A] {B : A → Type*} [∀ a, Fintype (B a)]
    {μ : ∀ a, B a → ℝ}

private theorem mean_sum (μ : ∀ a, B a → ℝ) (f : I → (∀ a, B a) → ℝ)
    (l : List A) (y : ∀ a, B a) :
    mean μ (fun z ↦ ∑ i, f i z) l y = ∑ i, mean μ (f i) l y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    simp only [mean, ih, mul_sum]
    exact sum_comm

private theorem mean_le {f g : (∀ a, B a) → ℝ}
    (hμ : ∀ a b, 0 ≤ μ a b) (h : ∀ y, f y ≤ g y)
    (l : List A) (y : ∀ a, B a) :
    mean μ f l y ≤ mean μ g l y := by
  induction l generalizing y with
  | nil => exact h y
  | cons a l ih =>
    rw [mean, mean]
    exact sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ih _) (hμ a b)

private theorem mean_append (μ : ∀ a, B a → ℝ) (f : (∀ a, B a) → ℝ)
    (l t : List A) (y : ∀ a, B a) :
    mean μ f (l ++ t) y = mean μ (mean μ f t) l y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, mean, ih]

private theorem mean_times_history (μ : ∀ a, B a → ℝ)
    (f h : (∀ a, B a) → ℝ) (l : List A) (y : ∀ a, B a)
    (hs : ∀ a ∈ l, ∀ y b, h (Function.update y a b) = h y) :
    mean μ (fun z ↦ f z * h z) l y = mean μ f l y * h y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [mean, mean, sum_mul]
    exact sum_congr rfl fun b _ ↦ by
      rw [ih _ (fun k hk ↦ hs k (List.mem_cons_of_mem _ hk)), hs a (by simp), mul_assoc]

private theorem mean_div (μ : ∀ a, B a → ℝ)
    (f : (∀ a, B a) → ℝ) (d : ℝ) (l : List A) (y : ∀ a, B a) :
    mean μ (fun z ↦ f z / d) l y = mean μ f l y / d := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    simp only [mean, ih]
    simp only [div_eq_mul_inv, sum_mul, mul_assoc]

theorem splitScore_light (μ : ∀ a, B a → ℝ)
    (f h : I → (∀ a, B a) → ℝ) (l : List A) (y : ∀ a, B a)
    {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ i, ∀ a ∈ l, ∀ y b, h i (Function.update y a b) = h i y)
    (hf : ∀ i, mean μ (f i) l y ≤ h i y) :
    mean μ (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) none) l y ≤ d := by
  let g : (∀ a, B a) → ℝ := fun z ↦ if ∑ j, h j z ≤ d then 1 else 0
  have hg : ∀ a ∈ l, ∀ z b, g (Function.update z a b) = g z := by
    intro a ha z b
    simp only [g, fun i ↦ hs i a ha z b]
  have eq : (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) none) =
      fun z ↦ (∑ i, f i z) * g z := by
    funext z
    simp only [splitScore, g]
    split <;> simp
  rw [eq, mean_times_history _ _ _ _ _ hg, mean_sum]
  unfold g
  split
  · rename_i hle
    rw [mul_one]
    exact (sum_le_sum fun i _ ↦ hf i).trans hle
  · simpa only [mul_zero] using hd

theorem splitScore_pair (hμ : ∀ a b, 0 ≤ μ a b)
    (f h : I → (∀ a, B a) → ℝ) (u l : List A) (y : ∀ a, B a)
    {d : ℝ} (hd : 0 < d)
    (hs : ∀ i, ∀ a ∈ l, ∀ z b, h i (Function.update z a b) = h i z)
    (hh : ∀ i z, 0 ≤ h i z)
    (hf : ∀ i z, mean μ (f i) l z ≤ h i z)
    (i j : I) :
    mean μ (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z)
      (some (i,j))) (u ++ l) y ≤ mean μ (fun z ↦ h i z * h j z) u y / d := by
  simp only [splitScore]
  rw [mean_div, mean_append]
  apply div_le_div_of_nonneg_right _ hd.le
  apply mean_le hμ _ u y
  intro z
  rw [mean_times_history _ _ _ _ _ (hs j)]
  exact mul_le_mul_of_nonneg_right (hf i z) (hh j z)

variable {f h : I → (∀ a, B a) → ℝ} {d p : ℝ} {S : Finset A} {l : List A}

theorem ordered_light {u t : List A} {a : A} (hl : l = u ++ a :: t)
    (ha : a ∈ S) (hu : ∀ k ∈ u, k ∉ S) (hd : 0 ≤ d)
    (hst : ∀ i, Stable S (f i) t)
    (hs : ∀ i, ∀ k ∈ a :: t, ∀ y b, h i (Function.update y k b) = h i y)
    (hf : ∀ i z, mean μ (f i) (a :: t) z ≤ h i z) :
    OrderedScore μ l S
      (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) none) d := by
  refine ⟨u,a,t,hl,ha,hu,?_,fun y ↦ splitScore_light μ f h _ y hd hs (fun i ↦ hf i y)⟩
  intro k hk hn y b
  have h₁ : (fun i ↦ f i (Function.update y k b)) = fun i ↦ f i y :=
    funext fun i ↦ hst i k hk hn y b
  have h₂ : (fun i ↦ h i (Function.update y k b)) = fun i ↦ h i y :=
    funext fun i ↦ hs i k (List.mem_cons_of_mem _ hk) y b
  dsimp only
  rw [h₁,h₂]

theorem ordered_pair {u t v r : List A} {a : A} (hl : l = u ++ a :: t)
    (ha : a ∈ S) (hu : ∀ k ∈ u, k ∉ S) (hr : a :: t = v ++ r)
    (hμ : ∀ k b, 0 ≤ μ k b) (hd : 0 < d)
    (hs : ∀ i, ∀ k ∈ r, ∀ z b, h i (Function.update z k b) = h i z)
    (hh : ∀ i z, 0 ≤ h i z)
    (hf : ∀ i z, mean μ (f i) r z ≤ h i z)
    (i j : I) (hsi : Stable S (f i) t) (hsj : Stable S (h j) t)
    (hp : ∀ y, mean μ (fun z ↦ h i z * h j z) v y ≤ p * d) :
    OrderedScore μ l S
      (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) (some (i,j))) p := by
  refine ⟨u,a,t,hl,ha,hu,?_,?_⟩
  · intro k hk hn y b
    simp only [splitScore, hsi k hk hn y b, hsj k hk hn y b]
  · intro y
    rw [hr]
    exact (splitScore_pair hμ f h v r y hd hs hh hf i j).trans ((div_le_iff₀ hd).mpr (hp y))

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [∀ a, Fintype (B a)] in

theorem splitScore_recover {U : J → Finset A} {F : J → (∀ a, B a) → ℝ}
    {y : ∀ a, B a} {v : Option (I × I) → J}
    (hv : Function.Injective v) {a : A} (ha : ∀ t, a ∈ U (v t))
    {f h : I → ℝ} (hd : 0 < d) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i)
    (hs : ∀ t, F (v t) y = splitScore d f h t)
    (hg : Good (compatible U) F y) :
    ∑ i, f i < 1 := by
  have hq : Clique (compatible U) (univ.image v) := by
    intro i hi j hj _ he
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    exact disjoint_left.mp (mem_filter.mp he).2 (ha s) (ha t)
  have hc := hg _ hq
  rw [sum_image hv.injOn] at hc
  simp_rw [hs] at hc
  exact lt_of_le_of_lt (splitScore_majorant hd hf hh) hc

theorem exists_split_avoidance {K : Type*}
    (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    {U : J → Finset A} {F : J → (∀ a, B a) → ℝ}
    {p x : J → ℝ} (hF : ∀ j y, 0 ≤ F j y)
    (ho : ∀ j, OrderedScore μ l (U j) (F j) (p j))
    (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, 0 ≤ x j) (hx' : ∀ j, x j < 1)
    (hb : ∀ j, p j ≤ x j * ∏ i ∈ univ.erase j \ compatible U j, (1 - x i))
    {v : K → Option (I × I) → J} {a : K → A}
    (hv : ∀ k, Function.Injective (v k)) (ha : ∀ k t, a k ∈ U (v k t))
    {d : K → ℝ} {f h : K → I → (∀ a, B a) → ℝ}
    (hd : ∀ k, 0 < d k) (hf : ∀ k i z, 0 ≤ f k i z) (hh : ∀ k i z, 0 ≤ h k i z)
    (hs : ∀ k t z, F (v k t) z =
      splitScore (d k) (fun i ↦ f k i z) (fun i ↦ h k i z) t) :
    ∃ y, Good (compatible U) F y ∧ ∀ k i, f k i y < 1 := by
  obtain ⟨y,hy⟩ := exists_ordered_assignment hμ h1 hF ho hp hx hx' hb
  refine ⟨y,hy,fun k i ↦ ?_⟩
  have ht := splitScore_recover (hv k) (ha k) (hd k)
    (fun j ↦ hf k j y) (fun j ↦ hh k j y) (fun t ↦ hs k t y) hy
  exact lt_of_le_of_lt (single_le_sum (f := fun j ↦ f k j y)
    (fun j _ ↦ hf k j y) (mem_univ i)) ht

end Erdos11.Ordered
end

#print axioms Erdos11.Ordered.splitScore_nonneg
#print axioms Erdos11.Ordered.splitScore_overflow
#print axioms Erdos11.Ordered.splitScore_majorant
#print axioms Erdos11.Ordered.splitScore_light
#print axioms Erdos11.Ordered.splitScore_pair
#print axioms Erdos11.Ordered.ordered_light
#print axioms Erdos11.Ordered.ordered_pair
#print axioms Erdos11.Ordered.splitScore_recover
#print axioms Erdos11.Ordered.exists_split_avoidance
end
