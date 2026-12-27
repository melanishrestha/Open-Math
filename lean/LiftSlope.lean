module

public import Stepanov
public import Orders
public import PrimeIncidence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
open Finset
namespace Erdos11

variable {p r L Q : ℕ}

private def spanSize (w : ℤ × ℤ) : ℕ := max w.1.natAbs w.2.natAbs

private def along (R x : ZMod p) (w : ℤ × ℤ) : Prop :=
  x * w.1 + (R - x) * w.2 = 0

private def shortest (R x : ZMod p) (w : ℤ × ℤ) : Prop :=
  along R x w ∧ 0 < spanSize w ∧ spanSize w < p ∧
    ∀ z : ℤ × ℤ, along R x z → 0 < spanSize z → spanSize w ≤ spanSize z

private theorem shortest_exists [Fact p.Prime] {R : ZMod p} (hr : R ≠ 0) (x : ZMod p) :
    ∃ w, shortest R x w := by
  classical
  let z : ℤ × ℤ := ((R-x).val, -(x.val : ℤ))
  have hz : along R x z := by
    simp only [along, z, Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val]
    ring
  have hzp : 0 < spanSize z := by
    have hn : (R-x).val ≠ 0 ∨ x.val ≠ 0 := by
      simp only [ne_eq, ZMod.val_eq_zero]
      by_cases h : x = 0
      · left
        rwa [h, sub_zero]
      · exact Or.inr h
    simp only [spanSize, z, Int.natAbs_neg, Int.natAbs_natCast]
    omega
  have hlt : spanSize z < p := by
    simp only [spanSize, z, Int.natAbs_neg, Int.natAbs_natCast]
    exact max_lt (ZMod.val_lt _) (ZMod.val_lt _)
  let P := fun m : ℕ => ∃ w, along R x w ∧ 0 < spanSize w ∧ spanSize w = m
  have h : ∃ m, P m := ⟨_, z, hz, hzp, rfl⟩
  obtain ⟨w, hw, hpw, hmw⟩ := Nat.find_spec h
  refine ⟨w, hw, hpw, ?_, ?_⟩
  · rw [hmw]
    exact (Nat.find_min' h (show P (spanSize z) from ⟨z, hz, hzp, rfl⟩)).trans_lt hlt
  · intro u hu hp
    rw [hmw]
    exact Nat.find_min' h ⟨u, hu, hp, rfl⟩

private theorem short_cast_eq_zero {u : ℤ} (hu : u.natAbs < p)
    (h : (u : ZMod p) = 0) : u = 0 := by
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [Int.natAbs_natCast] at hd
  by_contra he
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr he) hu hd

private theorem along_unique [Fact p.Prime] {R x y : ZMod p} (hr : R ≠ 0)
    {w : ℤ × ℤ} (hw : 0 < spanSize w) (hlt : spanSize w < p)
    (hx : along R x w) (hy : along R y w) : x = y := by
  unfold along at hx hy
  have he : (x - y) * ((w.1 : ZMod p) - w.2) = 0 := by
    linear_combination hx - hy
  by_contra hn
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn))
  have hz : R * (w.2 : ZMod p) = 0 := by
    rw [h] at hx
    linear_combination hx
  have hz' := (mul_eq_zero.mp hz).resolve_left hr
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hlt
  have e₁ := short_cast_eq_zero h₁ (h.trans hz')
  have e₂ := short_cast_eq_zero h₂ hz'
  simp [spanSize, e₁, e₂] at hw

private def signedVec (w : ℤ × ℤ) (b : Bool) : ℤ × ℤ :=
  if b then w else (-w.1, -w.2)

private theorem signedVec_size (w : ℤ × ℤ) (b : Bool) :
    spanSize (signedVec w b) = spanSize w := by
  cases b <;> simp [signedVec, spanSize]

private theorem signedVec_along {R x : ZMod p} {w : ℤ × ℤ} (hw : along R x w) (b : Bool) :
    along R x (signedVec w b) := by
  cases b
  · simp only [signedVec, Bool.false_eq_true, ↓reduceIte, along, Int.cast_neg, mul_neg,
      ← neg_add, neg_eq_zero]
    exact hw
  · exact hw

private theorem signedVec_injective {w : ℤ × ℤ} (hw : 0 < spanSize w) :
    Function.Injective (signedVec w) := by
  intro b c e
  cases b <;> cases c <;> try rfl
  all_goals
    simp only [signedVec, Bool.false_eq_true, ↓reduceIte] at e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    simp only [] at e₁ e₂
    unfold spanSize at hw
    omega

private theorem shortest_count [Fact p.Prime] {R : ZMod p} (hr : R ≠ 0)
    (S : Finset (ZMod p)) (w : ZMod p → ℤ × ℤ) (hw : ∀ x, shortest R x (w x))
    (m : ℕ) : #{x ∈ S | spanSize (w x) = m} ≤ 4 * m := by
  by_cases hm : m = 0
  · subst m
    rw [filter_eq_empty_iff.mpr (fun x _ => (hw x).2.1.ne'), card_empty]
  let A := Icc (-(m:ℤ)) m
  let B := Icc (1 - (m:ℤ)) ((m:ℤ) - 1)
  let T := S.filter fun x => spanSize (w x) = m
  have hs : B ×ˢ B ⊆ A ×ˢ A := by
    intro z hz
    simp only [A, B, mem_product, mem_Icc] at hz ⊢
    omega
  have hcard : #(A ×ˢ A \ B ×ˢ B) = 8 * m := by
    rw [card_sdiff_of_subset hs, card_product, card_product]
    have ha : #A = 2 * m + 1 := by unfold A; rw [Int.card_Icc]; omega
    have hb : #B = 2 * m - 1 := by unfold B; rw [Int.card_Icc]; omega
    rw [ha, hb, show 2 * m + 1 = 2 * m - 1 + 2 by omega]
    generalize hx : 2 * m - 1 = k
    rw [add_mul, mul_add, mul_add]
    omega
  have h : #(T ×ˢ (univ : Finset Bool)) ≤ #(A ×ˢ A \ B ×ˢ B) := by
    refine card_le_card_of_injOn (fun a => signedVec (w a.1) a.2) ?_ ?_
    · rintro ⟨x, b⟩ hx
      have he : spanSize (signedVec (w x) b) = m :=
        (signedVec_size _ _).trans (mem_filter.mp (mem_product.mp hx).1).2
      change signedVec (w x) b ∈ A ×ˢ A \ B ×ˢ B
      simp only [A, B, mem_sdiff, mem_product, mem_Icc]
      unfold spanSize at he
      omega
    · rintro ⟨x, b⟩ _ ⟨y, c⟩ _ e
      change signedVec (w x) b = signedVec (w y) c at e
      have hx := hw x
      have hy := signedVec_along (hw y).1 c
      rw [← e] at hy
      have he : x = y := along_unique hr (by rw [signedVec_size]; exact hx.2.1)
        (by rw [signedVec_size]; exact hx.2.2.1) (signedVec_along hx.1 b) hy
      subst y
      exact Prod.ext rfl (signedVec_injective hx.2.1 e)
  rw [card_product, card_univ, Fintype.card_bool, hcard] at h
  change #T ≤ 4 * m
  omega

private def lineKey (w : ℤ × ℤ) (u v : ℕ) : ℤ := w.1 * v - w.2 * u

private def longAxis (w : ℤ × ℤ) (u v : ℕ) : ℕ :=
  if w.2.natAbs ≤ w.1.natAbs then u else v

private theorem lineKey_sub (w : ℤ × ℤ) (u v s t : ℕ) :
    lineKey w u v - lineKey w s t =
      w.1 * ((v : ℤ) - t) - w.2 * ((u : ℤ) - s) := by
  unfold lineKey
  ring

private theorem lineKey_bound (w : ℤ × ℤ) {u v s t : ℕ}
    (hu : u ≤ Q) (hv : v ≤ Q) (hs : s ≤ Q) (ht : t ≤ Q) :
    (lineKey w u v - lineKey w s t).natAbs ≤ 2 * spanSize w * Q := by
  rw [lineKey_sub]
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, two_mul, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (le_max_left ..) (by omega))
    (Nat.mul_le_mul (le_max_right ..) (by omega))

private theorem lineKey_vanish [Fact p.Prime] {R x : ZMod p} (hx : x ≠ 0)
    {w : ℤ × ℤ} (hw : along R x w) {u v s t : ℕ}
    (hd : along R x ((u : ℤ) - s, (v : ℤ) - t)) :
    ((lineKey w u v - lineKey w s t : ℤ) : ZMod p) = 0 := by
  apply (mul_eq_zero.mp (show x * _ = 0 from ?_)).resolve_left hx
  rw [lineKey_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  unfold along at hw hd
  linear_combination (((v : ℤ) - t : ℤ) : ZMod p) * hw - (w.2 : ZMod p) * hd

private theorem close_of_eq_div {u v m : ℕ} (hm : 0 < m) (he : u / m = v / m) :
    ((u : ℤ) - v).natAbs < m := by
  have h := Nat.mod_add_div u m
  rw [he] at h
  have := Nat.mod_add_div v m
  have := Nat.mod_lt u hm
  have := Nat.mod_lt v hm
  omega

private theorem lineKey_close {w : ℤ × ℤ} (hw : 0 < spanSize w) {u v s t : ℕ}
    (hkey : lineKey w u v = lineKey w s t)
    (haxis : longAxis w u v / spanSize w = longAxis w s t / spanSize w) :
    spanSize ((u : ℤ) - s, (v : ℤ) - t) < spanSize w := by
  have he := sub_eq_zero.mpr hkey
  rw [lineKey_sub, sub_eq_zero] at he
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  have hl := close_of_eq_div hw haxis
  unfold spanSize at *
  unfold longAxis at hl
  by_cases hc : w.2.natAbs ≤ w.1.natAbs
  · rw [ite_eq_left hc, ite_eq_left hc, max_eq_left hc] at hl
    rw [max_eq_left hc] at hw ⊢
    apply max_lt hl
    apply Nat.lt_of_mul_lt_mul_left
    rw [h]
    exact (Nat.mul_le_mul_right _ hc).trans_lt (Nat.mul_lt_mul_of_pos_left hl hw)
  · have hc' := (lt_of_not_ge hc).le
    rw [ite_eq_right hc, ite_eq_right hc, max_eq_right hc'] at hl
    rw [max_eq_right hc'] at hw ⊢
    refine max_lt ?_ hl
    apply Nat.lt_of_mul_lt_mul_left
    rw [← h]
    exact (Nat.mul_le_mul_right _ hc').trans_lt (Nat.mul_lt_mul_of_pos_left hl hw)

private theorem lineKey_count [Fact p.Prime] {R x : ZMod p}
    (hx : x ≠ 0) {w : ℤ × ℤ} (hw : shortest R x w)
    {α : Type*} (S : Finset α) (u v : α → ℕ)
    (hu : ∀ a ∈ S, u a ≤ Q) (hv : ∀ a ∈ S, v a ≤ Q)
    (hi : ∀ a ∈ S, ∀ b ∈ S, u a = u b → v a = v b → a = b)
    (hd : ∀ a ∈ S, ∀ b ∈ S, along R x ((u a : ℤ) - u b, (v a : ℤ) - v b)) :
    #S ≤ (2 * spanSize w * Q / p + 1) * (Q / spanSize w + 1) := by
  by_cases hn : S.Nonempty
  · let D := fun a => lineKey w (u a) (v a)
    let A := fun a => longAxis w (u a) (v a)
    obtain ⟨c, hc, hmin⟩ := exists_min_image S D hn
    let f := fun a => (D a - D c).toNat
    have hf (a) (ha : a ∈ S) : (f a : ℤ) = D a - D c :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hmin a ha))
    have hmod (a) (ha : a ∈ S) : p ∣ f a := by
      rw [← ZMod.natCast_eq_zero_iff, ← Int.cast_natCast, hf a ha]
      exact lineKey_vanish hx hw.1 (hd a ha c hc)
    have he : #S ≤ #(range (2 * spanSize w * Q / p + 1) ×ˢ range (Q / spanSize w + 1)) := by
      refine card_le_card_of_injOn (fun a => (f a / p, A a / spanSize w)) ?_ ?_
      · intro a ha
        refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right ?_)), mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right ?_))⟩
        · have hb := lineKey_bound w (hu a ha) (hv a ha) (hu c hc) (hv c hc)
          change (D a - D c).natAbs ≤ _ at hb
          rw [← hf a ha, Int.natAbs_natCast] at hb
          exact hb
        · unfold A longAxis
          split
          · exact hu a ha
          · exact hv a ha
      · intro a ha b hb e
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        have ek : D a = D b := by
          have he := congrArg (fun n => n * p) e₁
          rw [Nat.div_mul_cancel (hmod a ha), Nat.div_mul_cancel (hmod b hb)] at he
          have h := congrArg Int.ofNat he
          change (f a : ℤ) = f b at h
          rw [hf a ha, hf b hb] at h
          omega
        have hclose := lineKey_close hw.2.1 ek e₂
        have hd' := hd a ha b hb
        by_cases hp : 0 < spanSize ((u a : ℤ) - u b, (v a : ℤ) - v b)
        · exact (not_le_of_gt hclose (hw.2.2.2 _ hd' hp)).elim
        · unfold spanSize at hp
          apply hi a ha b hb <;> omega
    rwa [card_product, card_range, card_range] at he
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

private theorem point_count [Fact p.Prime] {R x : ZMod p}
    (hx : x ≠ 0) {w : ℤ × ℤ} (hw : shortest R x w)
    {α : Type*} (S : Finset α) (u v : α → ℕ)
    (hu : ∀ a ∈ S, u a ≤ Q) (hv : ∀ a ∈ S, v a ≤ Q)
    (hi : ∀ a ∈ S, ∀ b ∈ S, u a = u b → v a = v b → a = b)
    (hd : ∀ a ∈ S, ∀ b ∈ S, along R x ((u a : ℤ) - u b, (v a : ℤ) - v b)) :
    #S ≤ 1 + 2 * (2 * Q ^ 2 / p) + Q / spanSize w := by
  let m := spanSize w
  by_cases hm : m ≤ Q
  · have hp : 0 < p := (Fact.out : p.Prime).pos
    have h₁ : 2 * m * Q / p ≤ 2 * Q ^ 2 / p := by
      apply Nat.div_le_div_right
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_right Q (Nat.mul_le_mul_left _ hm)
    have h₂ : 2 * m * Q / p * (Q / m) ≤ 2 * Q ^ 2 / p := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      calc
        _ = (2 * m * Q / p * p) * (Q / m) := by ring
        _ ≤ 2 * m * Q * (Q / m) :=
          Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
        _ = 2 * Q * (m * (Q / m)) := by ring
        _ ≤ 2 * Q * Q := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
        _ = _ := by ring
    have h := lineKey_count hx hw S u v hu hv hi hd
    change #S ≤ (2 * m * Q / p + 1) * (Q / m + 1) at h
    rw [add_mul, mul_add, mul_one, one_mul] at h
    change #S ≤ 1 + 2 * (2 * Q ^ 2 / p) + Q / m
    omega
  · suffices #S ≤ 1 from this.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    apply card_le_one.mpr
    intro a ha b hb
    have ha₁ := hu a ha
    have ha₂ := hv a ha
    have hb₁ := hu b hb
    have hb₂ := hv b hb
    by_cases hp : 0 < spanSize ((u a : ℤ) - u b, (v a : ℤ) - v b)
    · have h : m ≤ _ := hw.2.2.2 _ (hd a ha b hb) hp
      unfold spanSize at h
      omega
    · unfold spanSize at hp
      apply hi a ha b hb <;> omega

private theorem weighted_sum {α : Type*} (S : Finset α) (g : α → ℕ)
    (hg : ∀ x, 0 < g x) (hcard : ∀ m : ℕ, #{x ∈ S | g x = m} ≤ 4 * m) (Q H : ℕ) :
    H * (∑ x ∈ S, Q / g x) ≤ Q * (#S + 2 * H * (H - 1)) := by
  let W := fun (m : ℕ) x =>
    if g x = m + 1 then (H - 1 - m) * (Q / (m + 1)) else 0
  have hw (x : α) : H * (Q / g x) ≤ Q + ∑ m ∈ range H, W m x := by
    by_cases ht : g x ≤ H
    · have hp := hg x
      let k := g x - 1
      have he : g x = k + 1 := by unfold k; omega
      have hk : k ∈ range H := mem_range.mpr (by omega)
      rw [sum_eq_single_of_mem k hk]
      · unfold W
        rw [ite_eq_left he, ← he, show H - 1 - k = H - g x by omega]
        calc
          _ = g x * (Q / g x) + (H - g x) * (Q / g x) := by
            rw [← add_mul, Nat.add_sub_of_le ht]
          _ ≤ _ := Nat.add_le_add_right (Nat.mul_div_le ..) _
      · intro n _ hn
        unfold W
        rw [ite_eq_right (show g x ≠ n + 1 by omega)]
    · exact ((Nat.mul_le_mul_right _ (le_of_not_ge ht)).trans
        (Nat.mul_div_le ..)).trans (Nat.le_add_right ..)
  have hm (m : ℕ) : (∑ x ∈ S, W m x) ≤ (H - 1 - m) * (4 * Q) := by
    unfold W
    rw [← sum_filter, sum_const, smul_eq_mul]
    calc
      _ ≤ 4 * (m + 1) * ((H - 1 - m) * (Q / (m + 1))) :=
        Nat.mul_le_mul_right _ (hcard _)
      _ = (H - 1 - m) * (4 * ((m + 1) * (Q / (m + 1)))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => hw x)).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm]
  refine (Nat.add_le_add_left (sum_le_sum (fun m _ => hm m)) _).trans ?_
  rw [← sum_mul, sum_range_reflect (fun i => i)]
  apply le_of_eq
  rw [show (∑ i ∈ range H, i) * (4 * Q) = 2 * Q * ((∑ i ∈ range H, i) * 2) by ring,
    sum_range_id_mul_two]
  ring

theorem modular_box_card {α : Type*} [Fact p.Prime] {R : ZMod p} (hr : R ≠ 0)
    (S : Finset α) (X : α → ZMod p) (u v : α → ℕ) (H : ℕ)
    (hn : ∀ a ∈ S, X a ≠ 0)
    (hu : ∀ a ∈ S, u a ≤ Q) (hv : ∀ a ∈ S, v a ≤ Q)
    (hi : ∀ a ∈ S, ∀ b ∈ S, X a = X b → u a = u b → v a = v b → a = b)
    (hd : ∀ a ∈ S, ∀ b ∈ S, X a = X b →
      X a * ((u a : ZMod p) - u b) + (R - X a) * ((v a : ZMod p) - v b) = 0) :
    H * #S ≤ H * #(S.image X) * (1 + 2 * (2 * Q ^ 2 / p)) +
      Q * (#(S.image X) + 2 * H * (H - 1)) := by
  classical
  choose w hw using (shortest_exists hr)
  let g := fun x => spanSize (w x)
  have bound (x) (hx : x ∈ S.image X) :
      #{a ∈ S | X a = x} ≤ 1 + 2 * (2 * Q ^ 2 / p) + Q / g x := by
    have hne : x ≠ 0 := by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact hn b hb
    apply point_count hne (hw x) _ u v
    · exact fun a ha => hu a (mem_filter.mp ha).1
    · exact fun a ha => hv a (mem_filter.mp ha).1
    · intro a ha b hb
      obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
      obtain ⟨hb₁, hb₂⟩ := mem_filter.mp hb
      exact hi a ha₁ b hb₁ (ha₂.trans hb₂.symm)
    · intro a ha b hb
      obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
      obtain ⟨hb₁, hb₂⟩ := mem_filter.mp hb
      have he := hd a ha₁ b hb₁ (ha₂.trans hb₂.symm)
      rw [ha₂] at he
      simpa only [along, Int.cast_sub, Int.cast_natCast] using he
  have hsum := weighted_sum (S.image X) g (fun x => (hw x).2.1)
    (shortest_count hr _ w hw) Q H
  have h : #S = ∑ x ∈ S.image X, #{a ∈ S | X a = x} :=
    card_eq_sum_card_fiberwise (f := X) (fun a ha => mem_image_of_mem X ha)
  have hb := sum_le_sum bound
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← h] at hb
  refine (Nat.mul_le_mul_left H hb).trans ?_
  rw [mul_add, ← mul_assoc]
  exact Nat.add_le_add_left hsum _

private abbrev slopeRed (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)

private theorem slope_cancel [Fact p.Prime] {a b : ZMod (p ^ 2)}
    (ha : a ≠ 0) (h : a * b = 0) : slopeRed p b = 0 := by
  by_contra hn
  have hu : IsUnit b := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective b
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hn
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide)).mpr hn
  exact ha (hu.mul_right_cancel (h.trans (zero_mul _).symm))

private theorem ordinary_expansion (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p) :
    let d := orderOf (2 : ZMod p)
    ∃ δ : ZMod (p ^ 2), δ ≠ 0 ∧ (p : ZMod (p^2)) ∣ δ ∧ ∀ i : ℕ,
      (2 : ZMod (p ^ 2)) ^ i = 2 ^ (i % d) + δ * (2 ^ (i % d) * ((i / d : ℕ) : ZMod (p ^ 2))) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  intro d
  let δ := (2 : ZMod (p ^ 2)) ^ d - 1
  have hn : δ ≠ 0 := by
    intro hz
    have hd : squareOrder p ∣ d := orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp hz)
    have he := orderOf_dvd_iff_pow_eq_one.mp
      (show orderOf (2 : ZMod (p ^ 2)) ∣ p - 1 from hd.trans (prime_order_dvd hp ho))
    apply hw
    refine ⟨hp, ho, ?_⟩
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hred : slopeRed p δ = 0 := by
    unfold δ d
    rw [map_sub, map_pow, map_ofNat, map_one, pow_orderOf_eq_one, sub_self]
  have hd : (p : ZMod (p ^ 2)) ∣ δ := by
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective δ
    rw [← hn, map_natCast, ZMod.natCast_eq_zero_iff] at hred
    rw [← hn]
    exact Nat.cast_dvd_cast hred
  have hz := pow_dvd_pow_of_dvd hd 2
  rw [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff] at hz
  have he (n : ℕ) : ((2 : ZMod (p ^ 2)) ^ d) ^ n = 1 + δ * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hδ : (2 : ZMod (p ^ 2)) ^ d = 1 + δ := by unfold δ; ring
      rw [pow_succ ((2 : ZMod (p ^ 2)) ^ d) n, ih, hδ, Nat.cast_succ]
      linear_combination (n : ZMod (p ^ 2)) * hz
  refine ⟨δ, hn, hd, ?_⟩
  intro i
  calc
    _ = (2 : ZMod (p ^ 2)) ^ (i % d + d * (i / d)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, he]; ring

private theorem slope_pow [Fact p.Prime] (ho : Odd p) {i j : ℕ} :
    (2 : ZMod p) ^ i = 2 ^ j ↔ i ≡ j [MOD orderOf (2 : ZMod p)] := by
  have hu := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
  rw [Nat.cast_ofNat] at hu
  exact hu.isOfFinOrder.pow_eq_pow_iff_modEq

private theorem slope_hit {a : ℕ × ℕ} (ha : a ∈ pairHits L p r) :
    (2 : ZMod (p ^ 2)) ^ a.1 + 2 ^ a.2 = r := by
  have he := (mem_filter.mp ha).2
  rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at he

private theorem slope_snd {a : ℕ × ℕ} (ha : a ∈ pairHits L p r) :
    (2 : ZMod p) ^ a.2 = r - 2 ^ a.1 := by
  have he := congrArg (slopeRed p) (slope_hit ha)
  rw [map_add, map_pow, map_pow, map_ofNat, map_natCast] at he
  rw [← he, add_sub_cancel_left]

theorem pairHits_lift_eq (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    {a b : ℕ × ℕ} (ha : a ∈ pairHits L p r) (hb : b ∈ pairHits L p r)
    (hx : (2 : ZMod p) ^ a.1 = 2 ^ b.1) :
    let d := orderOf (2 : ZMod p)
    (2 : ZMod p) ^ a.1 * (((a.1 / d : ℕ) : ZMod p) - (b.1 / d : ℕ)) +
      (r - (2 : ZMod p) ^ a.1) * (((a.2 / d : ℕ) : ZMod p) - (b.2 / d : ℕ)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro d
  have hy : (2 : ZMod p) ^ a.2 = 2 ^ b.2 := by
    rw [slope_snd ha, slope_snd hb, hx]
  have e₁ : a.1 % d = b.1 % d := (slope_pow ho).mp hx
  have e₂ : a.2 % d = b.2 % d := (slope_pow ho).mp hy
  obtain ⟨δ, hn, _, he⟩ := ordinary_expansion hp ho hw
  have hm := (slope_hit ha).trans (slope_hit hb).symm
  rw [he a.1, he a.2, he b.1, he b.2, ← e₁, ← e₂] at hm
  have hz : δ * (2 ^ (a.1 % d) * (((a.1 / d : ℕ) : ZMod (p^2)) - (b.1 / d : ℕ)) +
      2 ^ (a.2 % d) * (((a.2 / d : ℕ) : ZMod (p^2)) - (b.2 / d : ℕ))) = 0 := by
    linear_combination hm
  have h := slope_cancel hn hz
  have he' (i : ℕ) : (2 : ZMod p) ^ (i % d) = 2 ^ i :=
    (slope_pow ho).mpr (Nat.mod_modEq ..)
  simpa only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_natCast, he', slope_snd ha] using h

noncomputable def pairHitResidues (L p r : ℕ) : Finset (ZMod p) :=
  (pairHits L p r).image fun a => (2 : ZMod p) ^ a.1

theorem pairHitResidues_le_order (hp : p.Prime) (ho : Odd p) (L r : ℕ) :
    #(pairHitResidues L p r) ≤ orderOf (2 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod p)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  have hs : pairHitResidues L p r ⊆ (range d).image (fun i => (2 : ZMod p) ^ i) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨a.1 % d, mem_range.mpr (Nat.mod_lt _ hd),
      (slope_pow ho).mpr (Nat.mod_modEq ..)⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range d).le)

theorem pairHitResidues_stepanov (hp : p.Prime) (hr : ¬ p ∣ r) {h : ℕ}
    (hh : 0 < h) (ht : h^3 ≤ orderOf (2 : ZMod p))
    (hu : h * orderOf (2 : ZMod p) ≤ p) (L : ℕ) :
    #(pairHitResidues L p r) * h ≤ 3 * orderOf (2 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have he (i : ℕ) : ((2 : ZMod p) ^ i) ^ orderOf (2 : ZMod p) = 1 := by
    rw [← pow_mul, pow_mul', pow_orderOf_eq_one, one_pow]
  apply prime_stepanov hh ht hu (show (r:ZMod p) ≠ 0 by rwa [ne_eq,ZMod.natCast_eq_zero_iff])
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact ⟨he a.1, by rw [← slope_snd ha]; exact he a.2⟩

#print axioms pairHitResidues_stepanov

theorem pairHitResidues_le_half (hp : p.Prime) (ho : Odd p) (hr : ¬ p ∣ r)
    (hd : orderOf (2 : ZMod p) + 1 < p) (L : ℕ) :
    2 * #(pairHitResidues L p r) ≤ orderOf (2 : ZMod p) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod p)
  have he (i : ℕ) : ((2 : ZMod p) ^ i) ^ d = 1 := by
    unfold d
    rw [← pow_mul, pow_mul', pow_orderOf_eq_one, one_pow]
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  have hn : ((d + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hd
  have hu : IsUnit (r : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr hr).symm
  apply shifted_root_bound _ hpos hn hu
  · exact fun _ _ _ _ h => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    refine ⟨he a.1, ?_⟩
    rw [← slope_snd ha]
    exact he a.2

theorem pairHitResidues_add_two_le (hp : p.Prime) (ho : Odd p) (hr : ¬ p ∣ r)
    (L : ℕ) : #(pairHitResidues L p r) + 2 ≤ p := by
  let : Fact p.Prime := ⟨hp⟩
  have hu := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
  rw [Nat.cast_ofNat] at hu
  have hr' : (r : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have hz : (0 : ZMod p) ∉ pairHitResidues L p r := by
    intro h
    obtain ⟨a, _, he⟩ := mem_image.mp h
    exact (hu.pow _).ne_zero he
  have hr'' : (r : ZMod p) ∉ insert 0 (pairHitResidues L p r) := by
    intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp ((mem_insert.mp h).resolve_left hr')
    have hs := slope_snd ha
    rw [he, sub_self] at hs
    exact (hu.pow _).ne_zero hs
  have h := card_le_univ (insert (r : ZMod p) (insert 0 (pairHitResidues L p r)))
  rwa [card_insert_of_notMem hr'', card_insert_of_notMem hz, ZMod.card] at h

theorem pairHits_lift_slope (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) (L H : ℕ) :
    let Q := (L - 1) / orderOf (2 : ZMod p)
    let M := #(pairHitResidues L p r)
    H * #(pairHits L p r) ≤ H * M * (1 + 2 * (2 * Q ^ 2 / p)) +
      Q * (M + 2 * H * (H - 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (2 : ZMod p)
  have hr' : (r : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  apply modular_box_card hr' (pairHits L p r) (fun a => (2 : ZMod p) ^ a.1)
    (fun a => a.1 / d) (fun a => a.2 / d) H
  · intro a _
    have hu := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
    rw [Nat.cast_ofNat] at hu
    exact (hu.pow _).ne_zero
  · intro a ha
    have h := mem_range.mp (mem_product.mp (mem_filter.mp ha).1).1
    exact Nat.div_le_div_right (show a.1 ≤ L - 1 by omega)
  · intro a ha
    have h := mem_range.mp (mem_product.mp (mem_filter.mp ha).1).2
    exact Nat.div_le_div_right (show a.2 ≤ L - 1 by omega)
  · intro a ha b hb hx hu hv
    have hy : (2 : ZMod p) ^ a.2 = 2 ^ b.2 := by
      rw [slope_snd ha, slope_snd hb, hx]
    have h (i j : ℕ) (he : (2 : ZMod p) ^ i = 2 ^ j) (hq : i / d = j / d) : i = j := by
      have hm : i % d = j % d := (slope_pow ho).mp he
      have h := Nat.mod_add_div i d
      rw [hm, hq, Nat.mod_add_div] at h
      exact h.symm
    exact Prod.ext (h _ _ hx hu) (h _ _ hy hv)
  · intro a ha b hb hx
    exact pairHits_lift_eq hp ho hw ha hb hx

theorem lift_slope_optimize {N B M Q : ℕ}
    (hb : ∀ H : ℕ, H * N ≤ H * B + Q * (M + 2 * H * (H - 1))) :
    (N - B) * ((N - B) + 4 * Q) ≤ 8 * M * Q ^ 2 := by
  have hh (H : ℕ) : H * (N - B) ≤ Q * (M + 2 * H * (H - 1)) := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add'.mpr (hb H)
  by_cases hq : Q = 0
  · have h := hh 1
    simp only [hq, zero_mul, one_mul, Nat.le_zero] at h
    rw [h, zero_mul]
    exact Nat.zero_le _
  let k := (N - B) / (4 * Q)
  let t := (N - B) % (4 * Q)
  have ht : t < 4 * Q := Nat.mod_lt _ (by omega)
  have he : N - B = t + 4 * Q * k := (Nat.mod_add_div _ _).symm
  have h := hh (k + 1)
  rw [Nat.add_sub_cancel, he] at h
  rw [he]
  nlinarith only [Nat.mul_le_mul_left (8 * Q) h, Nat.mul_le_mul_left t ht.le]

theorem pairHits_lift_slope_le (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) {M : ℕ} (hM : #(pairHitResidues L p r) ≤ M)
    (hQ : (L - 1) / orderOf (2 : ZMod p) ≤ Q) (H : ℕ) :
    H * #(pairHits L p r) ≤ H * M * (1 + 2 * (2 * Q ^ 2 / p)) +
      Q * (M + 2 * H * (H - 1)) := by
  refine (pairHits_lift_slope hp ho hw hr L H).trans ?_
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hM)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_le_div_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ _)))) _))
    (Nat.mul_le_mul hQ (Nat.add_le_add_right hM _))

theorem pairHits_lift_quadratic (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) {M : ℕ} (hM : #(pairHitResidues L p r) ≤ M)
    (hQ : (L - 1) / orderOf (2 : ZMod p) ≤ Q) :
    let E := #(pairHits L p r) - M * (1 + 2 * (2 * Q ^ 2 / p))
    E * (E + 4 * Q) ≤ 8 * M * Q ^ 2 := by
  apply lift_slope_optimize
  intro H
  rw [← mul_assoc H]
  exact pairHits_lift_slope_le hp ho hw hr hM hQ H

theorem pairHits_lift_sqrt (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) {M : ℕ} (hM : #(pairHitResidues L p r) ≤ M)
    (hQ : (L - 1) / orderOf (2 : ZMod p) ≤ Q) :
    #(pairHits L p r) + 2 * Q ≤ M * (1 + 2 * (2 * Q ^ 2 / p)) +
      Nat.sqrt ((8 * M + 4) * Q ^ 2) := by
  let E := #(pairHits L p r) - M * (1 + 2 * (2 * Q ^ 2 / p))
  have h : E * (E + 4 * Q) ≤ 8 * M * Q ^ 2 := pairHits_lift_quadratic hp ho hw hr hM hQ
  have h' : E + 2 * Q ≤ Nat.sqrt ((8 * M + 4) * Q ^ 2) := by
    apply Nat.le_sqrt.mpr
    nlinarith only [h]
  unfold E at h'
  omega

theorem pairHits_lift_short_slope (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) (hQ : (L - 1) / orderOf (2 : ZMod p) ≤ Q) (hs : 2 * Q ^ 2 < p)
    (H : ℕ) :
    let d := orderOf (2 : ZMod p)
    H * #(pairHits L p r) ≤ H * d + Q * (d + 2 * H * (H - 1)) := by
  have h := pairHits_lift_slope_le hp ho hw hr (pairHitResidues_le_order hp ho L r) hQ H
  simpa only [Nat.div_eq_of_lt hs, mul_zero, add_zero, mul_one] using h

theorem pairHits_lift_short (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) (hQ : (L - 1) / orderOf (2 : ZMod p) ≤ Q) (hs : 2 * Q ^ 2 < p) :
    let d := orderOf (2 : ZMod p)
    let E := #(pairHits L p r) - d
    E * (E + 4 * Q) ≤ 8 * d * Q ^ 2 := by
  have h := pairHits_lift_quadratic hp ho hw hr (pairHitResidues_le_order hp ho L r) hQ
  simpa only [Nat.div_eq_of_lt hs, mul_zero, add_zero, mul_one] using h

theorem pairHits_lift_short_sqrt (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) (hQ : (L - 1) / orderOf (2 : ZMod p) ≤ Q) (hs : 2 * Q ^ 2 < p) :
    let d := orderOf (2 : ZMod p)
    #(pairHits L p r) + 2 * Q ≤ d + Nat.sqrt ((8 * d + 4) * Q ^ 2) := by
  have h := pairHits_lift_sqrt hp ho hw hr (pairHitResidues_le_order hp ho L r) hQ
  simpa only [Nat.div_eq_of_lt hs, mul_zero, add_zero, mul_one] using h

#print axioms modular_box_card
#print axioms pairHits_lift_eq
#print axioms pairHitResidues_le_order
#print axioms pairHitResidues_le_half
#print axioms pairHitResidues_add_two_le
#print axioms pairHits_lift_slope
#print axioms lift_slope_optimize
#print axioms pairHits_lift_slope_le
#print axioms pairHits_lift_quadratic
#print axioms pairHits_lift_sqrt
#print axioms pairHits_lift_short_slope
#print axioms pairHits_lift_short
#print axioms pairHits_lift_short_sqrt

theorem squareOrder_dvd_lift (hp : p.Prime) (ho : Odd p) :
    squareOrder p ∣ p*orderOf (2 : ZMod p) := by
  by_cases hw : Wieferich p
  · rw [wieferich_prime_order_eq hw]
    exact dvd_mul_left ..
  let d := orderOf (2 : ZMod p)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨δ,_,hδ,he⟩ := ordinary_expansion hp ho hw
  have hz : δ * p = 0 := by
    have h := mul_dvd_mul hδ (dvd_refl (p : ZMod (p ^ 2)))
    rwa [← sq,← Nat.cast_pow, ZMod.natCast_self,zero_dvd_iff] at h
  apply orderOf_dvd_iff_pow_eq_one.mpr
  change (2 : ZMod (p^2))^(p*d) = _
  rw [he, Nat.mul_mod_left, Nat.mul_div_cancel _ hd, pow_zero,one_mul,hz,add_zero]

#print axioms Erdos11.squareOrder_dvd_lift

private theorem nonunit_double {a : ℕ × ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : p ∣ r) (ha : a ∈ pairHits L p r) (hle : a.2 ≤ a.1) :
    let d := orderOf (2 : ZMod p)
    d ∣ 2*(a.1-a.2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hy := slope_snd ha
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hr,zero_sub] at hy
  have hpow : (2 : ZMod p)^(2*a.1) = 2^(2*a.2) := by rw [pow_mul',pow_mul',hy,neg_sq]
  have hm := (slope_pow ho).mp hpow
  intro d
  rw [Nat.mul_sub]
  exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 hle)).mp hm.symm

private noncomputable def ratioIndex (p : ℕ) (a : ℕ × ℕ) : ℕ := 2*(a.1-a.2)/orderOf (2 : ZMod p)

private theorem nonunit_lift {δ : ZMod (p^2)} {a : ℕ × ℕ}
    (hp : p.Prime) (ho : Odd p) (hr : p ∣ r) (ha : a ∈ pairHits L p r) (hle : a.2 ≤ a.1)
    (he : ∀ i : ℕ, (2 : ZMod (p ^ 2)) ^ i =
      2 ^ (i % orderOf (2 : ZMod p)) + δ * (2 ^ (i % orderOf (2 : ZMod p)) *
        ((i / orderOf (2 : ZMod p) : ℕ) : ZMod (p ^ 2)))) :
    δ * ((ratioIndex p a : ZMod (p^2)) * (2:ZMod (p^2))^a.2) = -2 * (r:ZMod (p^2)) := by
  have hz : (r : ZMod (p^2))^2 = 0 := by
    have h := pow_dvd_pow_of_dvd (show (p : ZMod (p^2)) ∣ r from Nat.cast_dvd_cast hr) 2
    rwa [← Nat.cast_pow,ZMod.natCast_self,zero_dvd_iff] at h
  have hδ : (2:ZMod (p^2))^(2*(a.1-a.2)) = 1 + δ * ratioIndex p a := by
    rw [he,Nat.mod_eq_zero_of_dvd (nonunit_double hp ho hr ha hle),pow_zero,one_mul]
    rfl
  have hu := (ZMod.isUnit_iff_coprime 2 (p^2)).mpr ho.pow.coprime_two_left
  rw [Nat.cast_ofNat] at hu
  apply (hu.pow a.2).mul_left_cancel
  have hsum := slope_hit ha
  have hx : ((2:ZMod (p^2))^a.1)^2 =
      (1 + δ * ratioIndex p a) * ((2:ZMod (p^2))^a.2)^2 := by
    rw [← hδ,← pow_mul',← pow_mul',← pow_add,← Nat.mul_add,Nat.sub_add_cancel hle]
  have ht : (2:ZMod (p^2))^a.1 = r - 2^a.2 := eq_sub_of_add_eq hsum
  rw [ht] at hx
  linear_combination hz - hx

private theorem ratio_realize [Fact p.Prime] (ho : Odd p)
    {u v i j : ℕ} (h : (u:ZMod p)*2^i = v*2^j) :
    ∃ k < orderOf (2 : ZMod p), (u:ZMod p) = v*2^k := by
  have hp := (Fact.out : p.Prime)
  let d := orderOf (2 : ZMod p)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  let k := j+d-i%d
  have he : k+i ≡ j [MOD d] := by
    have h0 : k+i%d = j+d := Nat.sub_add_cancel ((Nat.mod_lt i hd).le.trans (Nat.le_add_left ..))
    apply ((Nat.mod_modEq i d).symm.add_left k).trans
    rw [h0]
    exact (Nat.left_modEq_add_iff.mpr (dvd_refl d)).symm
  refine ⟨k%d,Nat.mod_lt _ hd,?_⟩
  have h2 := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
  rw [Nat.cast_ofNat] at h2
  apply (h2.pow i).mul_left_cancel
  rw [mul_comm _ (u:ZMod p),h,mul_comm (2^i),mul_assoc,← pow_add]
  rw [(slope_pow ho).mpr (((Nat.mod_modEq k d).add_right i).trans he)]

theorem short_coset_bound {U : Finset ℕ} (hp : p.Prime) (ho : Odd p)
    (hU : ∀ u ∈ U, u < p ∧ u ≤ Q)
    (hc : ∀ u ∈ U, ∀ v ∈ U, ∃ i j : ℕ, (u:ZMod p)*2^i = v*2^j)
    (H : ℕ) :
    let d := orderOf (2 : ZMod p)
    H * U.offDiag.card ≤ H*d*(1+2*(2*Q^2/p)) + Q*(d+2*H*(H-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro d
  let S := U.offDiag
  have hx (a : ℕ × ℕ) (ha : a ∈ S) :
      ∃ k < d, (a.1:ZMod p) = a.2*2^k := by
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp ha
    obtain ⟨i,j,h⟩ := hc a.1 hu a.2 hv
    exact ratio_realize ho h
  choose! k hk he using hx
  let f := fun i : ℕ => (1-(2:ZMod p)^i)⁻¹
  let X := fun a => f (k a)
  have hne (a : ℕ × ℕ) (ha : a ∈ S) : 1-(2:ZMod p)^(k a) ≠ 0 := by
    intro h0
    obtain ⟨hu,hv,huv⟩ := mem_offDiag.mp ha
    have h := he a ha
    rw [← sub_eq_zero.mp h0,mul_one,ZMod.natCast_eq_natCast_iff] at h
    exact huv (h.eq_of_lt_of_lt (hU _ hu).1 (hU _ hv).1)
  have hn (a : ℕ × ℕ) (ha : a ∈ S) : X a ≠ 0 := inv_ne_zero (hne _ ha)
  have ha (a : ℕ × ℕ) (h : a ∈ S) :
      X a * a.1 + (1 - X a) * a.2 = 0 := by
    have ht : X a*(1-(2:ZMod p)^k a) = 1 := inv_mul_cancel₀ (hne _ h)
    rw [he _ h]
    linear_combination -(a.2:ZMod p) * ht
  have hm : (S.image X).card ≤ d := by
    refine (card_le_card (t:= (range d).image f) ?_).trans (card_image_le.trans (card_range d).le)
    intro x h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨k a,mem_range.mpr (hk _ ha),rfl⟩
  refine le_trans (modular_box_card (R:=(1:ZMod p)) (Q:=Q) one_ne_zero S X Prod.fst Prod.snd H hn
      (fun a h => (hU _ (mem_offDiag.mp h).1).2)
      (fun a h => (hU _ (mem_offDiag.mp h).2.1).2)
      (fun _ _ _ _ _ hu hv => Prod.ext hu hv) ?_) ?_
  swap
  · exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _))
  intro a h b h' he
  have hb := ha b h'
  rw [← he] at hb
  linear_combination ha a h - hb

#print axioms Erdos11.short_coset_bound

private theorem nonunit_compare (hp : p.Prime) (ho : Odd p) (hr : p ∣ r)
    (ht : 2*L < squareOrder p) {a b : ℕ × ℕ}
    (ha : a ∈ pairHits L p r) (hla : a.2 ≤ a.1) (hb : b ∈ pairHits L p r) (hlb : b.2 ≤ b.1) :
    (ratioIndex p a:ZMod p)*2^a.2 = (ratioIndex p b:ZMod p)*2^b.2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hw : ¬Wieferich p := by
    intro h
    have hd := nonunit_double hp ho hr ha hla
    dsimp only at hd
    rw [wieferich_prime_order_eq h] at hd
    have hi : a.1 < L := mem_range.mp (mem_product.mp (mem_filter.mp ha).1).1
    have h0 : a.1 = a.2 := by
      by_contra hne
      have := Nat.le_of_dvd (by omega : 0 < 2*(a.1-a.2)) hd
      omega
    have h1 := slope_snd ha
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hr,h0] at h1
    have hu := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
    rw [Nat.cast_ofNat] at hu
    exact (hu.pow (a.2+1)).ne_zero (by rw [pow_succ]; linear_combination h1)
  obtain ⟨δ,hδ,_,he⟩ := ordinary_expansion hp ho hw
  have eq := (nonunit_lift hp ho hr ha hla he).trans (nonunit_lift hp ho hr hb hlb he).symm
  have h := slope_cancel (p:=p) hδ (by rw [mul_sub,eq,sub_self] :
    δ * ((ratioIndex p a:ZMod (p^2))*2^a.2 - (ratioIndex p b:ZMod (p^2))*2^b.2) = 0)
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_natCast,map_natCast] at h
  exact sub_eq_zero.mp h

private theorem hit_ordered (L p r : ℕ) :
    (pairHits L p r).card ≤ 2*((pairHits L p r).filter (fun a => a.2 ≤ a.1)).card := by
  let S := (pairHits L p r).filter (fun a => a.2 ≤ a.1)
  have hd : pairHits L p r ⊆ S ∪ S.image Prod.swap := by
    intro a ha
    by_cases h : a.2 ≤ a.1
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    obtain ⟨hl,he⟩ := mem_filter.mp ha
    refine mem_union_right _ (mem_image.mpr ⟨a.swap,mem_filter.mpr ⟨?_,(le_of_not_ge h)⟩,rfl⟩)
    obtain ⟨hl,hr⟩ := mem_product.mp hl
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hr,hl⟩,?_⟩
    change 2^a.2+2^a.1 ≡ r [MOD p^2]
    rwa [add_comm]
  refine (card_le_card hd).trans ((card_union_le ..).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add_left card_image_le _

theorem pairHits_nonunit (hp : p.Prime) (ho : Odd p) (hr : p ∣ r)
    (ht : 2*L < squareOrder p) :
    let d := orderOf (2 : ZMod p)
    let Q := 2*L/d
    ∃ U : Finset ℕ, U.card ≤ Q+1 ∧
      (pairHits L p r).card ≤ 2*U.card*(Q+1) ∧
      ∀ H : ℕ, H*U.offDiag.card ≤ H*d*(1+2*(2*Q^2/p)) + Q*(d+2*H*(H-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro d Q
  let S := (pairHits L p r).filter fun a => a.2 ≤ a.1
  let U := S.image (ratioIndex p)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  have hQ : Q < p := (Nat.div_lt_iff_lt_mul hd).mpr
    (ht.trans_le (Nat.le_of_dvd (Nat.mul_pos hp.pos hd) (squareOrder_dvd_lift hp ho)))
  have hL (a) (h : a ∈ S) : a.1 < L ∧ a.2 ≤ a.1 :=
    ⟨mem_range.mp (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1,(mem_filter.mp h).2⟩
  have hm (u) (h : u ∈ U) : u < p ∧ u ≤ Q := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have hle : ratioIndex p a ≤ Q := Nat.div_le_div_right
      (Nat.mul_le_mul_left 2 ((Nat.sub_le ..).trans (hL _ ha).1.le))
    exact ⟨hle.trans_lt hQ,hle⟩
  have hc (a) (ha : a ∈ S) (b) (hb : b ∈ S) :=
    nonunit_compare hp ho hr ht (mem_filter.mp ha).1 (hL _ ha).2
      (mem_filter.mp hb).1 (hL _ hb).2
  have hu : U ⊆ range (Q+1) := fun u h => mem_range.mpr (Nat.lt_succ_of_le (hm u h).2)
  refine ⟨U,(card_le_card hu).trans (card_range _).le,?_,short_coset_bound hp ho hm ?_⟩
  · have hi : S.card ≤ (U ×ˢ range (Q+1)).card := by
      refine card_le_card_of_injOn (fun a => (ratioIndex p a,a.2/d)) ?_ ?_
      · intro a ha
        have hl := hL _ ha
        exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (by omega : a.2 ≤ 2*L)))⟩
      intro a ha b hb he
      have hv := (Prod.mk.inj he).1
      have hq := (Prod.mk.inj he).2
      have hh (z) (hz : z ∈ S) : d*ratioIndex p z = 2*(z.1-z.2) :=
        Nat.mul_div_cancel' (nonunit_double hp ho hr (mem_filter.mp hz).1 (hL _ hz).2)
      have hf := hh a ha
      have hg := hh b hb
      have hla := hL _ ha
      have hlb := hL _ hb
      have h₁ : a.1 ≠ a.2 := by
        intro h
        have hy := slope_snd (mem_filter.mp ha).1
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr hr,h] at hy
        have hu := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
        rw [Nat.cast_ofNat] at hu
        exact (hu.pow (a.2+1)).ne_zero (by rw [pow_succ]; linear_combination hy)
      have h₂ : (ratioIndex p a : ZMod p) ≠ 0 := by
        rw [ne_eq,ZMod.natCast_eq_zero_iff]
        intro h
        have hn : ratioIndex p a ≠ 0 := by
          intro hz
          rw [hz,mul_zero] at hf
          omega
        exact (hm _ (mem_image_of_mem (ratioIndex p) ha)).1.not_ge
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      have hpow := hc a ha b hb
      rw [← hv] at hpow
      have hr' : a.2 % d = b.2 % d := (slope_pow ho).mp (mul_left_cancel₀ h₂ hpow)
      have hx := Nat.mod_add_div a.2 d
      rw [hr',hq,Nat.mod_add_div] at hx
      rw [hv] at hf
      exact Prod.ext (by omega) hx.symm
    rw [card_product,card_range] at hi
    rw [mul_assoc]
    exact (hit_ordered ..).trans (Nat.mul_le_mul_left _ hi)
  intro u uh v vh
  obtain ⟨a,ha,rfl⟩ := mem_image.mp uh
  obtain ⟨b,hb,rfl⟩ := mem_image.mp vh
  exact ⟨a.2,b.2,hc _ ha _ hb⟩

#print axioms Erdos11.pairHits_nonunit

end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11

private theorem scale_order {d m s p : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hl : d ≤ 2*m^3) (hd : d^2*s ≤ 16*m^6) (hu : 2*m^2*s ≤ d) (hp : 8*m^4 ≤ p*s^2) :
    ∃ h : ℕ, 0 < h ∧ h^3 ≤ d ∧ h*d ≤ p ∧ d ≤ 4*h*(m^2*s) := by
  let h := d/(2*m^2*s)
  have hb : h*(2*m^2*s) ≤ d := Nat.div_mul_le_self _ _
  have hpos : 0 < h := Nat.div_pos hu (by positivity)
  have hm' : h ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*m^2)
    calc
      _ ≤ h*(2*m^2*s) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hs)
      _ ≤ 2*m^3 := hb.trans hl
      _ = m*(2*m^2) := by ring
  refine ⟨h,hpos,?_,?_,?_⟩
  · rw [pow_succ']
    have h1 : m^2 ≤ 2*m^2*s := (le_trans (by omega : m^2 ≤ 2*m^2)
      (Nat.le_mul_of_pos_right _ hs))
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm' 2).trans h1)).trans hb
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*m^2*s^2)
    calc
      _ = h*(2*m^2*s)*(d*s) := by ring
      _ ≤ d*(d*s) := Nat.mul_le_mul_right _ hb
      _ = d^2*s := by ring
      _ ≤ 16*m^6 := hd
      _ = 2*m^2*(8*m^4) := by ring
      _ ≤ 2*m^2*(p*s^2) := Nat.mul_le_mul_left _ hp
      _ = p*(2*m^2*s^2) := by ring

  · have hlt := Nat.mod_lt d (by positivity : 0 < 2*m^2*s)
    have he : d % (2*m^2*s) + h*(2*m^2*s) = d := Nat.mod_add_div' _ _
    rw [show 4*h*(m^2*s) = 2*(h*(2*m^2*s)) by ring]
    have hh := Nat.le_mul_of_pos_left (2*m^2*s) hpos
    omega

private theorem lift_error {m s p M Q d N : ℕ}
    (hp : 8*m^3 < p) (hd : 0 < d) (hs : m^2 ≤ d*s^2) (hm : M ≤ d) (hq : Q*d ≤ m^3)
    (h : N + 2*Q ≤ M*(1+2*(2*Q^2/p)) + Nat.sqrt ((8*M+4)*Q^2)) :
    N ≤ M+4*m^2*s := by
  have ha : M*2*(2*Q^2/p) ≤ Q := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p)
    calc
      _ = M*2*(2*Q^2/p*p) := by ring
      _ ≤ M*2*(2*Q^2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = Q*(4*(Q*M)) := by ring
      _ ≤ Q*p := Nat.mul_le_mul_left _ (by have := (Nat.mul_le_mul_left Q hm).trans hq; omega)

  have hr : Nat.sqrt ((8*M+4)*Q^2) ≤ 4*m^2*s := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    refine (Nat.sqrt_le' _).trans ?_
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ ≤ 16*d*Q^2*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 16*(Q*d)^2 := by ring
      _ ≤ 16*(m^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2)
      _ = 16*m^4*m^2 := by ring
      _ ≤ 16*m^4*(d*s^2) := Nat.mul_le_mul_left _ hs
      _ = (4*m^2*s)^2*d := by ring
  rw [mul_add,mul_one,← mul_assoc] at h
  omega

private theorem grid_error {m s d N : ℕ} (hs : 2 ≤ s) (hd : 16*m^6 ≤ d^2*s)
    (hg : N^3*d^4 ≤ 5184000*m^18) (hm : 0 < m) :
    N ≤ 26*m^2*s := by
  have hd' : 0 < d := Nat.pos_of_ne_zero fun e => by
    rw [e,zero_pow (by decide),zero_mul] at hd
    exact (by positivity : 0 < 16*m^6).not_ge hd
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < d^4)
  refine hg.trans ?_
  calc
    _ ≤ 26^3*m^6*(16*m^6)^2*2 := by
      rw [show 26^3*m^6*(16*m^6)^2*2 = 8998912*m^18 by ring]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ 26^3*m^6*(d^2*s)^2*s := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) hs
    _ = (26*m^2*s)^3*d^4 := by ring

theorem pairHits_short_linear {p L : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : L ≤ squareOrder p) (r : ℕ) : (pairHits L p r).card ≤ L := by
  apply le_trans _ (card_range L).le
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · exact fun z hz => (mem_product.mp (mem_filter.mp hz).1).1
  intro z hz w hw he
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  change z.1 = w.1 at he
  rw [he] at hz'
  have e : z.2 ≡ w.2 [MOD squareOrder p] := (pow_two_modEq_iff hp ho _ _).mp
    (Nat.ModEq.add_left_cancel' _ (hz'.trans hw'.symm))
  exact Prod.ext he (e.eq_of_lt_of_lt
    ((mem_range.mp (mem_product.mp hz).2).trans_le ht)
    ((mem_range.mp (mem_product.mp hw).2).trans_le ht))

private theorem pairHits_grid_order {p m r : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : ¬ p ∣ r) (hl : orderOf (2 : ZMod p) ≤ 2*m^3) :
    (pairHits (m^3) p r).card^3 * (orderOf (2 : ZMod p))^4 ≤ 5184000*m^18 := by
  let d := orderOf (2 : ZMod p)
  have hd : 2 ≤ d := by
    have hp' : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho)
      (Nat.sub_pos_of_lt hp.one_lt)
    by_contra! hh
    have h1 : d = 1 := by omega
    have ha := (order_dvd_mersenne p 1).mp (dvd_of_eq h1)
    exact hp.not_dvd_one (by simpa using ha)
  let t := d/2
  have h1 : 0 < t := by omega
  have h2 : t ≤ m^3 := by omega
  have h3 : 2*t ≤ d := by omega
  have h4 : d ≤ 3*t := by dsimp [t]; omega
  have h5 := pairHits_cube_periodic_of_not_dvd hp ho h1 h2 h3 hr
  calc
    _ ≤ (pairHits (m^3) p r).card^3 * (3*t)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 4)
    _ = 81*((pairHits (m^3) p r).card^3*t^4) := by ring
    _ ≤ 81*(64000*(m^3)^6) := Nat.mul_le_mul_left _ h5
    _ ≤ _ := by rw [← mul_assoc,← pow_mul]; exact Nat.mul_le_mul_right _ (by decide)

theorem pairHits_high_order {p m r s : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : ¬ p ∣ r) (hm : 0 < m) (hs : 0 < s)
    (ht : 2*m^3 < squareOrder p) (hp' : 8*m^3 < p) (hsp : 8*m^4 ≤ p*s^2)
    (hsd : m^2 ≤ orderOf (2 : ZMod p)*s^2) :
    (pairHits (m^3) p r).card ≤ 26*m^2*s := by
  let d := orderOf (2 : ZMod p)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho)
    (Nat.sub_pos_of_lt hp.one_lt)
  by_cases hlarge : 2*m^3 ≤ d
  · apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    refine (pairHits_cube_half_order hp hlarge r).trans ?_
    calc
      _ ≤ 26^3*(m^3)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = (26*m^2)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hs) _
  have hl := lt_of_not_ge hlarge
  by_cases hg : 16*m^6 ≤ d^2*s
  · have hs' : 2 ≤ s := by
      by_contra! h
      rw [show s = 1 by omega,mul_one] at hg
      have hlt := Nat.pow_le_pow_left hl.le 2
      rw [show (2*m^3)^2 = 4*m^6 by ring] at hlt
      have := pow_pos hm 6
      omega
    exact grid_error hs' hg (pairHits_grid_order hp ho hr hl.le) hm
  have hw : ¬Wieferich p := fun hw => (hl.trans ht).ne (wieferich_prime_order_eq hw)
  let M := (pairHitResidues (m^3) p r).card
  have hm' : M ≤ d := pairHitResidues_le_order hp ho _ _
  have hM : M ≤ 12*m^2*s := by
    by_cases hu : 2*m^2*s ≤ d
    · obtain ⟨h,hh,he,hu',hb⟩ := scale_order hm hs hl.le (le_of_not_ge hg) hu hsp
      apply Nat.le_of_mul_le_mul_right _ hh
      calc
        _ ≤ 3*d := pairHitResidues_stepanov hp hr hh he hu' _
        _ ≤ 3*(4*h*(m^2*s)) := Nat.mul_le_mul_left _ hb
        _ = _ := by ring
    · rw [mul_assoc 12]; rw [mul_assoc 2] at hu; omega

  let Q := (m^3-1)/d
  have hQ : Q*d ≤ m^3 := (Nat.div_mul_le_self _ d).trans (Nat.sub_le ..)
  have hN := pairHits_lift_sqrt (Q:=Q) (L:=m^3) (M:=M) hp ho hw hr le_rfl le_rfl
  have hm'' := lift_error hp' hd hsd hm' hQ hN
  exact hm''.trans (by
    rw [mul_assoc 4, mul_assoc 26]
    rw [mul_assoc 12] at hM
    omega)

#print axioms Erdos11.pairHits_short_linear
#print axioms Erdos11.pairHits_high_order

end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11

variable {p d x Q r t : ℕ}

private theorem pow_div (hx : 0 < x) {a b c : ℕ} (h : x^a ≤ d)
    (he : a+b = c) : t*x^c/d ≤ t*x^b := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h
  apply (Nat.div_le_iff_le_mul hd).mpr
  rw [← he,pow_add]
  refine (le_trans (b:=t*x^b*d) ?_ ?_)
  · rw [mul_comm (x^a),mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
  omega

private theorem span_term (hx : 0 < x) (hp : x^58 ≤ p) (hq : Q ≤ 2*x^31) :
    1+2*(2*Q^2/p) ≤ 17*x^4 := by
  have h1 : 2*Q^2 ≤ 8*x^62 :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq 2)).trans_eq (by ring)
  have h2 := (Nat.div_le_div_right (c:=p) h1).trans (pow_div hx hp (by decide : 58+4=62))
  have h3 : 0 < x^4 := by positivity
  omega

private theorem box_nonunit (hx : 0 < x) (hp : x^58 ≤ p) (hd : d ≤ x^32)
    (hq : Q ≤ 2*x^31) {U : Finset ℕ} (hc : U.card ≤ Q+1)
    (h : ∀ H : ℕ, H*U.offDiag.card ≤ H*d*(1+2*(2*Q^2/p)) + Q*(d+2*H*(H-1))) :
    U.card ≤ 6*x^24 := by
  have h₁ : x^16*d*(1+2*(2*Q^2/p)) ≤ 17*x^52 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (span_term hx hp hq)).trans_eq (by ring)
  have h₂ : Q*(d+2*x^16*(x^16-1)) ≤ 6*x^63 :=
    (Nat.mul_le_mul hq (Nat.add_le_add hd (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))).trans_eq
      (by ring)
  have h₃ : x^16*U.offDiag.card ≤ x^16*(23*x^47) := by
    refine (h _).trans ((Nat.add_le_add h₁ h₂).trans ?_)
    have hle : x^52 ≤ x^63 := Nat.pow_le_pow_right hx (by decide)
    rw [show x^16*(23*x^47) = 23*x^63 by ring]
    omega
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (by positivity)
  rw [offDiag_card] at h₄
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [show (6*x^24)^2 = 36*x^48 by ring,sq]
  have h31 : x^31 ≤ x^48 := Nat.pow_le_pow_right hx (by decide)
  have h47 : x^47 ≤ x^48 := Nat.pow_le_pow_right hx (by decide)
  have : 0 < x^48 := by positivity
  omega

private theorem hits_nonunit_power (hx : 0 < x) (hp : p.Prime) (ho : Odd p)
    (ht : 2*x^60 < squareOrder p) (hp' : x^58 ≤ p) (hd : x^29 ≤ orderOf (2 : ZMod p))
    (hr : p ∣ r) : (pairHits (x^60) p r).card ≤ 36*x^58 := by
  let d := orderOf (2 : ZMod p)
  let Q := 2*x^60/d
  obtain ⟨U,hc,h₀,hu⟩ := pairHits_nonunit hp ho hr ht
  refine h₀.trans ?_
  rcases le_total (x^31) d with he|he
  · have hq : Q ≤ 2*x^29 := pow_div hx he (by decide)
    have h' : Q+1 ≤ 3*x^29 := by
      have : 0 < x^29 := by positivity
      omega
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hc.trans h')) h').trans ?_
    rw [show 2*(3*x^29)*(3*x^29) = 18*x^58 by ring]
    omega
  have hq : Q ≤ 2*x^31 := pow_div hx hd (by decide)
  have h' : Q+1 ≤ 3*x^31 := by
    have : 0 < x^31 := by positivity
    omega
  have hcard := box_nonunit hx hp' (he.trans (Nat.pow_le_pow_right hx (by decide))) hq hc hu
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcard) h').trans ?_
  rw [show 2*(6*x^24)*(3*x^31) = 36*x^55 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))

set_option exponentiation.threshold 512 in
private theorem hits_unit_power (hx : 0 < x) (hp : p.Prime) (ho : Odd p)
    (ht : 2*x^60 < squareOrder p) (hp' : x^58 ≤ p) (hd : x^29 ≤ orderOf (2 : ZMod p))
    (hr : ¬p ∣ r) : (pairHits (x^60) p r).card ≤ 42*x^56 := by
  let d := orderOf (2 : ZMod p)
  let Q := (x^60-1)/d
  rcases le_total (2*x^50) d with h|h
  · have hs := pairHits_cube_periodic_of_not_dvd hp ho
      (by positivity : 0 < x^50) (Nat.pow_le_pow_right hx (by decide)) h hr (L:=x^60)
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (x^50)^4)
    refine hs.trans ?_
    rw [show ((42*x^56)^3)*(x^50)^4 = 74088*x^368 by ring,←pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hx (by decide))
  have hq : Q ≤ 2*x^31 := (Nat.div_le_div_right (show x^60-1 ≤ 2*x^60 by omega)).trans
    (pow_div hx hd (by decide))
  have hw : ¬Wieferich p := by
    intro hw
    rw [← wieferich_prime_order_eq hw] at ht
    exact ht.not_ge (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))))
  have h0 := pairHits_lift_slope_le hp ho hw hr ((pairHitResidues_le_order hp ho (x^60) r).trans h)
    (le_refl Q) (x^25)
  have h1 : x^25*(2*x^50)*(1+2*(2*Q^2/p)) ≤ 34*x^79 :=
    (Nat.mul_le_mul_left _ (span_term hx hp' hq)).trans_eq (by ring)
  have h2 : Q*(2*x^50 + 2*x^25*(x^25-1)) ≤ 8*x^81 :=
    (Nat.mul_le_mul hq (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)).trans_eq
      (by ring)
  have hle : x^79 ≤ x^81 := Nat.pow_le_pow_right hx (by decide)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < x^25)
  refine h0.trans ((Nat.add_le_add h1 h2).trans ?_)
  rw [show x^25*(42*x^56) = 42*x^81 by ring]
  omega

theorem pairHits_power_saving (hx : 0 < x) (hp : p.Prime) (ho : Odd p)
    (ht : 2*x^60 < squareOrder p) (hp' : x^58 ≤ p) (hd : x^29 ≤ orderOf (2 : ZMod p))
    (r : ℕ) : (pairHits (x^60) p r).card ≤ 42*x^58 := by
  by_cases hr : p ∣ r
  · exact (hits_nonunit_power hx hp ho ht hp' hd hr).trans (Nat.mul_le_mul_right _ (by decide))
  exact (hits_unit_power hx hp ho ht hp' hd hr).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide)))

#print axioms Erdos11.pairHits_power_saving

end Erdos11
end
