module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

private theorem gcd_grid_reindex (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      ∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M,
        (↑(M / max i j) : ℝ) * (1 / i * (1 / j)) := by
  let S := Icc 1 M ×ˢ Icc 1 M
  let T := S.sigma (fun p ↦ Icc 1 (M / max p.1 p.2))
  let f : ℕ × ℕ → (Σ _ : ℕ × ℕ, ℕ) := fun p ↦
    let d := p.1.gcd p.2
    ⟨(p.1 / d, p.2 / d), d⟩
  let g : (Σ _ : ℕ × ℕ, ℕ) → ℕ × ℕ := fun q ↦ (q.2 * q.1.1, q.2 * q.1.2)
  let w : (Σ _ : ℕ × ℕ, ℕ) → ℝ := fun q ↦ 1 / q.1.1 * (1 / q.1.2)
  have left : Function.LeftInverse g f := by
    rintro ⟨m,n⟩
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n))
  have sub : S.image f ⊆ T := by
    intro q hq
    obtain ⟨⟨m,n⟩, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hm, hn⟩ := mem_product.mp hp
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    have hd := Nat.gcd_pos_of_pos_left n hm₁
    have hi := Nat.div_pos (Nat.gcd_le_left n hm₁) hd
    have hj := Nat.div_pos (Nat.gcd_le_right m hn₁) hd
    refine mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.div_le_self _ _).trans hm₂⟩,
      mem_Icc.mpr ⟨hj, (Nat.div_le_self _ _).trans hn₂⟩⟩,
      mem_Icc.mpr ⟨hd, (Nat.le_div_iff_mul_le (lt_max_of_lt_left hi)).mpr ?_⟩⟩
    change m.gcd n * max (m / m.gcd n) (n / m.gcd n) ≤ M
    rw [← Nat.mul_max_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left m n),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
    exact max_le hm₂ hn₂
  calc
    _ = ∑ q ∈ S.image f, w q := by
      rw [sum_image left.injective.injOn, ← sum_product']
      refine sum_congr rfl ?_
      rintro ⟨m,n⟩ hp
      have hm := (mem_Icc.mp (mem_product.mp hp).1).1
      have hd : 0 < (m.gcd n : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left n hm)
      have hi : ((m / m.gcd n : ℕ) : ℝ) = m / (m.gcd n : ℝ) := by
        rw [eq_div_iff hd.ne']
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
      have hj : ((n / m.gcd n : ℕ) : ℝ) = n / (m.gcd n : ℝ) := by
        rw [eq_div_iff hd.ne']
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
      simp only [w, f, hi, hj, one_div, inv_div, div_mul_div_comm, sq]
    _ ≤ ∑ q ∈ T, w q := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold w; positivity)
    _ = _ := by
      unfold T S
      rw [sum_sigma, sum_product]
      simp only [w, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

theorem gcd_grid_le_harmonic (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      (M : ℝ) * (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^2 := by
  refine (gcd_grid_reindex M).trans ?_
  rw [sq, sum_mul, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by positivity)

theorem grid_harmonic_le_log (M : ℕ) :
    (∑ i ∈ Icc 1 M, (1 : ℝ) / i) ≤ 1 + Real.log M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos M)]
    by_cases hM : M = 0
    · simp [hM]
    have hm : 0 < (M : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) / (M + 1) by positivity)
    rw [Real.log_div hm.ne' (by positivity)] at h
    have he : (M : ℝ) / (M + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by
      field_simp
      ring
    rw [he] at h
    push_cast
    linarith only [ih, h]

theorem gcd_grid_le_log (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      (M : ℝ) * (1 + Real.log M)^2 :=
  (gcd_grid_le_harmonic M).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (grid_harmonic_le_log M) 2)
    (Nat.cast_nonneg _))

private def gridTerm (i j : ℕ) : ℝ :=
  1 / (max i j : ℕ) * (1 / i * (1 / j))

private theorem gridTerm_step (M : ℕ) :
    (∑ i ∈ Icc 1 (M+1), ∑ j ∈ Icc 1 (M+1), gridTerm i j) =
      (∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M, gridTerm i j) +
      (2 * (∑ i ∈ Icc 1 M, (1 : ℝ) / i) / ((M : ℝ) + 1)^2 +
        1 / ((M : ℝ) + 1)^3) := by
  have col : (∑ i ∈ Icc 1 M, gridTerm i (M+1)) =
      (∑ i ∈ Icc 1 M, (1 : ℝ) / i) * (1 / ((M : ℝ) + 1)^2) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [gridTerm, max_eq_right ((mem_Icc.mp hi).2.trans (Nat.le_succ M))]
    push_cast
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have swap (i : ℕ) : gridTerm (M+1) i = gridTerm i (M+1) := by
    rw [gridTerm, gridTerm, max_comm, mul_comm (1 / (↑(M+1) : ℝ)) (1 / i)]
  simp_rw [sum_Icc_succ_top (Nat.succ_pos M)]
  rw [sum_add_distrib, col, sum_congr rfl (fun i _ ↦ swap i), col, gridTerm, max_self,
    Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private theorem gridTerm_tail_step (x H : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ H) :
    (2 * H / (x+1)^2 + 1 / (x+1)^3) + 6 * (H + 1 / (x+1) + 1) / (3*(x+1)+1) ≤
      6 * (H + 1) / (3*x+1) := by
  field_simp
  linarith only [show 0 ≤ 2*H*(x+1)*(3*x+5) + 3*x^2 + 9*x + 8 by positivity]

private theorem gridTerm_with_tail (M : ℕ) (hm : 1 ≤ M) :
    (∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M, gridTerm i j) +
      6 * ((∑ i ∈ Icc 1 M, (1 : ℝ) / i) + 1) / (3*M+1) ≤ 4 := by
  induction M, hm using Nat.le_induction with
  | base => norm_num [gridTerm]
  | succ M _ ih =>
    rw [gridTerm_step, sum_Icc_succ_top (Nat.succ_pos M), Nat.cast_add, Nat.cast_one, add_assoc]
    exact (add_le_add_right (gridTerm_tail_step M _ (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ ↦ by positivity)) _).trans ih

theorem gcd_grid_le_four_mul (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      4 * (M : ℝ) := by
  by_cases hm : M = 0
  · simp [hm]
  have h := gridTerm_with_tail M (Nat.one_le_iff_ne_zero.mpr hm)
  refine (gcd_grid_reindex M).trans ?_
  calc
    _ ≤ (M : ℝ) * (∑ i ∈ Icc 1 M, ∑ j ∈ Icc 1 M, gridTerm i j) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      rw [gridTerm, ← mul_assoc (M : ℝ), mul_one_div (M : ℝ)]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
    _ ≤ 4 * (M : ℝ) := by
      rw [mul_comm 4]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (Nat.cast_nonneg _)
      have hs : 0 ≤ ∑ i ∈ Icc 1 M, (1 : ℝ) / i := sum_nonneg fun _ _ ↦ by positivity
      exact le_add_of_nonneg_right (by positivity)

end Erdos11
end

#print axioms Erdos11.gcd_grid_le_harmonic
#print axioms Erdos11.grid_harmonic_le_log
#print axioms Erdos11.gcd_grid_le_log
#print axioms Erdos11.gcd_grid_le_four_mul
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {m n L : ℕ}

def residuePair (h : m ∣ L) (p : ZMod L × ZMod L) : ZMod m × ZMod m :=
  (ZMod.castHom h (ZMod m) p.1, ZMod.castHom h (ZMod m) p.2)

def residuePairMean [NeZero m] (F : ZMod m × ZMod m → ℝ) : ℝ :=
  (∑ p, F p) / (m : ℝ)^2

theorem residuePair_comp (hm : m ∣ n) (hn : n ∣ L) (p : ZMod L × ZMod L) :
    residuePair hm (residuePair hn p) = residuePair (hm.trans hn) p :=
  Prod.ext (DFunLike.congr_fun (ZMod.castHom_comp hm hn) p.1)
    (DFunLike.congr_fun (ZMod.castHom_comp hm hn) p.2)

theorem residuePairMean_reduce [NeZero m] [NeZero L] (h : m ∣ L)
    (F : ZMod m × ZMod m → ℝ) :
    residuePairMean (fun p ↦ F (residuePair h p)) = residuePairMean F := by
  have hshift (q : ZMod m × ZMod m) :
      (∑ p, F (residuePair h p + q)) = ∑ p, F (residuePair h p) := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective h q.1
    obtain ⟨y,hy⟩ := ZMod.castHom_surjective h q.2
    refine Fintype.sum_equiv (Equiv.addRight (x,y)) _ _ fun p ↦ ?_
    simp only [Equiv.coe_addRight, residuePair, Prod.fst_add, Prod.snd_add, map_add, hx, hy]
    rfl
  have hsum (p : ZMod L × ZMod L) :
      (∑ q, F (residuePair h p + q)) = ∑ q, F q :=
    Equiv.sum_comp (Equiv.addLeft (residuePair h p)) F
  unfold residuePairMean
  apply (div_eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L)))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne m)))).mpr
  calc
    _ = ∑ q, ∑ p, F (residuePair h p + q) := by
      simp only [hshift, sum_const, card_univ, Fintype.card_prod, ZMod.card,
        nsmul_eq_mul, Nat.cast_mul, sq]
      rw [mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp only [hsum, sum_const, card_univ, Fintype.card_prod, ZMod.card,
        nsmul_eq_mul, Nat.cast_mul, sq]
      rw [mul_comm]

private theorem cast_eq_dvd [NeZero L] (h : m ∣ L) (x y : ZMod L) :
    ZMod.castHom h (ZMod m) x = ZMod.castHom h (ZMod m) y ↔ m ∣ (x-y).val := by
  rw [← sub_eq_zero, ← map_sub, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.natCast_eq_zero_iff]

private theorem eq_of_dvd [NeZero L] {x y : ZMod L} (h : L ∣ (x-y).val) : x = y := by
  rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, sub_eq_zero] at h

private theorem mean_le_of_injective [NeZero L] {α : Type*} [Fintype α]
    (e : ZMod L × ZMod L → α) (he : Function.Injective e)
    (F : α → ℝ) (hF : ∀ a, 0 ≤ F a) :
    residuePairMean (fun p ↦ F (e p)) ≤ (∑ a, F a) / (L : ℝ)^2 := by
  classical
  unfold residuePairMean
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← sum_image he.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ ↦ hF a)

private theorem residuePair_joint [NeZero (m.lcm n)] (ha : m ∣ m.lcm n) (hb : n ∣ m.lcm n) :
    Function.Injective (fun p ↦ (residuePair ha p, residuePair hb p)) := by
  intro p q hpq
  have h₁ : residuePair ha p = residuePair ha q := congrArg Prod.fst hpq
  have h₂ : residuePair hb p = residuePair hb q := congrArg Prod.snd hpq
  exact Prod.ext
    (eq_of_dvd (Nat.lcm_dvd ((cast_eq_dvd ha _ _).mp (congrArg Prod.fst h₁))
      ((cast_eq_dvd hb _ _).mp (congrArg Prod.fst h₂))))
    (eq_of_dvd (Nat.lcm_dvd ((cast_eq_dvd ha _ _).mp (congrArg Prod.snd h₁))
      ((cast_eq_dvd hb _ _).mp (congrArg Prod.snd h₂))))

theorem residuePairMean_point [NeZero L] (hm : m ∣ L) (hn : n ∣ L)
    (q : ZMod L × ZMod L) :
    residuePairMean (fun p ↦
      if residuePair hm p = residuePair hm q ∧ residuePair hn p = residuePair hn q
        then 1 else 0) = 1 / (m.lcm n : ℝ)^2 := by
  have hd : m.lcm n ∣ L := Nat.lcm_dvd hm hn
  have : NeZero (m.lcm n) :=
    ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  have ha := Nat.dvd_lcm_left m n
  have hb := Nat.dvd_lcm_right m n
  have he (p : ZMod L × ZMod L) :
      residuePair hm p = residuePair hm q ∧ residuePair hn p = residuePair hn q ↔
        residuePair hd p = residuePair hd q := by
    simp only [← residuePair_comp ha hd, ← residuePair_comp hb hd]
    exact ⟨fun h ↦ residuePair_joint ha hb (Prod.ext h.1 h.2), fun h ↦ by rw [h]; simp⟩
  simp_rw [he]
  rw [residuePairMean_reduce hd (fun p ↦ if p = residuePair hd q then 1 else 0)]
  simp [residuePairMean]

theorem residuePairMean_overlap [NeZero m] [NeZero n] [NeZero L]
    (hm : m ∣ L) (hn : n ∣ L) (F : ZMod m × ZMod m → ℝ) (G : ZMod n × ZMod n → ℝ)
    (hF : ∀ p, 0 ≤ F p) (hG : ∀ q, 0 ≤ G q) :
    residuePairMean (fun p ↦ F (residuePair hm p) * G (residuePair hn p)) ≤
      (m.gcd n : ℝ)^2 * residuePairMean F * residuePairMean G := by
  let d := m.lcm n
  have hd : d ∣ L := Nat.lcm_dvd hm hn
  have : NeZero d := ⟨Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have ha : m ∣ d := Nat.dvd_lcm_left m n
  have hb : n ∣ d := Nat.dvd_lcm_right m n
  let e (p : ZMod d × ZMod d) := (residuePair ha p, residuePair hb p)
  have he : Function.Injective e := residuePair_joint ha hb
  calc
    _ = residuePairMean (fun p ↦ F (residuePair ha p) * G (residuePair hb p)) := by
      simpa only [residuePair_comp] using residuePairMean_reduce hd
        (fun p ↦ F (residuePair ha p) * G (residuePair hb p))
    _ ≤ ((∑ p, F p) * ∑ q, G q) / (d : ℝ)^2 := by
      have h := mean_le_of_injective e he (fun z ↦ F z.1 * G z.2)
        (fun z ↦ mul_nonneg (hF z.1) (hG z.2))
      rwa [Fintype.sum_prod_type, ← sum_mul_sum] at h
    _ = _ := by
      have hmul : (m.gcd n : ℝ) * d = (m : ℝ) * n := by exact_mod_cast Nat.gcd_mul_lcm m n
      have hg : (m.gcd n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
      unfold residuePairMean
      rw [mul_assoc, div_mul_div_comm, ← mul_pow, ← hmul, mul_pow, ← mul_div_assoc,
        mul_div_mul_left _ _ (pow_ne_zero 2 hg)]

theorem residuePairMean_prod [NeZero L] {ι : Type*} [Fintype ι]
    (r : ι → ℕ) [∀ i, NeZero (r i)] (h : ∀ i, r i ∣ L)
    (F : ∀ i, ZMod (r i) × ZMod (r i) → ℝ) (hF : ∀ i p, 0 ≤ F i p) :
    residuePairMean (fun p ↦ ∏ i, F i (residuePair (h i) p)) ≤
      ((∏ i, (r i : ℝ)) / (↑(univ.lcm r) : ℝ))^2 * ∏ i, residuePairMean (F i) := by
  classical
  let d := univ.lcm r
  have hd : d ∣ L := Finset.lcm_dvd fun i _ ↦ h i
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  have hr (i) : r i ∣ d := Finset.dvd_lcm (mem_univ i)
  let e (p : ZMod d × ZMod d) (i : ι) := residuePair (hr i) p
  have he : Function.Injective e := by
    intro p q hpq
    exact Prod.ext
      (eq_of_dvd (Finset.lcm_dvd fun i _ ↦
        (cast_eq_dvd (hr i) _ _).mp (congrArg Prod.fst (congrFun hpq i))))
      (eq_of_dvd (Finset.lcm_dvd fun i _ ↦
        (cast_eq_dvd (hr i) _ _).mp (congrArg Prod.snd (congrFun hpq i))))
  calc
    _ = residuePairMean (fun p ↦ ∏ i, F i (residuePair (hr i) p)) := by
      simpa only [residuePair_comp] using residuePairMean_reduce hd
        (fun p ↦ ∏ i, F i (residuePair (hr i) p))
    _ ≤ (∏ i, ∑ p, F i p) / (d : ℝ)^2 := by
      rw [Fintype.prod_sum]
      exact mean_le_of_injective e he (fun z ↦ ∏ i, F i (z i))
        (fun z ↦ prod_nonneg fun i _ ↦ hF i (z i))
    _ = _ := by
      have hP : (∏ i, (r i : ℝ)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (r i))
      simp only [residuePairMean, prod_div_distrib, prod_pow]
      rw [div_pow, div_mul_div_comm, mul_comm ((∏ i, (r i : ℝ)) ^ 2),
        mul_div_mul_right _ _ (pow_ne_zero 2 hP)]

def residueRectangle (A B : Finset (ZMod m)) (p : ZMod m × ZMod m) : ℝ :=
  if p.1 ∈ A ∧ p.2 ∈ B then 1 else 0

theorem residuePairMean_rectangle [NeZero m] (A B : Finset (ZMod m)) :
    residuePairMean (residueRectangle A B) = (A.card : ℝ) * B.card / (m : ℝ)^2 := by
  have he : univ.filter (fun p : ZMod m × ZMod m ↦ p.1 ∈ A ∧ p.2 ∈ B) = A ×ˢ B := by
    ext p
    simp
  simp [residuePairMean, residueRectangle, he]

theorem residueRectangle_overlap [NeZero m] [NeZero n] [NeZero L]
    (hm : m ∣ L) (hn : n ∣ L) (A B : Finset (ZMod m)) (C D : Finset (ZMod n)) :
    residuePairMean (fun p ↦
      residueRectangle A B (residuePair hm p) * residueRectangle C D (residuePair hn p)) ≤
      (m.gcd n : ℝ)^2 * ((A.card : ℝ) * B.card / (m : ℝ)^2) *
        ((C.card : ℝ) * D.card / (n : ℝ)^2) := by
  simpa only [residuePairMean_rectangle] using
    residuePairMean_overlap hm hn (residueRectangle A B) (residueRectangle C D)
      (by intro p; unfold residueRectangle; split <;> simp)
      (by intro p; unfold residueRectangle; split <;> simp)

def residueGraph (f : ZMod m → ZMod m) (p : ZMod m × ZMod m) : ℝ :=
  if p.2 = f p.1 then 1 else 0

theorem residuePairMean_graph [NeZero m] (f : ZMod m → ZMod m) :
    residuePairMean (residueGraph f) = 1 / (m : ℝ) := by
  rw [residuePairMean, Fintype.sum_prod_type]
  simp [residueGraph, sq, ZMod.card]

theorem residueGraph_overlap [NeZero m] [NeZero n] [NeZero L]
    (hm : m ∣ L) (hn : n ∣ L) (f : ZMod m → ZMod m) (g : ZMod n → ZMod n) :
    residuePairMean (fun p ↦
      residueGraph f (residuePair hm p) * residueGraph g (residuePair hn p)) ≤
      (m.gcd n : ℝ)^2 / ((m : ℝ) * n) := by
  have h := residuePairMean_overlap hm hn (residueGraph f) (residueGraph g)
    (by intro p; unfold residueGraph; split <;> simp)
    (by intro p; unfold residueGraph; split <;> simp)
  rwa [residuePairMean_graph, residuePairMean_graph, mul_assoc, div_mul_div_comm,
    one_mul, ← mul_div_assoc, mul_one] at h

end Erdos11
end

#print axioms Erdos11.residuePair_comp
#print axioms Erdos11.residuePairMean_reduce
#print axioms Erdos11.residuePairMean_point
#print axioms Erdos11.residuePairMean_overlap
#print axioms Erdos11.residuePairMean_prod
#print axioms Erdos11.residuePairMean_rectangle
#print axioms Erdos11.residueRectangle_overlap
#print axioms Erdos11.residuePairMean_graph
#print axioms Erdos11.residueGraph_overlap
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {L : ℕ}

def residueSum (s : Finset ℕ) (F : ∀ m, ZMod m × ZMod m → ℝ) (p : ZMod L × ZMod L) : ℝ :=
  ∑ m ∈ s, F m (p.1.val, p.2.val)

private theorem residueSum_square [NeZero L] (s : Finset ℕ)
    (F : ∀ m, ZMod m × ZMod m → ℝ) :
    residuePairMean (m := L) (fun p ↦ residueSum s F p ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, residuePairMean (m := L)
        (fun p ↦ F m (p.1.val, p.2.val) * F n (p.1.val, p.2.val)) := by
  simp only [residuePairMean, residueSum, sq, sum_mul_sum, ← sum_div]
  rw [sum_comm]
  exact congrArg (· / ((L : ℝ) * L)) (sum_congr rfl fun _ _ ↦ sum_comm)

theorem residueSum_secondMoment_grid [NeZero L] (s : Finset ℕ) (hs : ∀ m ∈ s, m ∣ L)
    (F : ∀ m, ZMod m × ZMod m → ℝ) (C : ℝ)
    (hF : ∀ m ∈ s, ∀ p, 0 ≤ F m p)
    (hmean : ∀ m ∈ s, ∀ [NeZero m], residuePairMean (F m) ≤ C / m) :
    residuePairMean (m := L) (fun p ↦ residueSum s F p ^ 2) ≤
      C^2 * ∑ m ∈ s, ∑ n ∈ s, (m.gcd n : ℝ)^2 / (m * (n : ℝ)) := by
  have hnonneg (m) (hm : m ∈ s) [NeZero m] : 0 ≤ residuePairMean (F m) :=
    div_nonneg (sum_nonneg fun p _ ↦ hF m hm p) (sq_nonneg _)
  have hpos (m) (hm : m ∈ s) : NeZero m :=
    ⟨(Nat.pos_of_dvd_of_pos (hs m hm) (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  rw [residueSum_square, mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  have : NeZero m := hpos m hm
  have : NeZero n := hpos n hn
  calc
    _ ≤ (m.gcd n : ℝ)^2 * residuePairMean (F m) * residuePairMean (F n) := by
      simpa only [residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
        residuePairMean_overlap (hs m hm) (hs n hn) (F m) (F n) (hF m hm) (hF n hn)
    _ ≤ (m.gcd n : ℝ)^2 * (C / m) * (C / n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hmean m hm) (sq_nonneg _)) (hmean n hn)
        (hnonneg n hn) (mul_nonneg (sq_nonneg _) ((hnonneg m hm).trans (hmean m hm)))
    _ = _ := by
      rw [mul_assoc, div_mul_div_comm, ← sq, ← mul_div_assoc, ← mul_div_assoc, mul_comm _ (C^2)]

theorem residueSum_secondMoment [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (F : ∀ m, ZMod m × ZMod m → ℝ) (C : ℝ)
    (hF : ∀ m ∈ Icc 1 M, ∀ p, 0 ≤ F m p)
    (hmean : ∀ m ∈ Icc 1 M, ∀ [NeZero m], residuePairMean (F m) ≤ C / m) :
    residuePairMean (m := L) (fun p ↦ residueSum (Icc 1 M) F p ^ 2) ≤
      4 * M * C^2 := by
  rw [mul_comm (4 * (M : ℝ))]
  exact (residueSum_secondMoment_grid _ hL F C hF hmean).trans
    (mul_le_mul_of_nonneg_left (gcd_grid_le_four_mul M) (sq_nonneg C))

def residueGraphCount (s : Finset ℕ) (f : ∀ m, ZMod m → ZMod m)
    (p : ZMod L × ZMod L) : ℝ :=
  residueSum s (fun m ↦ residueGraph (f m)) p

theorem residueGraphCount_mean [NeZero L] (s : Finset ℕ) (hs : ∀ m ∈ s, m ∣ L)
    (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (residueGraphCount s f) = ∑ m ∈ s, (1 : ℝ) / m := by
  unfold residuePairMean residueGraphCount residueSum
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  have : NeZero m := ⟨(Nat.pos_of_dvd_of_pos (hs m hm) (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  simpa only [residuePairMean, residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
    (residuePairMean_reduce (hs m hm) (residueGraph (f m))).trans (residuePairMean_graph (f m))

theorem residueGraphCount_secondMoment [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      4 * (M : ℝ) := by
  simpa only [residueGraphCount, one_pow, mul_one] using
    residueSum_secondMoment M hL (fun m ↦ residueGraph (f m)) 1
      (by intro m _ p; unfold residueGraph; split <;> simp)
      (by intro m _ _; rw [residuePairMean_graph])

end Erdos11
end

#print axioms Erdos11.residueSum_secondMoment_grid
#print axioms Erdos11.residueSum_secondMoment
#print axioms Erdos11.residueGraphCount_mean
#print axioms Erdos11.residueGraphCount_secondMoment
end

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {m n L : ℕ}

private theorem graph_joint [NeZero (m.lcm n)] (ha : m ∣ m.lcm n) (hb : n ∣ m.lcm n)
    {y z : ZMod (m.lcm n)}
    (h₁ : ZMod.castHom ha (ZMod m) y = ZMod.castHom ha (ZMod m) z)
    (h₂ : ZMod.castHom hb (ZMod n) y = ZMod.castHom hb (ZMod n) z) : y = z := by
  rw [← sub_eq_zero, ← map_sub, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.natCast_eq_zero_iff] at h₁ h₂
  have h := Nat.lcm_dvd h₁ h₂
  rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, sub_eq_zero] at h

theorem residueGraph_overlap_le_lcm [NeZero L] (hm : m ∣ L) (hn : n ∣ L)
    (f : ZMod m → ZMod m) (g : ZMod n → ZMod n) :
    residuePairMean (fun p ↦
      residueGraph f (residuePair hm p) * residueGraph g (residuePair hn p)) ≤
      1 / (m.lcm n : ℝ) := by
  let d := m.lcm n
  have hd : d ∣ L := Nat.lcm_dvd hm hn
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  have ha : m ∣ d := Nat.dvd_lcm_left m n
  have hb : n ∣ d := Nat.dvd_lcm_right m n
  let F (p : ZMod d × ZMod d) :=
    residueGraph f (residuePair ha p) * residueGraph g (residuePair hb p)
  have row (x : ZMod d) : (∑ y, F (x,y)) ≤ 1 := by
    let a := ZMod.castHom ha (ZMod m)
    let b := ZMod.castHom hb (ZMod n)
    let S := univ.filter (fun y : ZMod d ↦ a y = f (a x) ∧ b y = g (b x))
    have hs : S.card ≤ 1 := by
      refine card_le_one.mpr fun y hy z hz ↦ ?_
      obtain ⟨hy₁, hy₂⟩ := (mem_filter.mp hy).2
      obtain ⟨hz₁, hz₂⟩ := (mem_filter.mp hz).2
      exact graph_joint ha hb (hy₁.trans hz₁.symm) (hy₂.trans hz₂.symm)
    calc
      _ = ∑ _y ∈ S, (1 : ℝ) := by
        unfold S
        rw [sum_filter]
        refine sum_congr rfl fun y _ ↦ ?_
        change (if a y = f (a x) then (1 : ℝ) else 0) *
          (if b y = g (b x) then 1 else 0) = _
        by_cases h : a y = f (a x) <;> simp [h]
      _ ≤ 1 := by simpa using (Nat.cast_le (α := ℝ)).mpr hs
  calc
    _ = residuePairMean F := by
      simpa only [F, residuePair_comp] using residuePairMean_reduce hd F
    _ ≤ residuePairMean (residueGraph (id : ZMod d → ZMod d)) := by
      unfold residuePairMean
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_le_sum fun x _ ↦ ?_
      simpa [residueGraph] using row x
    _ = _ := residuePairMean_graph _

theorem residueGraph_overlap_id [NeZero L] (hm : m ∣ L) (hn : n ∣ L) :
    residuePairMean (fun p ↦
      residueGraph id (residuePair hm p) * residueGraph id (residuePair hn p)) =
      1 / (m.lcm n : ℝ) := by
  let d := m.lcm n
  have hd : d ∣ L := Nat.lcm_dvd hm hn
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  have ha : m ∣ d := Nat.dvd_lcm_left m n
  have hb : n ∣ d := Nat.dvd_lcm_right m n
  let F (p : ZMod d × ZMod d) :=
    residueGraph id (residuePair ha p) * residueGraph id (residuePair hb p)
  have he : F = residueGraph id := by
    funext p
    let a := ZMod.castHom ha (ZMod m)
    let b := ZMod.castHom hb (ZMod n)
    change (if a p.2 = a p.1 then (1 : ℝ) else 0) *
      (if b p.2 = b p.1 then 1 else 0) = if p.2 = p.1 then 1 else 0
    by_cases h : p.2 = p.1
    · simp [h]
    by_cases h₁ : a p.2 = a p.1
    · have h₂ : b p.2 ≠ b p.1 := fun h₂ ↦ h (graph_joint ha hb h₁ h₂)
      simp [h, h₂]
    · simp [h, h₁]
  calc
    _ = residuePairMean F := by
      simpa only [F, residuePair_comp] using residuePairMean_reduce hd F
    _ = _ := by rw [he, residuePairMean_graph]

theorem lcm_grid_le_harmonic_cube (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (1 : ℝ) / (m.lcm n : ℝ)) ≤
      (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^3 := by
  let I := Icc 1 M
  let S := I ×ˢ I
  let T := I ×ˢ S
  let f (p : ℕ × ℕ) := (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  let g (q : ℕ × ℕ × ℕ) := (q.1 * q.2.1, q.1 * q.2.2)
  let w (q : ℕ × ℕ × ℕ) := (1 : ℝ) / q.1 * (1 / q.2.1 * (1 / q.2.2))
  have left : Function.LeftInverse g f := by
    rintro ⟨m,n⟩
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n))
  have sub : S.image f ⊆ T := by
    intro q hq
    obtain ⟨⟨m,n⟩, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    have hd := Nat.gcd_pos_of_pos_left n hm₁
    have hi := Nat.div_pos (Nat.gcd_le_left n hm₁) hd
    have hj := Nat.div_pos (Nat.gcd_le_right m hn₁) hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd, (Nat.gcd_le_left n hm₁).trans hm₂⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.div_le_self _ _).trans hm₂⟩,
        mem_Icc.mpr ⟨hj, (Nat.div_le_self _ _).trans hn₂⟩⟩⟩
  calc
    _ = ∑ q ∈ S.image f, w q := by
      rw [sum_image left.injective.injOn, ← sum_product']
      refine sum_congr rfl ?_
      rintro ⟨m,n⟩ hp
      have hm := (mem_Icc.mp (mem_product.mp hp).1).1
      have he : m.lcm n = m.gcd n * (m / m.gcd n * (n / m.gcd n)) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left n hm)
        rw [Nat.gcd_mul_lcm, ← mul_assoc (m.gcd n) (m / m.gcd n),
          Nat.mul_div_cancel' (Nat.gcd_dvd_left m n), mul_left_comm (m.gcd n) m,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
      simp only [w, f, he, Nat.cast_mul, one_div, mul_inv_rev]
      ring
    _ ≤ ∑ q ∈ T, w q := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold w; positivity)
    _ = _ := by
      simp only [T, S, I, w, sum_product, ← mul_sum, ← sum_mul]
      ring

private theorem graphCount_square [NeZero L] (s : Finset ℕ) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount s f p ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, residuePairMean (m := L) (fun p ↦
        residueGraph (f m) (p.1.val, p.2.val) * residueGraph (f n) (p.1.val, p.2.val)) := by
  simp only [residueGraphCount, residuePairMean, residueSum, sq, sum_mul_sum, ← sum_div]
  rw [sum_comm]
  exact congrArg (· / ((L : ℝ) * L)) (sum_congr rfl fun _ _ ↦ sum_comm)

theorem residueGraphCount_secondMoment_lcm_grid [NeZero L] (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ∣ L) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount s f p ^ 2) ≤
      ∑ m ∈ s, ∑ n ∈ s, (1 : ℝ) / (m.lcm n : ℝ) := by
  rw [graphCount_square]
  refine sum_le_sum fun m hm ↦ sum_le_sum fun n hn ↦ ?_
  simpa only [residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
    residueGraph_overlap_le_lcm (hs m hm) (hs n hn) (f m) (f n)

theorem residueGraphCount_secondMoment_id [NeZero L] (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ∣ L) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount s (fun _ ↦ id) p ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, (1 : ℝ) / (m.lcm n : ℝ) := by
  rw [graphCount_square]
  refine sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ ?_
  simpa only [residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
    residueGraph_overlap_id (hs m hm) (hs n hn)

theorem residueGraphCount_secondMoment_harmonic_cube [NeZero L] (M : ℕ)
    (hL : ∀ m ∈ Icc 1 M, m ∣ L) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^3 :=
  (residueGraphCount_secondMoment_lcm_grid _ hL f).trans (lcm_grid_le_harmonic_cube M)

theorem residueGraphCount_secondMoment_log_cube [NeZero L] (M : ℕ)
    (hL : ∀ m ∈ Icc 1 M, m ∣ L) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      (1 + Real.log M)^3 :=
  (residueGraphCount_secondMoment_harmonic_cube M hL f).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (grid_harmonic_le_log M) 3)

end Erdos11
end

#print axioms Erdos11.residueGraph_overlap_le_lcm
#print axioms Erdos11.residueGraph_overlap_id
#print axioms Erdos11.lcm_grid_le_harmonic_cube
#print axioms Erdos11.residueGraphCount_secondMoment_lcm_grid
#print axioms Erdos11.residueGraphCount_secondMoment_id
#print axioms Erdos11.residueGraphCount_secondMoment_harmonic_cube
#print axioms Erdos11.residueGraphCount_secondMoment_log_cube
end
