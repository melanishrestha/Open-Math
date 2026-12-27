module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Overlap of nonnegative tests on residue pairs

Uniform averaging descends to the least common multiple. On that modulus
the simultaneous reduction is injective, so the weighted sum is bounded
by the sum over all tuples, including the incompatible ones.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {m n L : ℕ}

/-- Reduce both coordinates of an ordered pair. -/
def residuePair (h : m ∣ L) (p : ZMod L × ZMod L) : ZMod m × ZMod m :=
  (ZMod.castHom h (ZMod m) p.1, ZMod.castHom h (ZMod m) p.2)

/-- Mean for two independent uniform residues, including the diagonal. -/
def residuePairMean [NeZero m] (F : ZMod m × ZMod m → ℝ) : ℝ :=
  (∑ p, F p) / (m : ℝ)^2

theorem residuePair_comp (hm : m ∣ n) (hn : n ∣ L) (p : ZMod L × ZMod L) :
    residuePair hm (residuePair hn p) = residuePair (hm.trans hn) p :=
  Prod.ext (DFunLike.congr_fun (ZMod.castHom_comp hm hn) p.1)
    (DFunLike.congr_fun (ZMod.castHom_comp hm hn) p.2)

/-- Each pair modulo a divisor occurs with uniform multiplicity. -/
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

/-- Compatible singletons have joint probability exactly the reciprocal
of the squared lcm. This realizes the gcd-squared factor in the overlap bound. -/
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

/-- With two tests, the loss relative to independent residues is at most
the square of the gcd, for every common multiple of the moduli. -/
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

/-- Finite products may involve repeated moduli. The exact comparison factor
is the square of the product of the moduli divided by their lcm. -/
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

/-- A rectangular indicator is a product of two one-coordinate tests. -/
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

/-- The graph of any map has exactly one allowed second coordinate per row. -/
def residueGraph (f : ZMod m → ZMod m) (p : ZMod m × ZMod m) : ℝ :=
  if p.2 = f p.1 then 1 else 0

theorem residuePairMean_graph [NeZero m] (f : ZMod m → ZMod m) :
    residuePairMean (residueGraph f) = 1 / (m : ℝ) := by
  rw [residuePairMean, Fintype.sum_prod_type]
  simp [residueGraph, sq, ZMod.card]

/-- For two graph conditions one obtains a gcd-weighted reciprocal product.
No permutation hypothesis on either map is required. -/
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
