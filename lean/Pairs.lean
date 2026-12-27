module

public import Covers
public import Erdos11
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Patterns

@[expose] public section

open Polynomial Finset
namespace Erdos11

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
private theorem square_factor_of_derivative {f : R[X]} {x : R}
    (hx : f.eval x = 0) (hd : (derivative f).eval x = 0) :
    (X - C x) ^ 2 ∣ f := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hx)
  have hg : g.eval x = 0 := by
    simpa [derivative_mul] using hd
  rw [pow_two]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (IsRoot.def.mpr hg))

theorem double_root_bound (S : Finset R) (f : R[X]) (hf : f ≠ 0)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsUnit (x - y))
    (hr : ∀ x ∈ S, f.eval x = 0 ∧ (derivative f).eval x = 0) :
    2 * S.card ≤ f.natDegree := by
  have hm : ∀ x ∈ S, ((X - C x) ^ 2).Monic :=
    fun x _ => (monic_X_sub_C x).pow 2
  have hd : ∏ x ∈ S, (X - C x) ^ 2 ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro x hx y hy hxy
      exact (isCoprime_X_sub_C_of_isUnit_sub (hu x hx y hy hxy)).pow
    · intro x hx
      exact square_factor_of_derivative (hr x hx).1 (hr x hx).2
  have h := (monic_prod_of_monic S _ hm).natDegree_le_of_dvd hf hd
  rw [natDegree_prod_of_monic S _ hm] at h
  simpa [(monic_X_sub_C _).natDegree_pow, Nat.mul_comm] using h

theorem shifted_root_bound (S : Finset R) {t : ℕ} (ht : 0 < t)
    (ht' : ((t+1 : ℕ) : R) ≠ 0) {r : R} (hr : IsUnit r)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsUnit (x - y))
    (hs : ∀ x ∈ S, x^t = 1 ∧ (r - x)^t = 1) :
    2 * S.card ≤ t + 1 := by
  let f := X^(t+1) + (C r - X)^(t+1) - C r
  have hd (x : R) :
      (derivative f).eval x = ((t+1 : ℕ) : R) * x^t - ((t+1 : ℕ) : R) * (r - x)^t := by
    simp [f, derivative_pow, sub_eq_add_neg]
  have hf : f ≠ 0 := by
    intro hz
    have h := hd 0
    rw [hz, map_zero, eval_zero, zero_pow ht.ne', mul_zero, sub_zero, zero_sub,
      eq_comm, neg_eq_zero] at h
    exact ht' ((hr.pow t).mul_left_eq_zero.mp h)
  have hdeg : f.natDegree ≤ t + 1 := by
    have h₁ : (C r - X).natDegree ≤ 1 := by
      simpa using natDegree_sub_le (C r) X
    have h₂ : ((C r - X) ^ (t + 1)).natDegree ≤ t + 1 :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (t+1) h₁)
    have h₃ : ((X : R[X])^(t+1)).natDegree ≤ t+1 := by simp
    simpa [f] using natDegree_sub_le_of_le (natDegree_add_le_of_le h₃ h₂)
      (le_of_eq (natDegree_C r))
  apply le_trans _ hdeg
  apply double_root_bound S f hf hu
  intro x hx
  obtain ⟨ha, hb⟩ := hs x hx
  constructor
  · simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, pow_succ, ha, hb, one_mul]
    rw [add_sub_cancel, sub_self]
  · rw [hd, ha, hb, sub_self]

#print axioms double_root_bound
#print axioms shifted_root_bound

end Erdos11
end

@[expose] public section

namespace Erdos11

variable {p i j r : ℕ}

private theorem wieferich_pow_fixed (hw : Wieferich p) (i : ℕ) :
    ((2 : ZMod (p ^ 2)) ^ i) ^ p = 2 ^ i := by
  have he := hw.2.2
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at he
  have h : (2 : ZMod (p ^ 2)) ^ p = 2 := by
    calc
      _ = (2 : ZMod (p ^ 2)) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hw.1.one_lt.le]
      _ = 2 := by rw [pow_succ (2 : ZMod (p ^ 2)), he, one_mul]
  rw [← pow_mul, pow_mul', h]

private theorem fixed_eq_of_nonunit_sub (hp : p.Prime) {x y : ZMod (p ^ 2)}
    (hx : x ^ p = x) (hy : y ^ p = y) (h : ¬ IsUnit (x - y)) : x = y := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hd : (p : ZMod (p ^ 2)) ∣ x - y := by
    obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (x - y)
    rw [← ha, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide), not_not] at h
    rw [← ha]
    exact Nat.cast_dvd_cast h
  have h₁ := (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow (x - y) hp.two_le)
  have h₂ : (p : ZMod (p ^ 2)) ^ 2 ∣ p * (x - y) := by
    rw [sq (p : ZMod (p ^ 2))]
    exact mul_dvd_mul_left _ hd
  have he := hp.dvd_add_pow_sub_pow_of_dvd (x - y) y h₁ h₂
  rwa [sub_add_cancel, hx, hy, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff,
    sub_eq_zero] at he

theorem wieferich_prime_order_eq (hw : Wieferich p) :
    orderOf (2 : ZMod p) = squareOrder p := by
  let : Fact (1 < p) := ⟨hw.1.one_lt⟩
  let f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  apply Nat.dvd_antisymm
  · have hd : orderOf (f 2) ∣ squareOrder p := orderOf_map_dvd f.toMonoidHom 2
    rwa [map_ofNat] at hd
  · apply orderOf_dvd_of_pow_eq_one
    apply fixed_eq_of_nonunit_sub hw.1 (wieferich_pow_fixed hw _) (one_pow _)
    intro hu
    have hn := (hu.map f).ne_zero
    rw [map_sub, map_pow, map_ofNat, pow_orderOf_eq_one, map_one, sub_self] at hn
    exact hn rfl

theorem wieferich_isUnit_pow_sub_pow (hw : Wieferich p)
    (hne : ¬ i ≡ j [MOD squareOrder p]) :
    IsUnit ((2 : ZMod (p ^ 2)) ^ i - 2 ^ j) := by
  by_contra h
  apply hne
  apply (pow_two_modEq_iff hw.1 hw.2.1 i j).mp
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact fixed_eq_of_nonunit_sub hw.1 (wieferich_pow_fixed hw i) (wieferich_pow_fixed hw j) h

theorem wieferich_hit_isUnit_or_zero (hw : Wieferich p)
    (hit : 2 ^ i + 2 ^ j ≡ r [MOD p ^ 2]) :
    IsUnit (r : ZMod (p ^ 2)) ∨ r ≡ 0 [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hit
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, ← hit, or_iff_not_imp_left,
    add_eq_zero_iff_eq_neg]
  intro h
  apply fixed_eq_of_nonunit_sub hw.1 (wieferich_pow_fixed hw i)
  · rw [hw.2.1.neg_pow, wieferich_pow_fixed hw j]
  · rwa [sub_neg_eq_add]

theorem wieferich_squareOrder_le (hw : Wieferich p) : squareOrder p ≤ p - 1 := by
  rw [← wieferich_prime_order_eq hw]
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hw.1.one_lt) (prime_order_dvd hw.1 hw.2.1)

theorem wieferich_squareOrder_succ_ne_zero (hw : Wieferich p) :
    ((squareOrder p + 1 : ℕ) : ZMod (p ^ 2)) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  apply Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
  have hle := Nat.succ_le_succ (wieferich_squareOrder_le hw)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hw.1.pos] at hle
  rw [sq]
  have hlt := Nat.mul_lt_mul_of_pos_left hw.1.one_lt hw.1.pos
  rw [mul_one] at hlt
  exact lt_of_le_of_lt hle hlt

#print axioms wieferich_prime_order_eq
#print axioms wieferich_isUnit_pow_sub_pow
#print axioms wieferich_hit_isUnit_or_zero
#print axioms wieferich_squareOrder_le
#print axioms wieferich_squareOrder_succ_ne_zero

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

private theorem half_period_of_double {t i j : ℕ} (ht : 0 < t)
    (h : 2 * i ≡ 2 * j [MOD t]) (hne : ¬ i ≡ j [MOD t]) :
    ∃ k, t = 2 * k ∧ i ≡ j + k [MOD 2 * k] := by
  let k := (i + t - j % t) % t
  have hk : i ≡ j + k [MOD t] := by
    have e := (Nat.mod_modEq j t).symm.add (Nat.mod_modEq (i + t - j % t) t)
    have hj := Nat.mod_lt j ht
    rw [Nat.add_sub_of_le (by omega : j % t ≤ i + t)] at e
    exact Nat.add_modulus_modEq_iff.mp e.symm
  have hd : t ∣ 2 * k := by
    have e := (hk.mul_left 2).symm.trans h
    rw [Nat.mul_add] at e
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_left_cancel' (2 * j) (by rwa [Nat.add_zero])
  have hn : k ≠ 0 := fun e => hne (by simpa only [e, Nat.add_zero] using hk)
  have hl : k < t := Nat.mod_lt _ ht
  have he : 2 * k = t := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
  exact ⟨k, he.symm, by rwa [he]⟩

theorem pair_zero_half_period {p i j : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : 2 ^ i + 2 ^ j ≡ 0 [MOD p ^ 2]) :
    ∃ k, squareOrder p = 2 * k ∧ i ≡ j + k [MOD 2 * k] := by
  apply half_period_of_double (squareOrder_pos hp ho)
  · apply (pow_two_modEq_iff hp ho _ _).mp
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_zero] at h
    rw [mul_comm 2 i, mul_comm 2 j, pow_mul, pow_mul,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow (2 ^ i), Nat.cast_pow (2 ^ j),
      eq_neg_of_add_eq_zero_left h, neg_sq]
  · intro he
    have e := (((pow_two_modEq_iff hp ho i j).mpr he).symm.add_right (2 ^ j)).trans h
    rw [← mul_two, ← pow_succ] at e
    have hd : p ∣ 2 ^ (j + 1) :=
      (dvd_pow_self p (by decide : 2 ≠ 0)).trans (Nat.modEq_zero_iff_dvd.mp e)
    exact hp.coprime_iff_not_dvd.mp ho.coprime_two_right (hp.dvd_of_dvd_pow hd)

private theorem pow_half_period {p k : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : squareOrder p = 2 * k) : 2 ^ k + 1 ≡ 0 [MOD p ^ 2] := by
  have hk : 0 < k := by
    have := squareOrder_pos hp ho
    omega
  have hs : (2 ^ k) ^ 2 ≡ 1 ^ 2 [MOD p ^ 2] := by
    rw [← pow_mul, mul_comm k, ← ht, one_pow]
    simpa only [pow_zero] using
      (pow_two_modEq_iff hp ho (squareOrder p) 0).mpr Nat.modulus_modEq_zero

  have hd := hs.symm.dvd'
  rw [Nat.sq_sub_sq] at hd
  have ha : 1 ≤ 2 ^ k := Nat.two_pow_pos _
  have hplus : p ∣ 2 ^ k + 1 := by
    by_contra hn
    have hm := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left hd
    have he : 2 ^ k ≡ 2 ^ 0 [MOD p ^ 2] := by
      rw [pow_zero]
      exact ((Nat.modEq_iff_dvd' ha).mpr hm).symm
    have he' : squareOrder p ∣ k :=
      Nat.modEq_zero_iff_dvd.mp ((pow_two_modEq_iff hp ho k 0).mp he)
    exact Nat.not_dvd_of_pos_of_lt hk (by omega) he'
  have hminus : ¬ p ∣ 2 ^ k - 1 := by
    intro hm
    have e := Nat.dvd_sub hplus hm
    rw [show 2 ^ k + 1 - (2 ^ k - 1) = 2 by omega] at e
    exact hp.coprime_iff_not_dvd.mp ho.coprime_two_right e
  exact Nat.modEq_zero_iff_dvd.mpr
    (((hp.coprime_iff_not_dvd.mpr hminus).pow_left 2).dvd_of_dvd_mul_right hd)

theorem pair_zero_iff_half_period {p i j : ℕ} (hp : p.Prime) (ho : Odd p) :
    2 ^ i + 2 ^ j ≡ 0 [MOD p ^ 2] ↔
      ∃ k, squareOrder p = 2 * k ∧ i ≡ j + k [MOD 2 * k] := by
  refine ⟨pair_zero_half_period hp ho, ?_⟩
  rintro ⟨k, ht, he⟩
  rw [← ht] at he
  apply (((pow_two_modEq_iff hp ho i (j + k)).mpr he).add_right (2 ^ j)).trans
  simpa only [pow_add, mul_add, mul_one, mul_zero] using
    (pow_half_period hp ho ht).mul_left (2 ^ j)

theorem pair_residue_card {m L : ℕ} (hd : m ∣ L) (r : ℕ → ℕ) :
    #{a ∈ range L ×ˢ range L | a.1 ≡ r a.2 [MOD m]} * m = L ^ 2 := by
  by_cases hm : m = 0
  · subst m
    simp [zero_dvd_iff.mp hd]
  have ht := Nat.pos_of_ne_zero hm
  have hcard : #{a ∈ range L ×ˢ range L | a.1 ≡ r a.2 [MOD m]} =
      #(range L ×ˢ range (L / m)) := by
    refine card_bij (fun a _ => (a.2, a.1 / m)) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha₁, ha₂⟩ := mem_product.mp (mem_filter.mp ha).1
      refine mem_product.mpr ⟨ha₂, mem_range.mpr ?_⟩
      rw [Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hd]
      exact mem_range.mp ha₁
    · rintro ⟨i, j⟩ hi ⟨u, v⟩ hu he
      obtain ⟨rfl, hq⟩ := Prod.mk.inj he
      have hr : i % m = u % m :=
        (mem_filter.mp hi).2.trans (mem_filter.mp hu).2.symm
      have e := Nat.mod_add_div i m
      change i / m = u / m at hq
      rw [hq, hr] at e
      exact Prod.ext (e.symm.trans (Nat.mod_add_div u m)) rfl
    · rintro ⟨j, q⟩ h
      obtain ⟨hj, hq⟩ := mem_product.mp h
      let i := r j % m + m * q
      have hi : i / m = q := by
        unfold i
        rw [Nat.add_mul_div_left _ _ ht,
          Nat.div_eq_of_lt (Nat.mod_lt _ ht), zero_add]
      refine ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, hj⟩,
        Nat.add_modulus_mul_modEq_iff.mpr (Nat.mod_modEq _ _)⟩, Prod.ext rfl hi⟩
      have hl : i / m < L / m := hi.symm ▸ mem_range.mp hq
      rwa [Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hd] at hl
  rw [hcard, card_product, card_range, card_range, mul_assoc, Nat.div_mul_cancel hd, pow_two]

theorem pair_half_period_card {k L : ℕ} (hd : 2 * k ∣ L) :
    #{a ∈ range L ×ˢ range L | a.1 ≡ a.2 + k [MOD 2 * k]} * (2 * k) = L ^ 2 :=
  pair_residue_card hd (fun j => j + k)

theorem pair_zero_card {p L : ℕ} (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) :
    #{a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} * squareOrder p =
      if 2 ∣ squareOrder p then L ^ 2 else 0 := by
  by_cases he : 2 ∣ squareOrder p
  · rw [ite_eq_left he]
    obtain ⟨k, hk⟩ := he
    have hs : {a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} =
        {a ∈ range L ×ˢ range L | a.1 ≡ a.2 + k [MOD 2 * k]} := by
      apply filter_congr
      intro a _
      rw [pair_zero_iff_half_period hp ho]
      refine ⟨?_, fun h => ⟨k, hk, h⟩⟩
      rintro ⟨u, hu, h⟩
      rwa [show u = k by omega] at h
    rw [hs, hk]
    exact pair_half_period_card (hk ▸ hd)
  · rw [ite_eq_right he]
    have hs : {a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨k, hk, _⟩ := pair_zero_half_period hp ho (mem_filter.mp ha).2
      exact he ⟨k, hk⟩
    rw [hs, card_empty, zero_mul]

#print axioms pair_zero_half_period
#print axioms pair_zero_iff_half_period
#print axioms pair_residue_card
#print axioms pair_half_period_card
#print axioms pair_zero_card

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

noncomputable def pairHits (L p r : ℕ) : Finset (ℕ × ℕ) :=
  {a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ r [MOD p ^ 2]}

noncomputable def pairValues (L p r : ℕ) : Finset (ZMod (p^2)) :=
  (pairHits L p r).image fun a => (2 : ZMod (p^2)) ^ a.1

variable {L p r : ℕ}

private theorem pairHits_eq {a : ℕ × ℕ} (h : a ∈ pairHits L p r) :
    (2 : ZMod (p^2)) ^ a.1 + 2 ^ a.2 = r := by
  have hh := (mem_filter.mp h).2
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hh
  exact hh

private theorem pow_mod_period (hp : p.Prime) (ho : Odd p) {i j : ℕ} :
    (2 : ZMod (p^2)) ^ i = 2 ^ j ↔ i ≡ j [MOD squareOrder p] := by
  have h := pow_two_modEq_iff hp ho i j
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private theorem index_eq (hp : p.Prime) (ho : Odd p) {i j : ℕ}
    (hx : (2 : ZMod (p^2)) ^ i = 2 ^ j) (hq : i / squareOrder p = j / squareOrder p) :
    i = j := by
  have hm : i % squareOrder p = j % squareOrder p := (pow_mod_period hp ho).mp hx
  have hi := Nat.mod_add_div i (squareOrder p)
  rw [hm, hq] at hi
  exact hi.symm.trans (Nat.mod_add_div _ _)

theorem pairHits_bound (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) (r : ℕ) :
    (pairHits L p r).card * squareOrder p ^ 2 ≤ (pairValues L p r).card * L ^ 2 := by
  let t := squareOrder p
  have ht : 0 < t := squareOrder_pos hp ho
  have hr (a : ℕ) (h : a ∈ range L) : a / t ∈ range (L / t) := by
    rw [mem_range, Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hd]
    exact mem_range.mp h
  have h : (pairHits L p r).card ≤
      (pairValues L p r ×ˢ range (L/t) ×ˢ range (L/t)).card := by
    refine card_le_card_of_injOn
      (fun a => ((2 : ZMod (p^2)) ^ a.1, a.1 / t, a.2 / t)) ?_ ?_
    · intro a ha
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp ha).1
      exact mem_product.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩,
        mem_product.mpr ⟨hr _ hx, hr _ hy⟩⟩
    · intro a ha b hb e
      simp only [Prod.mk.injEq] at e
      have hy : (2 : ZMod (p^2)) ^ a.2 = 2 ^ b.2 := by
        have hs := (pairHits_eq ha).trans (pairHits_eq hb).symm
        rw [e.1] at hs
        exact add_left_cancel hs
      exact Prod.ext (index_eq hp ho e.1 e.2.1) (index_eq hp ho hy e.2.2)
  rw [card_product, card_product, card_range, ← pow_two] at h
  have hu := Nat.mul_le_mul_right (t^2) h
  rw [Nat.mul_assoc, ← mul_pow, Nat.div_mul_cancel hd] at hu
  exact hu

theorem pairValues_le_order (hp : p.Prime) (ho : Odd p) (L r : ℕ) :
    (pairValues L p r).card ≤ squareOrder p := by
  let X := fun i : ℕ => (2 : ZMod (p^2)) ^ i
  have h : pairValues L p r ⊆ (range (squareOrder p)).image X := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨a.1 % squareOrder p,
      mem_range.mpr (Nat.mod_lt _ (squareOrder_pos hp ho)),
      (pow_mod_period hp ho).mpr (Nat.mod_modEq ..)⟩
  exact (card_le_card h).trans (card_image_le.trans (card_range _).le)

theorem pairHits_cost (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) (r : ℕ) :
    ((pairHits L p r).card : ℚ) ≤ (L : ℚ)^2 * (1 / squareOrder p) := by
  have ht := squareOrder_pos hp ho
  have h := (pairHits_bound hp ho hd r).trans
    (Nat.mul_le_mul_right _ (pairValues_le_order hp ho L r))
  rw [pow_two (squareOrder p), ← Nat.mul_assoc, Nat.mul_comm (squareOrder p) (L^2)] at h
  have he := Nat.le_of_mul_le_mul_right h ht
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast ht)]
  exact_mod_cast he

private theorem root_of_pow (p i : ℕ) :
    ((2 : ZMod (p^2)) ^ i) ^ squareOrder p = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, squareOrder, pow_orderOf_eq_one, one_pow]

theorem pairValues_le_half (hw : Wieferich p)
    (hr : ¬ r ≡ 0 [MOD p ^ 2]) (L : ℕ) :
    2 * (pairValues L p r).card ≤ squareOrder p + 1 := by
  by_cases h : (pairHits L p r).Nonempty
  · obtain ⟨a, ha⟩ := h
    have hu := (wieferich_hit_isUnit_or_zero hw (mem_filter.mp ha).2).resolve_right hr
    let : Fact (1 < p^2) := ⟨one_lt_pow₀ hw.1.one_lt (by decide)⟩
    apply shifted_root_bound _ (squareOrder_pos hw.1 hw.2.1)
      (wieferich_squareOrder_succ_ne_zero hw) hu
    · intro x hx y hy hne
      obtain ⟨b, _, rfl⟩ := mem_image.mp hx
      obtain ⟨c, _, rfl⟩ := mem_image.mp hy
      exact wieferich_isUnit_pow_sub_pow hw (fun h => hne ((pow_mod_period hw.1 hw.2.1).mpr h))
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      refine ⟨root_of_pow p b.1, ?_⟩
      rw [← pairHits_eq hb, add_sub_cancel_left]
      exact root_of_pow p b.2
  · simp [pairValues, not_nonempty_iff_eq_empty.mp h]

#print axioms pairHits_bound
#print axioms pairValues_le_order
#print axioms pairHits_cost
#print axioms pairValues_le_half

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

theorem pairCost_nonzero_le {t n : ℕ} (ht : 364 ≤ t) (hn : 2 * n ≤ t + 1) :
    (n : ℚ) / (t : ℚ)^2 ≤ 1 / 728 := by
  have h : n * 728 ≤ 1 * t^2 := by
    rw [one_mul, pow_two]
    rcases ht.eq_or_lt with rfl | hl
    · omega
    · refine le_trans ?_ (Nat.mul_le_mul_left t (show 365 ≤ t by omega))
      omega
  have ht0 : 0 < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
  apply (div_le_div_iff₀ (pow_pos ht0 2) (by norm_num : (0 : ℚ) < 728)).mpr
  exact_mod_cast h

private def excessPrefix : ℕ → ℚ
  | 0 => 0
  | n + 1 => excessPrefix n + (1 / (2 * ((182 + n : ℕ) : ℚ)) - 1 / 728)

private theorem excessPrefix_eq (n : ℕ) :
    ∑ j ∈ range n, ((1 : ℚ) / (2 * ((182 + j : ℕ) : ℚ)) - 1 / 728) =
      excessPrefix n := by
  induction n with
  | zero => simp [excessPrefix]
  | succ n ih => rw [sum_range_succ, ih, excessPrefix]

theorem pairCost_excess_bounds :
    9726 / 100000 < ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) ∧
    (∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728)) < 9727 / 100000 := by
  rw [sum_Ico_eq_sum_range, excessPrefix_eq]
  decide +kernel

variable {W Z : Finset ℕ} {t : ℕ → ℕ} {c : ℕ → ℚ}

theorem pairCost_sum_le (hZW : Z ⊆ W) (ht : ∀ p ∈ W, 364 ≤ t p)
    (he : ∀ p ∈ Z, 2 ∣ t p) (hi : Set.InjOn t ↑Z)
    (hz : ∀ p ∈ Z, c p ≤ 1 / (t p : ℚ))
    (hn : ∀ p ∈ W, p ∉ Z → c p ≤ 1 / 728) :
    (∑ p ∈ W, c p) ≤ (W.card : ℚ) / 728 +
      ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) := by
  let S := Z.filter fun p => t p < 728
  have hS : S ⊆ Z := filter_subset _ _
  have hhalf (p : ℕ) (hp : p ∈ S) : 2 * (t p / 2) = t p :=
    Nat.mul_div_cancel' (he p (hS hp))
  calc
    _ = (W.card : ℚ) / 728 + ∑ p ∈ W, (c p - 1 / 728) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, add_sub_cancel]
    _ ≤ (W.card : ℚ) / 728 + ∑ p ∈ S, (c p - 1 / 728) := by
      refine add_le_add_right (sum_le_sum_of_subset_of_nonpos (hS.trans hZW) ?_) _
      intro p hp hps
      apply sub_nonpos.mpr
      by_cases h : p ∈ Z
      · have hl : 728 ≤ t p := le_of_not_gt fun hlt => hps (mem_filter.mpr ⟨h,hlt⟩)
        exact (hz p h).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl))
      · exact hn p hp h
    _ ≤ _ := by
      refine add_le_add_right (sum_le_sum_of_injOn (fun p => t p / 2) ?_ ?_ ?_ ?_) _
      · intro p hp q hq h
        exact hi (hS hp) (hS hq)
          ((hhalf p hp).symm.trans ((congrArg (2 * ·) h).trans (hhalf q hq)))
      · intro k hk
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
        have hl := ht p (hZW (hS hp))
        have hu : t p < 728 := (mem_filter.mp hp).2
        exact mem_Ico.mpr (by omega)
      · intro p hp
        have hd : 2 * ((t p / 2 : ℕ) : ℚ) = t p := by exact_mod_cast hhalf p hp
        rw [hd]
        exact sub_le_sub (hz p (hS hp)) le_rfl
      · intro k hk _
        obtain ⟨hl, hu⟩ := mem_Ico.mp hk
        apply sub_nonneg.mpr
        apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < 2 * k by omega)
        · exact_mod_cast (show 2 * k ≤ 728 by omega)

theorem pairCost_card (hZW : Z ⊆ W) (ht : ∀ p ∈ W, 364 ≤ t p)
    (he : ∀ p ∈ Z, 2 ∣ t p) (hi : Set.InjOn t ↑Z)
    (hz : ∀ p ∈ Z, c p ≤ 1 / (t p : ℚ))
    (hn : ∀ p ∈ W, p ∉ Z → c p ≤ 1 / 728)
    (hm : 667 / 1000 < ∑ p ∈ W, c p) :
    415 ≤ W.card := by
  by_contra! h
  have hc : (W.card : ℚ) ≤ 414 := by exact_mod_cast (show W.card ≤ 414 by omega)
  have hs := pairCost_sum_le hZW ht he hi hz hn
  linarith only [hc, hs, hm, pairCost_excess_bounds.2]

#print axioms pairCost_nonzero_le
#print axioms pairCost_excess_bounds
#print axioms pairCost_sum_le
#print axioms pairCost_card

end Erdos11
end

@[expose] public section

namespace Erdos11
open Finset

theorem two_progression_cover {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d * t)) :
    ∃ P, OddPrimes P ∧ (∀ p ∈ P, p ^ 2 ∣ d) ∧
      ∃ r, SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r := by
  let f := fun ij : ℕ × ℕ => 2 * (2 ^ ij.1 + 2 ^ ij.2)
  have hav : ∀ t : ℕ, Avoids f (a + d * t) := by
    rintro t ⟨i, j⟩ k hk he
    apply h t
    refine ⟨k, i + 1, j + 1, hk, ?_⟩
    rw [he, add_assoc, pow_succ', pow_succ', ← mul_add]
  have hh := (avoids_progression_iff f a hd).mp hav
  let P := d.primeFactors.filter (fun p => Odd p ∧ p ^ 2 ∣ d)
  have hp : OddPrimes P := fun _ h =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  refine ⟨P, hp, fun _ h => (mem_filter.mp h).2.2, fun p => (a + p ^ 2) / 2, ?_⟩
  intro ij
  obtain ⟨p, hprime, hdiv, hm⟩ := hh ij
  have ho : Odd p := by
    apply hprime.odd_of_ne_two
    rintro rfl
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
      ((hm.dvd_iff (by decide : 2 ∣ (2 : ℕ) ^ 2)).mp (dvd_mul_right 2 _))
  have hpd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hmem : p ∈ P := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpd, hd.ne'⟩, ho, hdiv⟩
  refine ⟨p, hmem, ?_⟩
  have ho2 : Odd (p ^ 2) := ho.pow
  apply Nat.ModEq.cancel_left_of_coprime ho2.coprime_two_right
  rw [Nat.mul_div_cancel' (ha.add_odd ho2).two_dvd]
  exact Nat.modEq_add_modulus_iff.mpr hm

theorem wieferich_step_gt_exact {d : ℕ} (hd : 0 < d) {W : Finset ℕ}
    (hw : ∀ p ∈ W, Wieferich p) (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hne : W.Nonempty) :
    10 ^ (W.card * 10 - (if 1093 ∈ W then 4 else 0) - (if 3511 ∈ W then 3 else 0)) < d := by
  let w := fun p : ℕ => if p = 1093 then 6 else if p = 3511 then 7 else 10
  have hsq (p : ℕ) (hp : p ∈ W) : 10 ^ w p < p ^ 2 := by
    by_cases h1 : p = 1093
    · subst p
      decide
    by_cases h2 : p = 3511
    · subst p
      decide
    rw [show w p = 10 by simp [w, h1, h2]]
    exact Nat.pow_lt_pow_left (wieferich_gt (hw p hp) h1 h2) (by decide : 2 ≠ 0)
  have hsum : (∑ p ∈ W, w p) + (∑ p ∈ W, if p = 1093 then 4 else 0) +
      (∑ p ∈ W, if p = 3511 then 3 else 0) = W.card * 10 := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p _ => ?_
    unfold w
    split_ifs <;> omega
  rw [sum_ite_eq', sum_ite_eq'] at hsum
  calc
    _ = 10 ^ (∑ p ∈ W, w p) := by congr 1; omega
    _ = ∏ p ∈ W, 10 ^ w p := (prod_pow_eq_pow_sum W w 10).symm
    _ < ∏ p ∈ W, p ^ 2 := prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity) hsq hne
    _ ≤ d := Nat.le_of_dvd hd (prime_sq_product W (fun p hp => (hw p hp).1) hdiv)

theorem wieferich_step_gt_of_card {d : ℕ} (hd : 0 < d) {W : Finset ℕ}
    (hw : ∀ p ∈ W, Wieferich p) (hdiv : ∀ p ∈ W, p ^ 2 ∣ d)
    {N : ℕ} (hN : 2 ≤ N) (hc : N ≤ W.card) :
    10 ^ ((N - 2) * 10 + 13) < d := by
  refine lt_of_le_of_lt ?_ (wieferich_step_gt_exact hd hw hdiv (card_pos.mp (by omega)))
  apply Nat.pow_le_pow_right (by decide)
  split_ifs <;> omega

theorem wieferich_step_gt_415 {d : ℕ} (hd : 0 < d) {W : Finset ℕ}
    (hw : ∀ p ∈ W, Wieferich p) (hdiv : ∀ p ∈ W, p ^ 2 ∣ d)
    (hc : 415 ≤ W.card) : 10 ^ 4142 < d := by
  refine lt_of_le_of_lt ?_ (wieferich_step_gt_of_card hd hw hdiv (by decide) hc)
  apply Nat.pow_le_pow_right (by decide)
  decide

#print axioms two_progression_cover
#print axioms wieferich_step_gt_exact
#print axioms wieferich_step_gt_of_card
#print axioms wieferich_step_gt_415

end Erdos11
end

@[expose] public section

namespace Erdos11
open Finset

variable {P : Finset ℕ} {r : ℕ → ℕ}

theorem pair_irredundant
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ S ⊆ P, SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) S r ∧
      ∀ p ∈ S, ∃ i j : ℕ, 2 ^ i + 2 ^ j ≡ r p [MOD p ^ 2] ∧
        ∀ q ∈ S, 2 ^ i + 2 ^ j ≡ r q [MOD q ^ 2] → q = p := by
  classical
  let f := fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2
  let A := P.powerset.filter fun S => SquareCover f S r
  have ha : P ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hc⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image A card ⟨P, ha⟩
  obtain ⟨hs, hs'⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hs
  refine ⟨S, sub, hs', ?_⟩
  intro p hp
  have hn : ¬SquareCover f (S.erase p) r := by
    intro h
    exact (card_lt_card (erase_ssubset hp)).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩))
  unfold SquareCover at hn
  push Not at hn
  obtain ⟨a, ha⟩ := hn
  have hu (q : ℕ) (hq : q ∈ S) (h : f a ≡ r q [MOD q^2]) : q = p := by
    by_contra he
    exact ha q (mem_erase.mpr ⟨he, hq⟩) h
  obtain ⟨q, hq, he⟩ := hs' a
  have eq := hu q hq he
  subst q
  exact ⟨a.1, a.2, he, hu⟩

theorem pairHits_nonzero_cost {p L b : ℕ} (hw : Wieferich p) (hd : squareOrder p ∣ L)
    (hb : ¬ b ≡ 0 [MOD p ^ 2]) :
    ((pairHits L p b).card : ℚ) ≤ (L : ℚ)^2 * (1/728) := by
  have ht := squareOrder_pos hw.1 hw.2.1
  have he := pairHits_bound hw.1 hw.2.1 hd b
  have hh := pairCost_nonzero_le (wieferich_order_lower hw) (pairValues_le_half hw hb L)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg (L : ℚ)))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm ((L : ℚ)^2)]
  exact_mod_cast he

open scoped Classical in

theorem pair_mass_required (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r)
    (c : ℕ → ℚ)
    (hs : ∀ p ∈ P, Wieferich p →
      ((pairHits (coverPeriod P) p (r p)).card : ℚ) ≤ (coverPeriod P : ℚ)^2 * c p) :
    667 / 1000 < ∑ p ∈ P.filter Wieferich, c p := by
  classical
  let L := coverPeriod P
  let F := fun p => pairHits L p (r p)
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')
  have sub : range L ×ˢ range L ⊆ P.biUnion F := by
    intro a ha
    obtain ⟨p, hm, he⟩ := hc a
    exact mem_biUnion.mpr ⟨p, hm, mem_filter.mpr ⟨ha, he⟩⟩
  have hsum : L^2 ≤ ∑ p ∈ P, (F p).card := by
    simpa only [card_product, card_range, pow_two] using
      (card_le_card sub).trans card_biUnion_le
  let U := P.filter (fun p => ¬ Wieferich p)
  let W := P.filter Wieferich
  have ho := ordinary_mass (P := U) (fun _ h => hp _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have hfull : 1 ≤ (∑ p ∈ W, c p) + ∑ p ∈ U, 1 / (squareOrder p : ℚ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (L : ℚ)^2 by positivity)
    rw [mul_one]
    calc
      _ ≤ ((∑ p ∈ P, (F p).card : ℕ) : ℚ) := by exact_mod_cast hsum
      _ ≤ _ := by
        rw [Nat.cast_sum, ← sum_filter_add_sum_filter_not P Wieferich, mul_add, mul_sum, mul_sum]
        exact add_le_add (sum_le_sum fun p h =>
          hs p (mem_filter.mp h).1 (mem_filter.mp h).2)
          (sum_le_sum fun p h => pairHits_cost (hp _ (mem_filter.mp h).1).1
            (hp _ (mem_filter.mp h).1).2 (dvd_lcm (f := squareOrder) (mem_filter.mp h).1) _)
  change 667 / 1000 < ∑ p ∈ W, c p
  linarith only [hfull, ho]

theorem pair_cover_many_wieferich (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ W ⊆ P, 415 ≤ W.card ∧ ∀ p ∈ W, Wieferich p := by
  classical
  obtain ⟨S, sub, cov, exc⟩ := pair_irredundant hc
  have hS : OddPrimes S := fun p h => hp p (sub h)
  let W := S.filter Wieferich
  let Z := W.filter (fun p => r p ≡ 0 [MOD p^2])
  let c := fun p => if r p ≡ 0 [MOD p^2] then (1 / (squareOrder p : ℚ)) else 1/728
  have hW : W ⊆ S := filter_subset _ _
  have hZ : Z ⊆ W := filter_subset _ _
  have hw : ∀ p ∈ W, Wieferich p := fun _ h => (mem_filter.mp h).2
  have hm : 667 / 1000 < ∑ p ∈ W, c p := by
    apply pair_mass_required hS cov
    intro p h hw'
    have hd : squareOrder p ∣ coverPeriod S := dvd_lcm (f := squareOrder) h
    dsimp only [c]
    split
    · exact pairHits_cost hw'.1 hw'.2.1 hd _
    · exact pairHits_nonzero_cost hw' hd (by assumption)
  have he (p : ℕ) (h : p ∈ Z) : 2 ∣ squareOrder p := by
    obtain ⟨i, j, hh, _⟩ := exc p (hW (hZ h))
    obtain ⟨k, hk, _⟩ := pair_zero_half_period (hw p (hZ h)).1 (hw p (hZ h)).2.1
      (hh.trans (mem_filter.mp h).2)
    exact ⟨k, hk⟩
  have hi : Set.InjOn squareOrder ↑Z := by
    intro p ph q qh eq
    obtain ⟨i, j, hh, hu⟩ := exc p (hW (hZ ph))
    obtain ⟨k, hk, ha⟩ := pair_zero_half_period (hw p (hZ ph)).1 (hw p (hZ ph)).2.1
      (hh.trans (mem_filter.mp ph).2)
    have hq := hw q (hZ qh)
    have hz := (pair_zero_iff_half_period (i := i) (j := j) hq.1 hq.2.1).mpr
      ⟨k, eq.symm.trans hk, ha⟩
    exact (hu q (hW (hZ qh)) (hz.trans (mem_filter.mp qh).2.symm)).symm
  refine ⟨W, hW.trans sub, ?_, hw⟩
  apply pairCost_card hZ (fun p h => wieferich_order_lower (hw p h)) he hi _ _ hm
  · intro p h
    simp [c, (mem_filter.mp h).2]
  · intro p h hn
    have hn' : ¬ r p ≡ 0 [MOD p^2] := fun e => hn (mem_filter.mpr ⟨h, e⟩)
    simp [c, hn']

#print axioms pair_irredundant
#print axioms pairHits_nonzero_cost
#print axioms pair_mass_required
#print axioms pair_cover_many_wieferich

end Erdos11
end

@[expose] public section

namespace Erdos11
open Finset

theorem pair_cover_large_wieferich {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ W ⊆ P, 413 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  obtain ⟨W, sub, hcard, hw⟩ := pair_cover_many_wieferich hp hc
  let T := W \ {1093, 3511}
  refine ⟨T, sdiff_subset.trans sub, ?_, ?_⟩
  · have h := le_card_sdiff {1093, 3511} W
    have h2 : ({1093, 3511} : Finset ℕ).card = 2 := by decide
    change 413 ≤ (W \ {1093, 3511}).card
    omega
  · intro p h
    obtain ⟨hm, hn⟩ := mem_sdiff.mp h
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact ⟨hw p hm, wieferich_gt (hw p hm) hn.1 hn.2⟩

theorem pair_step_gt {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) : 10^4143 < d := by
  obtain ⟨P, hp, hdiv, r, hc⟩ := two_progression_cover hd ha h
  obtain ⟨W, sub, hW, hw⟩ := pair_cover_many_wieferich hp hc
  rw [show 4143 = ((415:ℕ) - 2) * 10 + 13 by decide]
  exact wieferich_step_gt_of_card hd hw (fun p h => hdiv p (sub h)) (by decide) hW

theorem pair_exists_of_step_le {a d : ℕ} (hd : 0 < d) (ha : Odd a) (he : d ≤ 10^4143) :
    ∃ t : ℕ, Two (a + d*t) := by
  by_contra! h
  exact he.not_gt (pair_step_gt hd ha h)

#print axioms pair_cover_large_wieferich
#print axioms pair_step_gt
#print axioms pair_exists_of_step_le

end Erdos11
end

@[expose] public section

open Finset Filter
namespace Erdos11

def pairedRun (n r : ℕ) : Prop :=
  (∀ j < r, ¬ worksAt n (2^j)) ∧ ∀ j, r ≤ j → j < 2*r → worksAt n (2^j)

theorem paired_run_frequently (r : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ pairedRun n r := by
  apply (binary_pattern_frequently (range (2*r)) (fun i => r ≤ i)).mono
  rintro n ⟨ho,h⟩
  exact ⟨ho, fun i hi he => hi.not_ge ((h i (mem_range.mpr (by omega))).mp he),
    fun j hj hu => (h j (mem_range.mpr hu)).mpr hj⟩

private theorem repeat_forces {n r i j p : ℕ} (hi : i < j) (hj : j < r)
    (ha : 2^i ≡ n [MOD p^2]) (hb : 2^j ≡ n [MOD p^2]) :
    ∃ k : ℕ, r ≤ k ∧ k < 2*r ∧ 2^k ≡ n [MOD p^2] := by
  let d := j-i
  have hd : 0 < d := Nat.sub_pos_of_lt hi
  have hstep (l : ℕ) : 2^(i+d*l) ≡ n [MOD p^2] := by
    induction l with
    | zero => simpa using ha
    | succ l ih =>
      have he := (hb.trans ha.symm).mul_right (2^(d*l))
      rw [← pow_add, ← pow_add] at he
      rw [Nat.mul_succ, show i+(d*l+d) = j + d*l by dsimp [d]; omega]
      exact he.trans ih
  refine ⟨_, ?_, ?_, hstep ((r-i)/d+1)⟩
  · have ht := Nat.mod_add_div (r-i) d
    have hl := Nat.mod_lt (r-i) hd
    rw [Nat.mul_succ]
    omega
  · have ht := Nat.mod_add_div (r-i) d
    have hl : d < r := by dsimp [d]; omega
    rw [Nat.mul_succ]
    omega

theorem run_no_repeat {n r p : ℕ} (hr : pairedRun n r) (hp : p.Prime)
    {i j : Fin r} (hi : 2^i.val ≡ n [MOD p^2]) (hj : 2^j.val ≡ n [MOD p^2]) :
    i = j := by
  have hlt {a b : Fin r} (h : a.val < b.val) (ha : 2^a.val ≡ n [MOD p^2])
      (hb : 2^b.val ≡ n [MOD p^2]) : False := by
    obtain ⟨k,hl,hu,hk⟩ := repeat_forces h b.isLt ha hb
    obtain ⟨s,hs,he⟩ := hr.2 k hl hu
    rw [he, Nat.right_modEq_add_iff, pow_two] at hk
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp hk
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hlt h hi hj).elim
  · exact Fin.ext h
  · exact (hlt h hj hi).elim

private theorem run_witnesses {n r : ℕ} (hr : pairedRun n r) (i : Fin r) :
    ∃ p : ℕ, p.Prime ∧ 2^i.val ≡ n [MOD p^2] := by
  obtain ⟨s,_,he⟩ := hr.2 r le_rfl (by have := i.isLt; omega)
  have hle : 2^i.val ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le).trans
    (he.symm ▸ Nat.le_add_left ..)
  have h : ¬ Squarefree (n - 2^i.val) :=
    fun hs => hr.1 i.val i.isLt ⟨_,hs,(Nat.sub_add_cancel hle).symm⟩
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,hp,(Nat.modEq_iff_dvd' hle).mpr (by rwa [pow_two])⟩

theorem run_distinct_primes {n r : ℕ} (hr : pairedRun n r) :
    ∃ f : Fin r → ℕ, Function.Injective f ∧
      ∀ i : Fin r, (f i).Prime ∧ 2^i.val ≡ n [MOD (f i)^2] := by
  choose f hf using run_witnesses hr
  refine ⟨f, ?_, hf⟩
  intro i j he
  exact run_no_repeat hr (hf i).1 (hf i).2 (he.symm ▸ (hf j).2)

theorem factorial_prime_product (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (P.card+1).factorial ≤ ∏ p ∈ P, p := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : P.Nonempty
    · obtain ⟨m,hm,hmax⟩ := exists_max_image P id h
      have hl : P.card+1 ≤ m := by
        have hs : P ⊆ Icc 2 m := fun p hx => mem_Icc.mpr ⟨(hp p hx).two_le,hmax p hx⟩
        have hb := card_le_card hs
        rw [Nat.card_Icc] at hb
        have := (hp m hm).two_le
        omega
      have hv := ih (P.erase m) (erase_ssubset hm)
        (fun q hq => hp q (mem_erase.mp hq).2)
      have hpos := card_pos.mpr h
      rw [card_erase_of_mem hm, Nat.sub_add_cancel hpos] at hv
      rw [Nat.factorial_succ, ← mul_prod_erase _ (fun p => p) hm]
      exact Nat.mul_le_mul hl hv
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem run_step {a d r : ℕ} (hd : 0 < d)
    (hf : ∀ t : ℕ, ∀ j < r, ¬ worksAt (a+d*t) (2^j))
    (hs : ∃ t : ℕ, ∀ j, r ≤ j → j < 2*r → worksAt (a+d*t) (2^j)) :
    (r+1).factorial^2 ≤ d := by
  obtain ⟨t,ht⟩ := hs
  have hr : pairedRun (a+d*t) r := ⟨hf t,ht⟩
  have hav : ∀ u : ℕ, Avoids (fun j : Fin r => 2^j.val) (a+d*u) :=
    fun u j k hk he => hf u j.val j.isLt ⟨k,hk,he⟩
  have hw := (avoids_progression_iff _ a hd).mp hav
  choose f hh using hw
  have hhit (j : Fin r) : 2^j.val ≡ a+d*t [MOD (f j)^2] := by
    have he : a+d*t ≡ a [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    exact (hh j).2.2.trans (he.of_dvd (hh j).2.1).symm
  have hinj : Function.Injective f := by
    intro i j he
    exact run_no_repeat hr (hh i).1 (hhit i) (he.symm ▸ hhit j)
  let P := univ.image f
  have hsize : P.card = r := by
    rw [show P = univ.image f from rfl, card_image_of_injOn hinj.injOn,card_univ,Fintype.card_fin]
  have hP (p : ℕ) (hm : p ∈ P) : p.Prime ∧ p^2 ∣ d := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact ⟨(hh j).1,(hh j).2.1⟩
  have hl := factorial_prime_product P (fun p hp => (hP p hp).1)
  rw [hsize] at hl
  have hdiv := prime_sq_product P (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2)
  rw [prod_pow] at hdiv
  exact (Nat.pow_le_pow_left hl 2).trans (Nat.le_of_dvd hd hdiv)

end Erdos11

#print axioms Erdos11.paired_run_frequently
#print axioms Erdos11.run_no_repeat
#print axioms Erdos11.run_distinct_primes
#print axioms Erdos11.factorial_prime_product
#print axioms Erdos11.run_step
end

@[expose] public section

open Finset Filter Topology
namespace Erdos11

def diagonalShift (g i : ℕ) : ℕ := 2^(i+1) + 2^(i+1+g)

def diagonalFailure (n : ℕ) : Prop :=
  Odd n ∧ Avoids (diagonalShift (oddGap n)) n

private theorem sparse_combine {S T U : ℕ → Prop} (h : ∀ n, S n → T n ∨ U n)
    (hT : Sparse T) (hU : Sparse U) : Sparse S := by
  classical
  intro k
  refine ((hT (2*k)).and (hU (2*k))).mono fun N hn => ?_
  have hcnt : countBelow S N ≤ countBelow T N + countBelow U N := by
    unfold countBelow
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro n hm
    obtain ⟨hr,hs⟩ := mem_filter.mp hm
    rcases h n hs with ht | hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,ht⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,hu⟩)
  have hmul := Nat.mul_le_mul_left k hcnt
  linarith only [hmul, hn.1, hn.2]

private theorem diagonal_progression {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, Avoids (diagonalShift (oddGap a)) (a+d*t)) :
    ∃ P, OddPrimes P ∧ 3 ∉ P ∧ ∃ c, ExponentCover P c := by
  let P := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d)
  have hp : OddPrimes P := fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2.1⟩
  have hh := (avoids_progression_iff _ a hd).mp h
  refine ⟨P.erase 3, (fun p hm => hp p (mem_erase.mp hm).2), notMem_erase _ _, ?_⟩
  apply diagonal_erase_three (r := fun _ => a) hp 1
  intro i
  obtain ⟨p,hprime,hdiv,hm⟩ := hh i
  have ho : Odd p := by
    apply hprime.odd_of_ne_two
    rintro rfl
    have hev : 2 ∣ diagonalShift (oddGap a) i :=
      dvd_add (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
      ((hm.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp hev)
  exact ⟨p, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv,
      hd.ne'⟩, ho, hdiv⟩, hm⟩

theorem diagonal_progression_of_cover {P : Finset ℕ} (hp : OddPrimes P) (h3 : 3 ∉ P)
    {c : ℕ → ℕ} (hc : ExponentCover P c) :
    ∃ a : ℕ, ¬3 ∣ a ∧ ProgressionAt diagonalFailure a := by
  obtain ⟨r,hr⟩ := (square_cover_iff_exponent_cover hp).mpr ⟨c,hc⟩
  have hcc : SquareCover (diagonalShift 1) P (fun p => r p * 3) := by
    intro i
    obtain ⟨p,hpm,h⟩ := hr (i+1)
    refine ⟨p,hpm,?_⟩
    rw [diagonalShift, pow_succ (2:ℕ) (i+1)]
    rw [show (2:ℕ)^(i+1)+2^(i+1)*2 = 2^(i+1)*3 by ring]
    exact h.mul_right 3
  let d := 4 * ∏ p ∈ P, p^2
  obtain ⟨a,ha,_,h⟩ := square_cover_progression hp hcc
  have hd : 0 < d := Nat.zero_lt_of_lt ha
  have hd3 : ¬3 ∣ d := by
    apply Nat.prime_three.coprime_iff_not_dvd.mp
    exact (show Nat.Coprime 3 4 by decide).mul_right
      (Nat.Coprime.prod_right fun p hm =>
        ((Nat.coprime_primes Nat.prime_three (hp p hm).1).mpr
          (fun he => h3 (he ▸ hm))).pow_right 2)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, ¬3 ∣ (a + d*j) := by
    by_cases h3a : 3 ∣ a
    · exact ⟨1,by rw [Nat.mul_one]; omega⟩
    · exact ⟨0,by simpa using h3a⟩
  refine ⟨a+d*j,hj,3*d,Nat.mul_pos (by decide) hd,fun t => ?_⟩
  have hg : ¬3 ∣ a+d*j+3*d*t := by
    have hdt : 3 ∣ 3*d*t := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    omega
  unfold diagonalFailure
  rw [oddGap, ite_eq_right (fun hh => hg hh.1),
    show a+d*j+3*d*t = a+d*(j+3*t) by ring]
  exact h (j+3*t)

theorem diagonal_density_iff :
    Tendsto (frequency diagonalFailure) atTop (𝓝 0) ↔
      ¬ ∃ P, OddPrimes P ∧ 3 ∉ P ∧ ∃ c, ExponentCover P c := by
  rw [← sparse_iff_tendsto_zero]
  constructor
  · rintro h ⟨P,hp,h3,c,hc⟩
    obtain ⟨a,_,ha⟩ := diagonal_progression_of_cover hp h3 hc
    exact sparse_no_progression h a ha
  · intro h
    refine sparse_combine ?_ (sparse_nonperiodic (diagonalShift 1))
      (sparse_nonperiodic (diagonalShift 3))
    rintro n ⟨ho,ha⟩
    have hn : ¬ProgressionAt (fun m => Odd m ∧ Avoids (diagonalShift (oddGap n)) m) n := by
      rintro ⟨d,hd,hp⟩
      exact h (diagonal_progression hd ho fun t => (hp t).2)
    have hgap : oddGap n = 1 ∨ oddGap n = 3 := by unfold oddGap; split <;> simp
    rcases hgap with hg | hg
    · rw [hg] at ha hn
      exact Or.inl ⟨ho,ha,hn⟩
    · rw [hg] at ha hn
      exact Or.inr ⟨ho,ha,hn⟩

theorem diagonal_of_one_density
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0)) :
    Tendsto (frequency diagonalFailure) atTop (𝓝 0) := by
  apply diagonal_density_iff.mpr
  rintro ⟨P,hp,_,c,hc⟩
  exact density_one_power_iff.mp h ⟨P,hp,c,hc⟩

theorem one_density_fiber
    (h : ¬Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0)) :
    ∃ S : Finset ℕ, 249 ≤ S.card ∧ ∀ p ∈ S, Wieferich p ∧ 100000 < p := by
  obtain ⟨P,hp,c,hc⟩ := not_not.mp (fun hn => h (density_one_power_iff.mpr hn))
  obtain ⟨S,_,hs,hw⟩ := cover_fiber_count hp hc
  exact ⟨S,hs,hw⟩

theorem diagonal_density_fiber
    (h : ¬Tendsto (frequency diagonalFailure) atTop (𝓝 0)) :
    ∃ S : Finset ℕ, 314 ≤ S.card ∧ ∀ p ∈ S, Wieferich p ∧ 100000 < p := by
  obtain ⟨P,hp,h3,c,hc⟩ := not_not.mp (fun hn => h (diagonal_density_iff.mpr hn))
  obtain ⟨S,_,hs,hw⟩ := cover_without_three_fiber_count hp h3 hc
  exact ⟨S,hs,hw⟩

end Erdos11

#print axioms Erdos11.diagonal_progression_of_cover
#print axioms Erdos11.diagonal_density_iff
#print axioms Erdos11.diagonal_of_one_density
#print axioms Erdos11.one_density_fiber
#print axioms Erdos11.diagonal_density_fiber
end

@[expose] public section

open Finset Filter
namespace Erdos11

def powerRun (n K B : ℕ) : Prop :=
  ∃ a L : ℕ, B < a ∧ B < L ∧ ∀ i < K, worksAt n (2^(a+i*L))

def powerGrid (n K B : ℕ) : Prop :=
  ∃ a b L : ℕ, B < a ∧ B < L ∧ a+K*L < b ∧
    ∀ i < K, ∀ j < K, worksAt n (2^(a+i*L) + 2^(b+j*L))

private theorem shifted_period (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (B : ℕ) :
    ∃ L : ℕ, B < L ∧ ∀ e H : ℕ, ∃ a, H < a ∧ ∀ i p : ℕ, p ∈ P → Odd p →
      2 ^ (a+i*L) ≡ 2 ^ e [MOD p^2] := by
  let Q := P.filter Odd
  have hq : OddPrimes Q := fun p ph => ⟨hp p (mem_filter.mp ph).1, (mem_filter.mp ph).2⟩
  have hd : 0 < coverPeriod Q := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p ph => (squareOrder_pos (hq p ph).1 (hq p ph).2).ne')
  let L := (B+1)*coverPeriod Q
  have hl : B < L := Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ hd)
  refine ⟨L, hl, ?_⟩
  intro e H
  refine ⟨e+(H+1)*L, ?_, ?_⟩
  · exact (Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ (by omega : 0 < L))).trans_le
      (Nat.le_add_left ..)
  intro i p ph ho
  have ht : squareOrder p ∣ L :=
    (dvd_lcm (s := Q) (f := squareOrder) (mem_filter.mpr ⟨ph,ho⟩)).trans (dvd_mul_left ..)
  apply (pow_two_modEq_iff (hp p ph) ho _ _).mpr
  rw [add_assoc, ← add_mul]
  exact Nat.add_modEq_left_iff.mpr (ht.trans (dvd_mul_left ..))

private theorem avoid_shift {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {n s t : ℕ} (hn : Odd n) (hs : Even s) (hw : worksAt n t)
    (he : ∀ p ∈ P, Odd p → s ≡ t [MOD p^2]) :
    ∀ p ∈ P, ¬ s ≡ n [MOD p^2] := by
  intro p ph hm
  by_cases h : p = 2
  · subst p
    have hd := (hm.dvd_iff (by decide : 2 ∣ 2^2)).mp (even_iff_two_dvd.mp hs)
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hn) hd
  obtain ⟨k,hk,rfl⟩ := hw
  have hmod := (he p ph ((hp p ph).odd_of_ne_two h)).symm.trans hm
  rw [Nat.right_modEq_add_iff] at hmod
  exact Nat.squarefree_iff_prime_squarefree.mp hk p (hp p ph) (by rwa [← pow_two])

theorem local_power_run (K B : ℕ) :
    LocalPatterns K (fun n => Odd n ∧ One n) (fun n => powerRun n K B) := by
  rintro n ⟨hn,k,e,hk,eq⟩ P hp
  obtain ⟨L,hL,h⟩ := shifted_period P hp B
  obtain ⟨a,ha,he⟩ := h e B
  let F (i : ℕ) := 2^(a+i*L)
  refine ⟨(range K).image F, card_image_le.trans (card_range _).le, ?_, ?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact avoid_shift hp hn (even_two.pow_of_ne_zero (by omega))
      (show worksAt n (2^e) from ⟨k,hk,eq⟩) (he i)
  · intro m hm
    exact ⟨a,L,ha,hL,fun i hi => hm _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)⟩

theorem local_power_grid (K B : ℕ) :
    LocalPatterns (K^2) (fun n => Odd n ∧ Two n) (fun n => powerGrid n K B) := by
  rintro n ⟨hn,k,e,f,hk,eq⟩ P hp
  obtain ⟨L,hL,h⟩ := shifted_period P hp B
  obtain ⟨a,ha,he⟩ := h e B
  obtain ⟨b,hb,hf⟩ := h f (a+K*L)
  let F (u : ℕ × ℕ) := 2^(a+u.1*L)+2^(b+u.2*L)
  refine ⟨(range K ×ˢ range K).image F, card_image_le.trans ?_, ?_, ?_⟩
  · simp [pow_two]
  · intro s hs
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hs
    have hu : Even (2^(a+i*L)+2^(b+j*L)) :=
      (even_two.pow_of_ne_zero (by omega)).add (even_two.pow_of_ne_zero (by omega))
    exact avoid_shift hp hn hu (show worksAt n (2^e+2^f) from
      ⟨k,hk,eq.trans (add_assoc ..)⟩) (fun p ph ho => (he i p ph ho).add (hf j p ph ho))
  · intro m hm
    refine ⟨a,b,L,ha,hL,hb,?_⟩
    intro i hi j hj
    exact hm _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩)

theorem sparse_without_run (K B : ℕ) :
    Sparse (fun n => (Odd n ∧ One n) ∧ ¬powerRun n K B) :=
  (local_power_run K B).sparse

theorem sparse_without_grid (K B : ℕ) :
    Sparse (fun n => (Odd n ∧ Two n) ∧ ¬powerGrid n K B) :=
  (local_power_grid K B).sparse

#print axioms local_power_run
#print axioms local_power_grid
#print axioms sparse_without_run
#print axioms sparse_without_grid

end Erdos11
end

@[expose] public section
open Finset Filter
namespace Erdos11

def fewWieferichSquares (d r : ℕ) : Prop :=
  ∀ W : Finset ℕ, (∀ p ∈ W, Wieferich p) → (∀ p ∈ W, p^2 ∣ d) → W.card < r

variable {a d r : ℕ}

theorem fewWieferichSquares_of_bound (hd : 0 < d) (hr : 2 ≤ r)
    (hb : d ≤ 10^((r-2)*10+13)) : fewWieferichSquares d r := by
  intro W hw hdiv
  by_contra! h
  exact hb.not_gt (wieferich_step_gt_of_card hd hw hdiv hr h)

theorem one_even_index (hd : 0 < d) (ha : Odd a) (hf : fewWieferichSquares d 243) :
    ∃ t : ℕ, One (a+2*d*t) := by
  by_contra! h
  have hd' : 0 < 2*d := by positivity
  have hn : ∀ t : ℕ, Avoids (fun j : ℕ => 2^(j+1)) (a+2*d*t) :=
    fun t j k hk eq => h t ⟨k,j+1,hk,eq⟩
  have hh := (avoids_progression_iff _ a hd').mp hn
  let P := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d)
  have hp : OddPrimes P := fun p ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1, (mem_filter.mp ph).2.1⟩
  have hc : SquareCover (fun j : ℕ => 2^j) P (fun p => (a+p^2)/2) := by
    intro j
    obtain ⟨p, hpr, hdiv, hm⟩ := hh j
    have ho : Odd p := by
      apply hpr.odd_of_ne_two
      rintro rfl
      exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
        ((hm.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp (dvd_pow_self 2 (Nat.succ_ne_zero j)))
    have ho2 : Odd (p^2) := ho.pow
    have hdiv' : p^2 ∣ d := ho2.coprime_two_right.dvd_of_dvd_mul_left hdiv
    have hpd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv'
    refine ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hpd,hd.ne'⟩,ho,hdiv'⟩,?_⟩
    apply Nat.ModEq.cancel_left_of_coprime ho2.coprime_two_right
    rw [Nat.mul_div_cancel' (ha.add_odd ho2).two_dvd, ← pow_succ']
    exact Nat.modEq_add_modulus_iff.mpr hm
  obtain ⟨c,he⟩ := (square_cover_iff_exponent_cover hp).mp ⟨_,hc⟩
  obtain ⟨W,sub,hW,hw⟩ := cover_many_wieferich hp he
  exact hW.not_gt (hf W hw fun p ph => (mem_filter.mp (sub ph)).2.2)

theorem two_even_index (hd : 0 < d) (ha : Odd a) (hf : fewWieferichSquares d 415) :
    ∃ t : ℕ, Two (a+2*d*t) := by
  by_contra! h
  obtain ⟨P,hp,hdiv,_,hc⟩ := two_progression_cover (by positivity : 0 < 2*d) ha h
  obtain ⟨W,sub,hW,hw⟩ := pair_cover_many_wieferich hp hc
  apply hW.not_gt
  refine hf W hw ?_
  intro p ph
  have ho : Odd (p^2) := (hw p ph).2.1.pow
  exact ho.coprime_two_right.dvd_of_dvd_mul_left (hdiv p (sub ph))

theorem frequent_from_seed {S G : ℕ → Prop} {M : ℕ}
    (hd : 0 < d) (ha : Odd a) (e : ∃ t, S (a+2*d*t))
    (h : LocalPatterns M (fun n => Odd n ∧ S n) G) :
    ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ G (a+d*t) := by
  obtain ⟨t, hS⟩ := e
  have ho : Odd (a+2*d*t) := ha.add_even ((even_two.mul_right d).mul_right t)
  have hf := h.frequently ⟨ho,hS⟩ (by positivity : 0 < 2*d)
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i,hi,hg⟩ := frequently_atTop.mp hf N
  refine ⟨2*(t+i), by omega, ?_⟩
  rw [show a+d*(2*(t+i)) = (a+2*d*t)+2*d*i by ring]
  exact ⟨ho.add_even ((even_two.mul_right d).mul_right i),hg⟩

theorem frequent_run_of_few (hd : 0 < d) (ha : Odd a) (hf : fewWieferichSquares d 243)
    (K B : ℕ) : ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerRun (a+d*t) K B :=
  frequent_from_seed hd ha (one_even_index hd ha hf) (local_power_run K B)

theorem frequent_grid_of_few (hd : 0 < d) (ha : Odd a) (hf : fewWieferichSquares d 415)
    (K B : ℕ) : ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerGrid (a+d*t) K B :=
  frequent_from_seed hd ha (two_even_index hd ha hf) (local_power_grid K B)

theorem frequent_run_of_step (hd : 0 < d) (ha : Odd a) (hb : d ≤ 10^2423) (K B : ℕ) :
    ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerRun (a+d*t) K B := by
  rw [show 2423 = ((243:ℕ) - 2)*10+13 by decide] at hb
  exact frequent_run_of_few hd ha (fewWieferichSquares_of_bound hd (by decide) hb) K B

theorem frequent_grid_of_step (hd : 0 < d) (ha : Odd a) (hb : d ≤ 10^4143) (K B : ℕ) :
    ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerGrid (a+d*t) K B := by
  rw [show 4143 = ((415:ℕ) - 2)*10+13 by decide] at hb
  exact frequent_grid_of_few hd ha (fewWieferichSquares_of_bound hd (by decide) hb) K B

#print axioms fewWieferichSquares_of_bound
#print axioms one_even_index
#print axioms two_even_index
#print axioms frequent_from_seed
#print axioms frequent_run_of_few
#print axioms frequent_grid_of_few
#print axioms frequent_run_of_step
#print axioms frequent_grid_of_step

end Erdos11
end
