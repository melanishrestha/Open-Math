module

public import Pairs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial Finset
namespace Erdos11

variable {p : ℕ} [Fact p.Prime]

private abbrev red (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)

private theorem drop_p (x : ZMod (p^2)) :
    (p : ZMod (p^2)) * x = 0 ↔ red p x = 0 := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff,
    pow_two, Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos]

private theorem drop_Cp {f g : (ZMod (p^2))[X]}
    (h : C (p : ZMod (p^2)) * f = C (p : ZMod (p^2)) * g) :
    f.map (red p) = g.map (red p) := by
  apply sub_eq_zero.mp
  rw [← Polynomial.map_sub]
  have hh : C (p : ZMod (p^2)) * (f - g) = 0 := by rw [mul_sub, h, sub_self]
  ext i
  rw [coeff_map, coeff_zero, ← drop_p, ← coeff_C_mul, hh, coeff_zero]

private theorem deg_Y (r : ZMod p) : (C r - X).natDegree ≤ 1 := by
  simpa using natDegree_sub_le (C r) X

private theorem lift_log (z : ZMod (p^2)) :
    let r := red p z
    ∃ L : (ZMod p)[X], L.natDegree ≤ p ∧
      (C r - X) * derivative L = C r * (1 - X^(p-1)) ∧
      ∀ x : ZMod (p^2), x ^ p = x → (z - x) ^ p = z - x →
        ∀ y : ZMod (p^2), y ^ p = y → (z - y) ^ p = z - y →
          L.eval (red p x) = L.eval (red p y) := by
  let : Fact (1 < p^2) := ⟨Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt⟩
  let H : (ZMod (p^2))[X] := C (z^p) - X^p - (C z - X)^p
  have hzero : H.map (red p) = 0 := by
    simp only [H, Polynomial.map_sub, Polynomial.map_pow, map_C, map_X, map_pow,
      sub_pow_char, sub_self]
  have hdiv : C (p : ZMod (p^2)) ∣ H := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (H.coeff i)
    have hd : red p (H.coeff i) = 0 := by rw [← coeff_map, hzero, coeff_zero]
    rw [← hn, map_natCast, ZMod.natCast_eq_zero_iff] at hd
    rw [← hn]
    exact Nat.cast_dvd_cast hd
  obtain ⟨G,hG⟩ := hdiv
  refine ⟨G.map (red p), ?_, ?_, ?_⟩
  · have hd : H.natDegree ≤ p := by
      dsimp only [H]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply (natDegree_sub_le _ _).trans
        simp only [natDegree_C, natDegree_X_pow, max_eq_right (Nat.zero_le _), le_refl]
      apply natDegree_pow_le.trans
      have hY : (C z - X).natDegree ≤ 1 := by simpa using natDegree_sub_le (C z) X
      simpa using Nat.mul_le_mul_left p hY
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_map, ← drop_p, ← coeff_C_mul, ← hG]
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  · have e : C (p : ZMod (p^2)) * derivative G =
        C (p : ZMod (p^2)) * ((C z - X)^(p-1) - X^(p-1)) := by
      rw [← derivative_C_mul, ← hG]
      simp only [H, derivative_sub, derivative_C, derivative_X, derivative_pow]
      ring
    have e' := drop_Cp e
    rw [derivative_map, e', Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_sub, map_C, map_X, mul_sub, ← pow_succ']
    have hp := (Fact.out : p.Prime).pos
    rw [Nat.sub_add_cancel hp, sub_pow_char, ← C_pow, ZMod.pow_card]
    have hX : (X : (ZMod p)[X])^p = X * X^(p-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    rw [hX]
    ring
  · intro x hx hx' y hy hy'
    rw [eval_map_apply, eval_map_apply, ← sub_eq_zero, ← map_sub, ← drop_p, mul_sub]
    have he (x : ZMod (p^2)) (hx : x^p = x) (hx' : (z-x)^p = z-x) :
        (p : ZMod (p^2)) * G.eval x = z^p-z := by
      have hh := congrArg (eval x) hG
      simp only [H, eval_sub, eval_C, eval_pow, eval_X, hx, hx', eval_mul] at hh
      rw [← hh]
      ring
    rw [he x hx hx', he y hy hy', sub_self]

private noncomputable def shiftD (r b : ZMod p) (f : (ZMod p)[X]) :=
  (C r - X) * derivative f + C b * f

private noncomputable def testD (r : ZMod p) :
    List (ZMod p) → (ZMod p)[X] → ZMod p
  | [], f => f.eval 0
  | b::bs, f => testD r bs (shiftD r b f)

private theorem testD_add (r : ZMod p) (l : List (ZMod p)) (f g : (ZMod p)[X]) :
    testD r l (f + g) = testD r l f + testD r l g := by
  induction l generalizing f g with
  | nil => simp [testD]
  | cons b bs ih =>
    simp only [testD]
    rw [← ih]
    congr 1
    simp only [shiftD, map_add]
    ring

private theorem testD_mul (r : ZMod p) (l : List (ZMod p)) (c : ZMod p) (f : (ZMod p)[X]) :
    testD r l (C c * f) = c * testD r l f := by
  induction l generalizing f with
  | nil => simp [testD]
  | cons b bs ih =>
    simp only [testD]
    rw [← ih]
    congr 1
    rw [shiftD, shiftD, derivative_C_mul]
    ring

private theorem testD_zero (r : ZMod p) (l : List (ZMod p)) (f : (ZMod p)[X])
    (hf : X^(l.length + 1) ∣ f) : testD r l f = 0 := by
  induction l generalizing f with
  | nil =>
    obtain ⟨g, rfl⟩ := hf
    simp [testD]
  | cons b bs ih =>
    rw [testD]
    apply ih
    obtain ⟨g, rfl⟩ := hf
    simp only [List.length_cons, shiftD, derivative_mul, derivative_pow_succ, derivative_X]
    refine ⟨(C r - X) * (C (((bs.length+1 : ℕ) : ZMod p) + 1) * g + X * derivative g) + C b * X * g, ?_⟩
    ring

private theorem testD_sum {I : Type} (r : ZMod p) (l : List (ZMod p))
    (s : Finset I) (f : I → (ZMod p)[X]) :
    testD r l (∑ i ∈ s, f i) = ∑ i ∈ s, testD r l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using testD_zero r l 0 (dvd_zero _)
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, testD_add, ih]

private theorem Y_derivative (r : ZMod p) (n : ℕ) :
    (C r - X) * derivative ((C r - X)^n) = -C (n : ZMod p) * (C r - X)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, derivative_sub, derivative_C, derivative_X, Nat.cast_succ]
    ring

private theorem testD_power {r : ZMod p} (hr : r ≠ 0) {L : (ZMod p)[X]}
    (hL : (C r - X) * derivative L = C r * (1 - X^(p-1)))
    (l : List (ZMod p)) (hl : l.length < p) (n d : ℕ)
    (hd : d ≤ l.count (n : ZMod p)) :
    testD r l ((C r-X)^n * L^d) ≠ 0 ↔ d = l.count (n : ZMod p) := by
  induction l generalizing d with
  | nil =>
    have hd' : d = 0 := Nat.eq_zero_of_le_zero hd
    simp [testD, hd', hr]
  | cons b bs ih =>
    have hbs : bs.length < p := by simp at hl; omega
    have hshift : shiftD r b ((C r - X)^n) = C (b - n) * (C r - X)^n := by
      rw [shiftD, Y_derivative, map_sub]
      ring
    cases d with
    | zero =>
      rw [pow_zero, mul_one, testD, hshift, testD_mul]
      by_cases h : b = (n : ZMod p)
      · simp [h]
      rw [List.count_cons_of_ne h, mul_ne_zero_iff, and_iff_right (sub_ne_zero.mpr h)]
      simpa only [pow_zero, mul_one] using ih hbs 0 (Nat.zero_le _)
    | succ d =>
      let g := (C r - X)^n * L^d
      let f := (C r - X)^n * L^(d+1)
      let c : ZMod p := (d+1 : ℕ) * r
      have hform : shiftD r b f =
          C (b - n) * f + C c * g + X^(p-1) * (-C c * g) := by
        have hder : (C r - X) * derivative (L^(d+1)) =
            C c * L^d * (1 - X^(p-1)) := by
          rw [derivative_pow_succ]
          dsimp only [c]
          rw [Nat.cast_succ, map_mul]
          calc
            _ = C (↑d+1) * L^d * ((C r-X) * derivative L) := by ring
            _ = _ := by rw [hL]; ring
        dsimp only [f,g]
        rw [shiftD, derivative_mul, map_sub]
        calc
          _ = ((C r-X)*derivative ((C r-X)^n)) * L^(d+1)
              + (C r-X)^n * ((C r-X)*derivative (L^(d+1)))
              + C b * ((C r-X)^n * L^(d+1)) := by ring
          _ = _ := by rw [Y_derivative, hder]; ring
      have htail : testD r bs (X^(p-1) * (-C c * g)) = 0 := by
        apply testD_zero
        exact dvd_mul_of_dvd_left (pow_dvd_pow X (by simp at hl; omega)) _
      have dc := List.count_le_length (a := (n : ZMod p)) (l := b::bs)
      have hc : c ≠ 0 := by
        apply mul_ne_zero _ hr
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos d) ((hd.trans dc).trans_lt hl)
      change testD r (b::bs) f ≠ 0 ↔ _
      rw [testD, hform, testD_add, htail, add_zero, testD_add, testD_mul, testD_mul]
      by_cases h : b = (n : ZMod p)
      · subst b
        rw [List.count_cons_self] at hd ⊢
        rw [sub_self, zero_mul, zero_add, mul_ne_zero_iff, and_iff_right hc, Nat.succ.injEq]
        exact ih hbs d (Nat.succ_le_succ_iff.mp hd)
      rw [List.count_cons_of_ne h] at hd ⊢
      have hg : testD r bs g = 0 :=
        not_ne_iff.mp fun he => (Nat.ne_of_lt hd) ((ih hbs d (Nat.le_of_lt hd)).mp he)
      rw [hg, mul_zero, add_zero, mul_ne_zero_iff, and_iff_right (sub_ne_zero.mpr h)]
      exact ih hbs (d+1) hd

omit [Fact p.Prime] in
private theorem separation_list {J : Type} [Fintype J] (w : J → ZMod p)
    (hw : Function.Injective w) {D : ℕ} (j : J) (d : Fin D) :
    ∃ l : List (ZMod p), l.length < Fintype.card J * D ∧ l.count (w j) = d.val ∧
      ∀ i, i ≠ j → l.count (w i) = D := by
  classical
  have build (s : Finset J) :
      ∃ l : List (ZMod p), l.length = s.card * D ∧
        ∀ i, l.count (w i) = if i ∈ s then D else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | @insert k s hk ih =>
      obtain ⟨l,hl,hc⟩ := ih
      refine ⟨List.replicate D (w k) ++ l, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, hl, card_insert_of_notMem hk, Nat.succ_mul,
          add_comm]
      intro i
      by_cases hi : k = i
      · subst i
        simp [hc, hk]
      simp [List.count_replicate, hw.ne hi, hc, Ne.symm hi]
  obtain ⟨l,hl,hc⟩ := build (univ.erase j)
  refine ⟨List.replicate d.val (w j) ++ l, ?_, by simp [hc], ?_⟩
  · rw [List.length_append, List.length_replicate, hl, ← card_univ,
      ← card_erase_add_one (mem_univ j), Nat.succ_mul, add_comm]
    exact Nat.add_lt_add_left d.isLt _
  intro i hi
  simp [List.count_replicate, hw.ne hi.symm, hc, hi]

private theorem independent_block {r : ZMod p} (hr : r ≠ 0) {L : (ZMod p)[X]}
    (hL : (C r - X) * derivative L = C r * (1 - X^(p-1)))
    {J : Type} [Fintype J] (n : J → ℕ) (hn : Function.Injective (fun j => (n j : ZMod p)))
    {D t : ℕ} (ht : Fintype.card J * D ≤ t) (htp : t ≤ p)
    (c : J × Fin D → ZMod p)
    (he : X^t ∣ ∑ z : J × Fin D, C (c z) * ((C r - X)^(n z.1) * L^z.2.val)) :
    ∀ z, c z = 0 := by
  classical
  rintro ⟨j,d⟩
  by_contra hd
  let T := univ.filter (fun k : Fin D => c (j,k) ≠ 0)
  obtain ⟨b,hb,hmax⟩ := exists_max_image T Fin.val ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  obtain ⟨l,hl,hc,ho⟩ := separation_list _ hn j b
  have ht' := hl.trans_le ht
  have hp := ht'.trans_le htp
  have H := testD_zero r l _ (dvd_trans (pow_dvd_pow X ht') he)
  rw [testD_sum, sum_eq_single (j,b)] at H
  · rw [testD_mul] at H
    exact (mul_ne_zero (mem_filter.mp hb).2
      ((testD_power hr hL l hp (n j) b.val hc.ge).mpr hc.symm)) H
  · rintro ⟨i,k⟩ _ hi
    rw [testD_mul]
    by_cases h : c (i,k) = 0
    · rw [h,zero_mul]
    have lt : k.val < l.count (n i : ZMod p) := by
      by_cases e : i = j
      · subst i
        rw [hc]
        exact lt_of_le_of_ne (hmax k (mem_filter.mpr ⟨mem_univ _,h⟩))
          (fun he => hi (Prod.ext rfl (Fin.ext he)))
      rw [ho i e]
      exact k.isLt
    exact mul_eq_zero_of_right _ (not_ne_iff.mp fun hh =>
      lt.ne ((testD_power hr hL l hp (n i) k.val lt.le).mp hh))
  · exact fun h => False.elim (h (mem_univ _))

private noncomputable def col {J : Type} {D : ℕ} (t : ℕ)
    (r : ZMod p) (L : (ZMod p)[X]) (n : J → ℕ) (i : ℕ) (z : J × Fin D) :=
  X^(i*t) * ((C r-X)^(n z.1) * L^z.2.val)

private theorem independent_cols {r : ZMod p} (hr : r ≠ 0) {L : (ZMod p)[X]}
    (hL : (C r - X) * derivative L = C r * (1 - X^(p-1)))
    {J : Type} [Fintype J] (n : J → ℕ) (hn : Function.Injective (fun j => (n j : ZMod p)))
    {H D t : ℕ} (ht : Fintype.card J * D ≤ t) (htp : t ≤ p)
    (c : Fin H × J × Fin D → ZMod p)
    (he : (∑ z : Fin H × J × Fin D, C (c z) * col t r L n z.1.val z.2) = 0) :
    ∀ z, c z = 0 := by
  classical
  let B := fun i : Fin H =>
    ∑ z : J × Fin D, C (c (i,z)) * ((C r - X)^(n z.1) * L^z.2.val)
  have e : (∑ i : Fin H, X^(i.val*t) * B i) = 0 := by
    rw [Fintype.sum_prod_type] at he
    convert he using 1
    refine sum_congr rfl fun i _ => ?_
    simp only [B, mul_sum, col]
    exact sum_congr rfl fun j _ => by ring
  rintro ⟨i,z⟩
  by_contra hne
  let T := univ.filter (fun k : Fin H => B k ≠ 0)
  have hne' : B i ≠ 0 := by
    intro h
    exact hne (independent_block hr hL n hn ht htp (fun z => c (i,z))
      (show X^t ∣ B i by rw [h]; exact dvd_zero _) z)
  obtain ⟨k,hk,hmin⟩ := exists_min_image T Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,hne'⟩⟩
  have hdiv : X^((k.val+1)*t) ∣ ∑ j ∈ univ.erase k, X^(j.val*t) * B j := by
    refine Finset.dvd_sum fun j hj => ?_
    by_cases hz : B j = 0
    · rw [hz,mul_zero]; exact dvd_zero _
    have hlt : k.val < j.val := lt_of_le_of_ne (hmin j (mem_filter.mpr ⟨mem_univ _,hz⟩))
      (fun h => (mem_erase.mp hj).1 (Fin.ext h.symm))
    exact dvd_mul_of_dvd_left (pow_dvd_pow X (Nat.mul_le_mul_right _ hlt)) _
  rw [← add_sum_erase _ _ (mem_univ k)] at e
  rw [eq_neg_of_add_eq_zero_right e, dvd_neg, Nat.succ_mul, pow_add] at hdiv
  have hi : X^t ∣ B k := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hdiv
  have hall := independent_block hr hL n hn ht htp (fun z => c (k,z)) hi
  apply (mem_filter.mp hk).2
  exact sum_eq_zero fun z _ => by rw [hall z, map_zero, zero_mul]

private noncomputable def act (r : ZMod p) (f : (ZMod p)[X]) :=
  X * (C r - X) * derivative f

private noncomputable def jet (r : ZMod p) : ℕ → (ZMod p)[X] → (ZMod p)[X]
  | 0, f => f
  | k+1, f => jet r k (act r f)

private theorem jet_add (r : ZMod p) (k : ℕ) (f g : (ZMod p)[X]) :
    jet r k (f+g) = jet r k f + jet r k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [jet]
    rw [← ih]
    congr 1
    rw [act,act,act,map_add,mul_add]

private theorem jet_sub (r : ZMod p) (k : ℕ) (f g : (ZMod p)[X]) :
    jet r k (f-g) = jet r k f - jet r k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [jet]
    rw [← ih]
    congr 1
    rw [act,act,act,map_sub,mul_sub]

private theorem jet_mul (r : ZMod p) (k : ℕ) (c f : (ZMod p)[X]) (hc : derivative c = 0) :
    jet r k (c*f) = c * jet r k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [jet]
    rw [← ih]
    congr 1
    rw [act,act,derivative_mul,hc]
    ring

private theorem jet_sum {I : Type} (r : ZMod p) (k : ℕ) (s : Finset I)
    (f : I → (ZMod p)[X]) :
    jet r k (∑ i ∈ s, f i) = ∑ i ∈ s, jet r k (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [jet]
    rw [← ih]
    simp only [act, map_sum, mul_sum]

private theorem jet_dvd {x r : ZMod p} (hx : x ≠ 0) (hy : r-x ≠ 0)
    {m : ℕ} (hm : m ≤ p) (f : (ZMod p)[X])
    (h : ∀ k < m, (jet r k f).eval x = 0) :
    (X-C x)^m ∣ f := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have he := h 0 (Nat.zero_lt_succ m)
    change f.eval x = 0 at he
    by_cases hm0 : m = 0
    · rw [hm0,pow_one]
      exact dvd_iff_isRoot.mpr (IsRoot.def.mpr he)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hd := ih (by omega) (act r f) fun k hk => h (k+1) (Nat.succ_lt_succ hk)
    obtain ⟨g,rfl⟩ := ih (by omega) f fun k hk => h k (by omega)
    let q := (X - C x)
    have e : act r (q^(n+1) * g) =
        q^n * (X * (C r - X) * (C ((n : ZMod p)+1) * g + q * derivative g)) := by
      rw [act,derivative_mul,derivative_pow_succ,show derivative q = 1 by simp [q]]
      ring
    rw [e, pow_succ] at hd
    have hq := (mul_dvd_mul_iff_left (pow_ne_zero n (X_sub_C_ne_zero x))).mp hd
    have hev := IsRoot.def.mp (dvd_iff_isRoot.mp hq)
    simp only [eval_mul, eval_X, eval_sub, eval_C, eval_add, q, sub_self, zero_mul, add_zero] at hev
    have hn : (↑n + 1 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hm
    have hg := (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (mul_ne_zero hx hy))).resolve_left hn
    rw [pow_succ]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (IsRoot.def.mpr hg))

private theorem jet_count {r : ZMod p} {m : ℕ} (hm : m ≤ p)
    (S : Finset (ZMod p)) (f : (ZMod p)[X]) (hf : f ≠ 0)
    (hs : ∀ x ∈ S, x ≠ 0 ∧ r-x ≠ 0)
    (h : ∀ k < m, ∀ x ∈ S, (jet r k f).eval x = 0) :
    S.card * m ≤ f.natDegree := by
  have hmon : ∀ x ∈ S, ((X-C x)^m).Monic := fun x _ => (monic_X_sub_C _).pow m
  have hd : (∏ x ∈ S, (X-C x)^m) ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))).pow
    intro x h'
    exact jet_dvd (hs x h').1 (hs x h').2 hm f fun k hk => h k hk x h'
  have hb := (monic_prod_of_monic S _ hmon).natDegree_le_of_dvd hf hd
  rw [natDegree_prod_of_monic S _ hmon] at hb
  simpa [(monic_X_sub_C _).natDegree_pow] using hb

private theorem act_mul (r : ZMod p) (f g : (ZMod p)[X]) :
    act r (f*g) = act r f * g + f * act r g := by
  rw [act,act,act,derivative_mul]
  ring

private theorem act_pow (r : ZMod p) (f : (ZMod p)[X]) (d : ℕ) :
    act r (f^d) = C (d : ZMod p) * f^(d-1) * act r f := by
  rw [act,act,derivative_pow]
  ring

private theorem act_X (r : ZMod p) (i : ℕ) :
    act r (X^i) = C (i : ZMod p) * (C r-X) * X^i := by
  cases i with
  | zero => simp [act]
  | succ i =>
    rw [act, derivative_pow_succ, derivative_X, Nat.cast_succ]
    ring

private theorem act_Y (r : ZMod p) (n : ℕ) :
    act r ((C r-X)^n) = -(C (n : ZMod p) * X) * (C r-X)^n := by
  rw [act, mul_assoc, Y_derivative]
  ring

private theorem act_L {r : ZMod p} {L : (ZMod p)[X]}
    (hL : (C r - X) * derivative L = C r * (1 - X^(p-1))) :
    act r L = C r * (X - X^p) := by
  rw [act,mul_assoc,hL]
  have he : (X : (ZMod p)[X])^p = X * X^(p-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [he]
  ring

private theorem act_degree (r : ZMod p) (f : (ZMod p)[X]) :
    (act r f).natDegree ≤ f.natDegree+1 := by
  by_cases h : f.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero h
    rw [act, he, derivative_C, mul_zero]
    simp
  have hb := natDegree_derivative_lt h
  have ha := (natDegree_mul_le (p := X) (q := C r-X)).trans (Nat.add_le_add
    natDegree_X.le (deg_Y r))
  apply (natDegree_mul_le (p := X*(C r-X)) (q := derivative f)).trans
  omega

private theorem act_inner_degree (r : ZMod p) (i n : ℕ) (f : (ZMod p)[X]) :
    (act r f + (C (i : ZMod p) * (C r-X) - C (n : ZMod p) * X)*f).natDegree
      ≤ f.natDegree+1 := by
  apply (natDegree_add_le _ _).trans
  refine max_le (act_degree r f) (natDegree_mul_le.trans ?_)
  have hdeg : (C (i : ZMod p) * (C r-X) - C (n : ZMod p) * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le ..).trans (deg_Y _))
      ((natDegree_C_mul_le ..).trans natDegree_X.le)
  omega

private theorem jet_small {r : ZMod p} {L : (ZMod p)[X]}
    (hL : (C r - X) * derivative L = C r * (1 - X^(p-1)))
    {S : Finset (ZMod p)} {t : ℕ} {c : ZMod p}
    (k i b a d : ℕ) (P : (ZMod p)[X])
    (hs : ∀ x ∈ S, x ^ t = 1 ∧ (r-x)^t = 1 ∧ (L.eval x = c ∨ d = 0)) :
    ∃ F : (ZMod p)[X], F.natDegree ≤ P.natDegree + a + k ∧
      ∀ x ∈ S, (jet r k (P * (X^(i*t) * ((C r-X)^(b*t+a) * L^d)))).eval x = F.eval x := by
  induction k generalizing d P with
  | zero =>
    refine ⟨C (c^d) * (P * (C r - X)^a), ?_, ?_⟩
    · apply (natDegree_C_mul_le ..).trans
      apply natDegree_mul_le.trans
      have hd := natDegree_pow_le (p := C r-X) (n := a)
      have hl := Nat.mul_le_mul_left a (deg_Y r)
      omega
    intro x hx
    obtain ⟨hx',hy,hz⟩ := hs x hx
    have he : L.eval x ^ d = c ^ d := hz.elim (fun e => by rw [e]) (fun e => by rw [e,pow_zero,pow_zero])
    simp only [jet, eval_mul, eval_C, eval_pow, eval_X, eval_sub, pow_add, pow_mul',
      hx',hy,he, one_pow]
    ring
  | succ k ih =>
    let Y := C r-X
    let Q := act r P + (C ((i*t : ℕ) : ZMod p) * Y - C ((b*t+a : ℕ) : ZMod p)*X)*P
    let R := C ((d : ZMod p)*r)*P
    let U := fun j : ℕ => X^(i*t) * (Y^(b*t+a) * L^j)
    have he : act r (P * U d) =
        Q * U d + (X * R) * U (d-1) - X^p * (R * U (d-1)) := by
      dsimp only [Q,R,U,Y]
      rw [act_mul, act_mul, act_mul, act_X, act_Y, act_pow, act_L hL, map_mul]
      ring
    have hs' : ∀ x ∈ S, x ^ t = 1 ∧ (r-x)^t = 1 ∧ (L.eval x = c ∨ d-1 = 0) := by
      intro x hx
      obtain ⟨h1,h2,h3⟩ := hs x hx
      exact ⟨h1,h2,h3.imp_right (by omega)⟩
    obtain ⟨F,hF,eF⟩ := ih d Q hs
    obtain ⟨G,hG,eG⟩ := ih (d-1) (X*R) hs'
    obtain ⟨H,hH,eH⟩ := ih (d-1) R hs'
    refine ⟨F + G - X * H, ?_, ?_⟩
    · have hq : Q.natDegree ≤ P.natDegree+1 := act_inner_degree r _ _ _
      have hr : R.natDegree ≤ P.natDegree := natDegree_C_mul_le ..
      have ha := natDegree_mul_le (p := X) (q := R)
      have hX : (X : (ZMod p)[X]).natDegree = 1 := natDegree_X
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply (natDegree_add_le _ _).trans
        omega
      apply natDegree_mul_le.trans
      omega
    intro x hx
    have hxp : derivative ((X : (ZMod p)[X])^p) = 0 := by
      rw [derivative_pow, ZMod.natCast_self, map_zero, zero_mul, zero_mul]
    change (jet r k (act r (P * U d))).eval x = _
    rw [he,jet_sub,jet_add,jet_mul _ _ _ _ hxp,eval_sub,eval_add,eval_mul,eval_pow,eval_X,
      ZMod.pow_card, eF x hx, eG x hx, eH x hx, eval_sub, eval_add, eval_mul, eval_X]

private theorem linear_zero {I : Type} [Fintype I] {m a : ℕ}
    (hN : m*a+m*(m-1)/2 < Fintype.card I)
    (v : I → Fin m → (ZMod p)[X]) (hv : ∀ i k, (v i k).natDegree < a+k.val) :
    ∃ c : I → ZMod p, (∃ i, c i ≠ 0) ∧
      ∀ k : Fin m, (∑ i, C (c i) * v i k) = 0 := by
  classical
  let F := fun (c : I → ZMod p) (z : (Σ k : Fin m, Fin (a+k.val))) =>
    (∑ i, C (c i) * v i z.1).coeff z.2.val
  have h : Fintype.card ((Σ k : Fin m, Fin (a+k.val)) → ZMod p) < Fintype.card (I → ZMod p) := by
    simp only [Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin, ZMod.card,
      sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => k), sum_range_id]
    exact pow_right_strictMono₀ (Fact.out : p.Prime).one_lt hN
  obtain ⟨u,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F h
  refine ⟨fun i => u i - w i, ?_, ?_⟩
  · by_contra! hall
    exact hne (funext fun i => sub_eq_zero.mp (hall i))
  intro k
  ext j
  by_cases hj : j < a+k.val
  · have e := congrFun he ⟨k, ⟨j,hj⟩⟩
    simp only [map_sub, sub_mul, sum_sub_distrib, coeff_sub, coeff_zero, sub_eq_zero]
    exact e
  rw [finsetSum_coeff, coeff_zero]
  exact sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt
    (((natDegree_C_mul_le ..).trans_lt (hv i k)).trans_le (le_of_not_gt hj))

private theorem stepanov_aux {I : Type} [Fintype I] {m a d : ℕ}
    (hm : m ≤ p) (hN : m*a+m*(m-1)/2 < Fintype.card I) {r : ZMod p} (S : Finset (ZMod p))
    (hs : ∀ x ∈ S, x ≠ 0 ∧ r-x ≠ 0)
    (U : I → (ZMod p)[X]) (hu : ∀ i, (U i).natDegree ≤ d)
    (hi : ∀ c : I → ZMod p, (∑ i, C (c i) * U i) = 0 → ∀ i, c i = 0)
    (he : ∀ i (k : Fin m), ∃ v : (ZMod p)[X], v.natDegree < a+k.val ∧
      ∀ x ∈ S, (jet r k.val (U i)).eval x = v.eval x) :
    S.card*m ≤ d := by
  classical
  choose v hv hve using he
  obtain ⟨c,⟨i,hc⟩,h⟩ := linear_zero hN v hv
  let F := ∑ z : I, C (c z) * U z
  have hd : F.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le ..).trans (hu i)
  have hf : F ≠ 0 := fun hz => hc (hi c hz i)
  apply le_trans _ hd
  apply jet_count hm S F hf hs
  intro k hk x hx
  have e := congrArg (eval x) (h ⟨k,hk⟩)
  simp only [eval_finsetSum, eval_mul, eval_C, eval_zero] at e
  dsimp only [F]
  rw [jet_sum, eval_finsetSum]
  refine Eq.trans (sum_congr rfl fun z _ => ?_) e
  rw [jet_mul _ _ _ _ derivative_C,eval_mul, eval_C, ← hve _ _ _ hx]

private theorem field_stepanov {t A B D H M : ℕ}
    (ha : A ≤ t) (hb : B*t ≤ p) (ht : B*A*D ≤ t) (htp : t ≤ p)
    (hm : M ≤ p) (hsize : M*A + M*(M-1)/2 < H*(B*A*D))
    {r c : ZMod p} (hr : r ≠ 0) {L : (ZMod p)[X]} (hl : L.natDegree ≤ p)
    (hL : (C r-X)*derivative L = C r*(1-X^(p-1))) (S : Finset (ZMod p))
    (hs : ∀ x ∈ S, x ^ t = 1 ∧ (r-x)^t = 1 ∧ (L.eval x = c ∨ D ≤ 1)) :
    S.card*M ≤ (H-1)*t + ((B-1)*t+(A-1)) + (D-1)*p := by
  classical
  let J := Fin B × Fin A
  let n := fun j : Fin B × Fin A => j.1.val*t + j.2.val
  have lt (j : J) : n j < p := by
    calc
      _ < j.1.val*t+t := Nat.add_lt_add_left (j.2.isLt.trans_le ha) _
      _ = (j.1.val+1)*t := by rw [Nat.succ_mul]
      _ ≤ B*t := Nat.mul_le_mul_right t j.1.isLt
      _ ≤ p := hb
  have hinj : Function.Injective (fun j : J => (n j : ZMod p)) := by
    intro x y h
    have e := ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt (lt x) (lt y)
    have hx := x.2.isLt.trans_le ha
    have hy := y.2.isLt.trans_le ha
    have em := congrArg (fun u => u % t) e
    simp only [n, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at em
    dsimp only [n] at e
    rw [em] at e
    exact Prod.ext (Fin.ext (Nat.mul_right_cancel (Nat.zero_lt_of_lt hx) (Nat.add_right_cancel e)))
      (Fin.ext em)
  let U := fun z : Fin H × J × Fin D => col t r L n z.1.val z.2
  apply stepanov_aux hm (m := M) (a := A) (r := r) _ S _ U
  · rintro ⟨i,⟨b,a⟩,d⟩
    change (X^(i.val*t)*((C r-X)^(b.val*t+a.val)*L^d.val)).natDegree ≤ _
    have hy : ((C r-X)^(b.val*t+a.val)).natDegree ≤ (B-1)*t+(A-1) := by
      apply natDegree_pow_le.trans
      have hb' : b.val ≤ B-1 := by omega
      have hb'' := Nat.mul_le_mul_right t hb'
      have ha' := Nat.mul_le_mul_left (b.val*t+a.val) (deg_Y r)
      omega
    have he : (L^d.val).natDegree ≤ (D-1)*p :=
      natDegree_pow_le.trans (Nat.mul_le_mul (by omega) hl)
    have hx : ((X : (ZMod p)[X])^(i.val*t)).natDegree ≤ (H-1)*t := by
      rw [natDegree_X_pow]; exact Nat.mul_le_mul_right t (by omega)
    rw [add_assoc]
    exact natDegree_mul_le.trans (add_le_add hx (natDegree_mul_le.trans (add_le_add hy he)))
  · apply independent_cols hr hL n hinj _ htp
    simpa only [J,Fintype.card_prod,Fintype.card_fin] using ht
  · rintro ⟨i,⟨b,a⟩,d⟩ k
    have hs' : ∀ x ∈ S, x ^ t = 1 ∧ (r-x)^t = 1 ∧ (L.eval x = c ∨ d.val = 0) := by
      intro x hx
      obtain ⟨h1,h2,h3⟩ := hs x hx
      exact ⟨h1,h2,h3.imp_right (by omega)⟩
    obtain ⟨v,hv,hve⟩ := jet_small hL k.val i.val b.val a.val d.val 1 hs'
    refine ⟨v, ?_, ?_⟩
    · rw [natDegree_one] at hv
      omega
    simpa only [U,col,n,one_mul] using hve
  · simpa only [J,Fintype.card_prod,Fintype.card_fin] using hsize
  · intro x hx
    have ht' : 0 < t := Nat.pos_of_ne_zero fun e => by
      have : A = 0 := by omega
      simp [this] at hsize
    obtain ⟨h₁,h₂,_⟩ := hs x hx
    exact ⟨fun h => by simp [h,zero_pow ht'.ne'] at h₁,
      fun h => by simp [h,zero_pow ht'.ne'] at h₂⟩

private theorem root_fixed {t : ℕ} (ht : t ∣ p-1) {x : ZMod (p^2)}
    (hx : x^t = 1) : x^p = x := by
  have hp := (Fact.out : p.Prime).pos
  apply Eq.trans (congrArg (fun m : ℕ => x^m) (Nat.sub_add_cancel hp).symm)
  rw [pow_succ x]
  obtain ⟨a,ha⟩ := ht
  rw [ha, pow_mul, hx, one_pow, one_mul]

private theorem fixed_injective {x y : ZMod (p^2)} (hx : x^p = x)
    (hy : y^p = y) (he : red p x = red p y) : x = y := by
  have hp := (Fact.out : p.Prime)
  have h₁ : (p : ZMod (p^2)) ∣ x-y := by
    obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (x-y)
    have e : red p (n : ZMod (p^2)) = 0 := by rw [hn,map_sub,he,sub_self]
    rw [map_natCast,ZMod.natCast_eq_zero_iff] at e
    rw [← hn]
    exact Nat.cast_dvd_cast e
  have h₂ := (pow_dvd_pow_of_dvd h₁ 2).trans (pow_dvd_pow (x-y) hp.two_le)
  have h₃ : (p : ZMod (p^2))^2 ∣ p*(x-y) := by
    rw [pow_two (p : ZMod (p^2))]; exact mul_dvd_mul_left _ h₁
  have hd := hp.dvd_add_pow_sub_pow_of_dvd (x-y) y h₂ h₃
  rwa [sub_add_cancel,hx,hy,← Nat.cast_pow,ZMod.natCast_self, zero_dvd_iff,sub_eq_zero] at hd

omit [Fact p.Prime] in
theorem shifted_stepanov_bound {t A B D H M : ℕ} (hp : p.Prime) (hd : t ∣ p-1)
    (ha : A ≤ t) (hb : B*t ≤ p) (ht : B*A*D ≤ t)
    (hm : M ≤ p) (hsize : M*A + M*(M-1)/2 < H*(B*A*D))
    {r : ZMod (p^2)} (hr : IsUnit r) (S : Finset (ZMod (p^2)))
    (hs : ∀ x ∈ S, x ^ t = 1 ∧ (r-x)^t = 1) :
    S.card*M ≤ (H-1)*t + ((B-1)*t+(A-1)) + (D-1)*p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,hl,hL,he⟩ := lift_log r
  rcases S.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · simp [h]
  have hinj : Set.InjOn (red p) ↑S := fun x hx z hz =>
    fixed_injective (root_fixed hd (hs x hx).1) (root_fixed hd (hs z hz).1)
  have htp : t ≤ p := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd).trans (Nat.sub_le ..)
  rw [← card_image_of_injOn hinj]
  apply field_stepanov ha hb ht htp hm hsize (hr.map (red p)).ne_zero hl hL _
    (c := L.eval (red p y))
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  refine ⟨?_,?_,Or.inl (he z (root_fixed hd (hs z hz).1) (root_fixed hd (hs z hz).2)
    y (root_fixed hd (hs y hy).1) (root_fixed hd (hs y hy).2))⟩
  · rw [← map_pow,(hs z hz).1,map_one]
  rw [← map_sub,← map_pow,(hs z hz).2,map_one]

#print axioms shifted_stepanov_bound

theorem prime_stepanov {t h : ℕ} (hh : 0 < h)
    (ht : h^3 ≤ t) (hu : h*t ≤ p) {r : ZMod p} (hr : r ≠ 0) (S : Finset (ZMod p))
    (hs : ∀ x ∈ S, x ^ t = 1 ∧ (r-x)^t = 1) :
    S.card*h ≤ 3*t := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨L,hl,hL,_⟩ := lift_log (r.val : ZMod (p^2))
  rw [map_natCast,ZMod.natCast_zmod_val] at hL
  have ht' : t ≤ p := (Nat.le_mul_of_pos_left t hh).trans hu
  have ha : h^2 ≤ t := (Nat.pow_le_pow_right hh (by decide : 2 ≤ 3)).trans ht
  have hb : h*h^2*1 ≤ t := by simpa only [mul_one,← pow_succ'] using ht
  have hn : h^2*h^2+h^2*(h^2-1)/2 < 2*h*(h*h^2*1) := by
    have h1 := Nat.mul_le_mul_left (h^2) (Nat.sub_le (h^2) 1)
    have h2 : 0 < h^2*h^2 := by positivity
    rw [show 2*h*(h*h^2*1) = 2*(h^2*h^2) by ring]
    omega
  have hcount := field_stepanov ha hu hb ht' (ha.trans ht') hn hr hl hL S
    (c:=0) fun x hx => ⟨(hs x hx).1,(hs x hx).2,Or.inr le_rfl⟩

  apply Nat.le_of_mul_le_mul_right _ hh
  rw [mul_assoc,← pow_two]
  refine hcount.trans ?_
  have e : (h-1)*t+t = h*t := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hh]
  have e' : (2*h-1)*t+t = 2*h*t := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rw [Nat.sub_self,zero_mul,add_zero,show 3*t*h = 2*h*t+h*t by ring]
  omega

#print axioms prime_stepanov

private theorem power_budget {h m A : ℕ} (hh : 0 < h) (hm : m ≤ h) (hl : h ≤ 2*m)
    (ha : h^3 < m*A + m) :
    h^2*A + h^2*(h^2-1)/2 < (3*h-m)*(m*A) := by
  have he : 3*h-m+m = 3*h := Nat.sub_add_cancel (by omega)
  have hq : 2*h^2 + h*m ≤ 2*(3*h-m)*m := by
    have hq' : 2*h*h + 2*m*m ≤ 5*h*m := by
      nlinarith only [Nat.mul_le_mul_right m hl, Nat.mul_le_mul_left h hm,
        Nat.mul_le_mul_right (2*h-m) hl,
        congrArg (fun n : ℕ => n*h) (Nat.sub_add_cancel (show m ≤ 2*h by omega)),
        congrArg (fun n : ℕ => n*m) (Nat.sub_add_cancel (show m ≤ 2*h by omega))]
    nlinarith only [hq', congrArg (fun n : ℕ => n*m) he]
  have ha' := Nat.mul_lt_mul_of_pos_left ha hh
  have hsq : h^2 - 1 + 1 = h^2 := Nat.sub_add_cancel (Nat.pow_pos hh)
  have hr : h^2 * (h^2-1) < h*(m*A) := by
    nlinarith only [ha', Nat.mul_le_mul_left h hm, congrArg (fun n : ℕ => n*h^2) hsq]
  have hb : 2*(h^2*A) + h^2*(h^2-1) < 2*((3*h-m)*(m*A)) := by
    nlinarith only [hr, Nat.mul_le_mul_right A hq]
  omega

private theorem degree_budget {t p h s A B D : ℕ}
    (hp : p = t*s+1) (hh : B*D ≤ h) (ha : B*A*D ≤ t)
    (hB : 0 < B) (hA : 0 < A) (hD : 0 < D) (he : B = s ∨ D = 1) :
    (3*h-B*D-1)*t + ((B-1)*t+(A-1)) + (D-1)*p ≤ (3*h-1)*t := by
  have hm : 0 < B*D := Nat.mul_pos hB hD
  have hsum : A-1+(D-1) ≤ t := by
    have hh' : A + D ≤ A*D + 1 := by
      nlinarith only [Nat.mul_le_mul_right (D-1) hA,
        congrArg (fun n : ℕ => A*n) (Nat.sub_add_cancel hD), Nat.sub_add_cancel hD]
    have lt := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_left A hB)
    omega
  have hv : (B-1)*t+(D-1)*p+t = B*D*t+(D-1) := by
    rcases he with e|e
    · subst s
      rw [hp]
      nlinarith only [congrArg (fun n : ℕ => n*t) (Nat.sub_add_cancel hB),
        congrArg (fun n : ℕ => n*t*B) (Nat.sub_add_cancel hD)]
    · rw [e, Nat.sub_self, zero_mul, mul_one, add_zero, add_zero, ← Nat.succ_mul,
        show (B-1).succ = B by omega]
  have he' : 3*h-B*D-1+B*D = 3*h-1 := by omega
  nlinarith only [hv,hsum,congrArg (fun n : ℕ => n*t) he']

omit [Fact p.Prime] in
theorem shifted_stepanov_scale {t h : ℕ} (hp : p.Prime) (hd : t ∣ p-1)
    (hh : 0 < h) (ht : h^3 ≤ t)
    {r : ZMod (p^2)} (hr : IsUnit r) (S : Finset (ZMod (p^2)))
    (hs : ∀ x ∈ S, x ^ t = 1 ∧ (r-x)^t = 1) :
    S.card*h^2 ≤ (3*h-1)*t := by
  obtain ⟨s,he⟩ := hd
  have he' : p = t*s+1 := by have := hp.pos; omega
  have hs' : 0 < s := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, mul_zero, zero_add] at he'; exact hp.ne_one he')
  let B := min h s
  let D := h/B
  let m := B*D
  let A := h^3/m
  have hB : 0 < B := lt_min hh hs'
  have hBs : B ≤ s := min_le_right _ _
  have hBh : B ≤ h := min_le_left _ _
  have hD : 0 < D := Nat.div_pos hBh hB
  have hm : 0 < m := Nat.mul_pos hB hD
  have hm' : m ≤ h := Nat.mul_div_le h B
  have h3 : h ≤ h^3 := Nat.le_self_pow (by decide) _
  have hA : 0 < A := Nat.div_pos (hm'.trans h3) hm
  have hA' : A ≤ t := (Nat.div_le_self _ _).trans ht
  have hmA : B*A*D = m*A := by dsimp only [m]; ring
  have hmA' : B*A*D ≤ t := by rw [hmA]; exact (Nat.mul_div_le _ _).trans ht
  have hBt : B*t ≤ p := by rw [mul_comm,he']; exact (Nat.mul_le_mul_left _ hBs).trans (by omega)
  have htp := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (show t ∣ p-1 from ⟨s,he⟩)
  have hM : h^2 ≤ p := by
    have h2 := Nat.pow_le_pow_right hh (by decide : 2 ≤ 3)
    omega
  have half : h ≤ 2*m := by
    have hr' : h%B + m = h := Nat.mod_add_div ..
    have hmod := Nat.mod_lt h hB
    have hBm : B ≤ m := Nat.le_mul_of_pos_right _ hD
    omega
  have hsize : h^2*A + h^2*(h^2-1)/2 < (3*h-B*D)*(B*A*D) := by
    rw [hmA]
    apply power_budget hh hm' half
    have hr' : h^3%m + m*A = h^3 := Nat.mod_add_div ..
    have hmod := Nat.mod_lt (h^3) hm
    omega
  have hstep := shifted_stepanov_bound hp ⟨s,he⟩ hA' hBt hmA' hM hsize hr S hs
  apply hstep.trans (degree_budget he' hm' hmA' hB hA hD ?_)
  rcases le_total s h with hl|hl
  · exact .inl (min_eq_right hl)
  exact .inr (by dsimp only [D,B]; rw [min_eq_left hl, Nat.div_self hh])

#print axioms shifted_stepanov_scale

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

variable {L p r : ℕ}

private theorem pair_roots (hw : Wieferich p) (hr : ¬r ≡ 0 [MOD p^2])
    (h : (pairValues L p r).Nonempty) :
    squareOrder p ∣ p-1 ∧ IsUnit (r : ZMod (p^2)) ∧
    ∀ x ∈ pairValues L p r, x ^ squareOrder p = 1 ∧ (r-x)^squareOrder p = 1 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,ha,_⟩ := mem_image.mp hx
  have hu := (wieferich_hit_isUnit_or_zero hw (mem_filter.mp ha).2).resolve_right hr
  refine ⟨(wieferich_prime_order_eq hw) ▸ prime_order_dvd hw.1 hw.2.1, hu, ?_⟩
  have root (i : ℕ) : ((2 : ZMod (p^2)) ^ i) ^ squareOrder p = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, squareOrder, pow_orderOf_eq_one, one_pow]
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have e := (mem_filter.mp hb).2
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at e
  rw [← e, add_sub_cancel_left]
  exact ⟨root _,root _⟩

theorem pairValues_stepanov (hw : Wieferich p) (hr : ¬r ≡ 0 [MOD p^2])
    {h : ℕ} (hh : 0 < h) (ht : h^3 ≤ squareOrder p) (L : ℕ) :
    (pairValues L p r).card*h^2 ≤ (3*h-1)*squareOrder p := by
  rcases (pairValues L p r).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨hd,hu,hs⟩ := pair_roots hw hr h
  exact shifted_stepanov_scale hw.1 hd hh ht hu _ hs

theorem pairValues_cost (hw : Wieferich p) (hr : ¬r ≡ 0 [MOD p^2]) (L : ℕ) :
    (pairValues L p r).card*1172 ≤ squareOrder p ^ 2 := by
  have hmin := wieferich_order_lower hw
  by_cases hlarge : 1172 ≤ squareOrder p
  · rw [pow_two (squareOrder p)]
    exact Nat.mul_le_mul (pairValues_le_order hw.1 hw.2.1 _ _) hlarge
  rcases (pairValues L p r).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨hd,hu,hs⟩ := pair_roots hw hr h
  by_cases h1 : p = 1093
  · subst p
    rw [known_square_orders.1] at hd hs ⊢
    have hub := shifted_stepanov_bound (A := 40) (B := 3) (D := 3) (M := 68) (H := 14)
      hw.1 hd (by decide) (by decide) (by decide) (by decide) (by decide) hu _ hs
    omega
  have h2 : p ≠ 3511 := fun e => hlarge (by rw [e,known_square_orders.2]; decide)
  have hp := wieferich_gt hw h1 h2
  have hub := shifted_stepanov_bound (A := 45) (B := 8) (D := 1) (M := 65) (H := 14)
    hw.1 hd (by omega) (by omega) (by omega) (by omega) (by decide) hu _ hs
  have hle := Nat.mul_le_mul_left (squareOrder p) hmin
  rw [pow_two (squareOrder p)]
  norm_num at hub
  linarith only [hub, hle, hmin]

theorem pairHits_stepanov (hw : Wieferich p) (hr : ¬r ≡ 0 [MOD p^2])
    (hd : squareOrder p ∣ L) {h : ℕ} (hh : 0 < h) (ht : h^3 ≤ squareOrder p) :
    (pairHits L p r).card * (h^2*squareOrder p) ≤ (3*h-1)*L^2 := by
  have he := pairHits_bound hw.1 hw.2.1 hd r
  have hv := pairValues_stepanov hw hr hh ht L
  apply Nat.le_of_mul_le_mul_right _ (squareOrder_pos hw.1 hw.2.1)
  calc
    _ = ((pairHits L p r).card * squareOrder p ^ 2) * h^2 := by ring
    _ ≤ ((pairValues L p r).card * L ^ 2) * h^2 := Nat.mul_le_mul_right _ he
    _ = ((pairValues L p r).card * h^2) * L^2 := by ring
    _ ≤ ((3*h-1)*squareOrder p) * L^2 := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

theorem pairHits_cost_1172 (hw : Wieferich p) (hr : ¬r ≡ 0 [MOD p^2])
    (hd : squareOrder p ∣ L) :
    ((pairHits L p r).card : ℚ) ≤ (L : ℚ)^2 * (1/1172) := by
  have he := pairHits_bound hw.1 hw.2.1 hd r
  have hv := pairValues_cost hw hr L
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num : (0:ℚ) < 1172)]
  suffices h : (pairHits L p r).card*1172 ≤ L^2 by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (squareOrder_pos hw.1 hw.2.1) 2)
  calc
    _ = ((pairHits L p r).card * squareOrder p ^ 2) * 1172 := by ring
    _ ≤ ((pairValues L p r).card * L ^ 2) * 1172 := Nat.mul_le_mul_right _ he
    _ = L^2 * ((pairValues L p r).card*1172) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hv

#print axioms pairValues_stepanov
#print axioms pairValues_cost
#print axioms pairHits_stepanov
#print axioms pairHits_cost_1172

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

def oddFree (S : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (range L).filter fun i => ∀ k ∈ S, ¬ k ∣ 2*i+1

private theorem oddFree_mod {S : Finset ℕ} {a b L : ℕ} (hs : ∀ k ∈ S, k ∣ L)
    (h : a ≡ b [MOD L]) (ha : ∀ k ∈ S, ¬ k ∣ 2*a+1) :
    ∀ k ∈ S, ¬ k ∣ 2*b+1 := by
  intro k hk hd
  exact ha k hk ((((h.mul_left 2).add_right 1).dvd_iff (hs k hk)).mpr hd)

private theorem oddFree_blocks {S : Finset ℕ} {L : ℕ} (hl : 0 < L)
    (hs : ∀ k ∈ S, k ∣ L) (d : ℕ) :
    (oddFree S (d*L)).card = d*(oddFree S L).card := by
  have ht : d*(oddFree S L).card = (range d ×ˢ oddFree S L).card := by simp
  rw [ht]
  refine card_bij (fun i _ => (i/L,i%L)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr (mem_range.mp hi')),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hl), ?_⟩⟩
    exact oddFree_mod hs (Nat.mod_modEq i L).symm hi''
  · intro i _ j _ he
    obtain ⟨hq,hr⟩ := Prod.mk.inj he
    have hh := Nat.mod_add_div i L
    rw [hq,hr,Nat.mod_add_div] at hh
    exact hh.symm
  · rintro ⟨q,i⟩ h
    obtain ⟨hq,hi⟩ := mem_product.mp h
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    have hi0 := mem_range.mp hi'
    have he : i + L*q ≡ i [MOD L] := Nat.add_mul_mod_self_left _ _ _
    have hq' : (i+L*q)/L = q := by
      rw [Nat.add_mul_div_left _ _ hl,Nat.div_eq_of_lt hi0,zero_add]
    have hlt := (Nat.div_lt_iff_lt_mul hl).mp (hq'.trans_lt (mem_range.mp hq))
    exact ⟨i+L*q,mem_filter.mpr ⟨mem_range.mpr hlt,oddFree_mod hs he.symm hi''⟩,
      Prod.ext hq' (show (i+L*q)%L = i by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi0])⟩

private theorem oddFree_insert {S : Finset ℕ} {L d : ℕ} (hl : 0 < L)
    (hs : ∀ k ∈ S, k ∣ L) (ho : Odd d) (hd : d ∣ L) :
    d*(oddFree S L).card ≤ d*(oddFree (insert d S) L).card + (oddFree S L).card := by
  let T := (oddFree S L).image (fun i => d*i+d/2)
  have hdiv : ∀ k ∈ insert d S, k ∣ L := fun k h =>
    (mem_insert.mp h).elim (fun e => e.symm ▸ hd) (hs k)
  rw [← oddFree_blocks hl hs d, ← oddFree_blocks hl hdiv d]
  have sub : oddFree S (d*L) ⊆ oddFree (insert d S) (d*L) ∪ T := by
    intro x hx
    obtain ⟨hx',hxx⟩ := mem_filter.mp hx
    apply mem_union.mpr
    by_cases hh : d ∣ 2*x+1
    · right
      obtain ⟨n,hn⟩ := hh
      have ho' : Odd n := (show Odd (2*x+1) from ⟨x,rfl⟩).of_dvd_nat ⟨d,hn.trans (mul_comm d n)⟩
      obtain ⟨i,hi⟩ := ho'
      rw [hi] at hn
      have hd0 := Nat.odd_iff.mp ho
      have hr : x = d*i+d/2 := by
        rw [Nat.mul_add,Nat.mul_one,show d*(2*i) = 2*(d*i) by ring] at hn
        omega
      have hlt := mem_range.mp hx'
      have hin : i < L := by
        by_contra! hle
        have := Nat.mul_le_mul_left d hle
        omega
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hin, ?_⟩,hr.symm⟩
      intro k hk hkd
      apply hxx k hk
      rw [hn]
      exact dvd_mul_of_dvd_right hkd _
    left
    exact mem_filter.mpr ⟨hx',fun k hk => (mem_insert.mp hk).elim
      (fun e => e.symm ▸ hh) (hxx k)⟩
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem oddFree_product {S : Finset ℕ} {L : ℕ} (hl : 0 < L)
    (hs : ∀ k ∈ S, Odd k ∧ k ∣ L) :
    (L:ℚ) * (∏ k ∈ S, (1 - 1/(k:ℚ))) ≤ (oddFree S L).card := by
  induction S using Finset.induction_on with
  | empty => simp [oddFree]
  | @insert d S hn ih =>
    have hs' := fun k hk => hs k (mem_insert_of_mem hk)
    have h := hs d (mem_insert_self _ _)
    have h0 : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at h
    have hd : 0 < (d : ℚ) := by exact_mod_cast h0
    have h1 : (1:ℚ) ≤ d := by exact_mod_cast h0
    rw [prod_insert hn, mul_left_comm]
    have hnn : 0 ≤ 1 - 1/(d:ℚ) :=
      sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by rw [one_mul]; exact h1))
    have hv := mul_le_mul_of_nonneg_left (ih hs') hnn
    apply hv.trans
    have hcard : (d:ℚ)*(oddFree S L).card ≤
        d*(oddFree (insert d S) L).card + (oddFree S L).card := by
      exact_mod_cast oddFree_insert hl (fun k hk => (hs' k hk).2) h.1 h.2
    field_simp
    linarith

private theorem odd_product_log {S : Finset ℕ} (hs : ∀ k ∈ S, 1 < k) :
    (14:ℚ)/15 - ∑ k ∈ S, 2/(3*((k:ℚ)-1)) ≤ ∏ k ∈ S, (1 - 1/(k:ℚ)) := by
  have hp (k : ℕ) (hk : k ∈ S) : 0 < 1 - 1/(k:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (hs k hk)))).mpr
      (by rw [one_mul]; exact_mod_cast hs k hk))
  let P := ∏ k ∈ S, (1 - 1/(k:ℝ))
  have hp' : 0 < P := Finset.prod_pos hp
  have hl : -(∑ k ∈ S, (1 : ℝ)/((k:ℝ)-1)) ≤ Real.log P := by
    dsimp only [P]
    rw [Real.log_prod (fun k hk => (hp k hk).ne'), ← Finset.sum_neg_distrib]
    apply sum_le_sum
    intro k hk
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp k hk))
    rw [Real.log_inv] at h
    have hpos : (1:ℝ) < k := by exact_mod_cast hs k hk
    have e : (1 - 1/(k:ℝ))⁻¹ - 1 = 1/((k:ℝ)-1) := by
      field_simp
      ring
    linarith
  have hc : Real.log (2/3) ≤ -(2:ℝ)/5 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2/3)
      (show (2:ℝ)/3 ≤ (49/50)^20 by norm_num)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 49/50)]
  have hP := Real.log_le_sub_one_of_pos (div_pos hp' (by norm_num : (0:ℝ) < 2/3))
  rw [Real.log_div hp'.ne' (by norm_num)] at hP
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  have e : (∑ k ∈ S, (2:ℝ)/(3*((k:ℝ)-1))) =
      (2:ℝ)/3 * ∑ k ∈ S, (1:ℝ)/((k:ℝ)-1) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [div_mul_eq_div_div, ← mul_div_assoc, mul_one]
  rw [e]
  change (14:ℝ)/15 - _ ≤ P
  linarith only [hl,hc,hP]

theorem oddFree_linear {S : Finset ℕ} {L : ℕ} (hl : 0 < L)
    (hs : ∀ k ∈ S, 1 < k ∧ Odd k ∧ k ∣ L) :
    (L:ℚ) * ((14:ℚ)/15 - ∑ k ∈ S, 2/(3*((k:ℚ)-1))) ≤ (oddFree S L).card :=
  (mul_le_mul_of_nonneg_left (odd_product_log fun k hk => (hs k hk).1)
    (Nat.cast_nonneg _)).trans (oddFree_product hl fun k hk => (hs k hk).2)

#print axioms oddFree_product
#print axioms oddFree_linear

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

def halfRows (S : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (range L).filter fun i => ∃ k ∈ S, i ≡ k [MOD 2*k]

def halfWeight : ℕ → ℕ → ℚ
  | 0, k => 1/(2*(k:ℚ))
  | n+1, k => if 2 ∣ k then halfWeight n (k/2) / 2 else 1/(3*((k:ℚ)-1))

private theorem initial_count {S : Finset ℕ} {L : ℕ}
    (hs : ∀ k ∈ S, 0 < k ∧ 2*k ∣ L) :
    ((halfRows S L).card : ℚ) ≤ L * ∑ k ∈ S, halfWeight 0 k := by
  let V := fun k => (range L).filter (fun i => i ≡ k [MOD 2*k])
  have hsub : halfRows S L ⊆ S.biUnion V := by
    intro i hi
    obtain ⟨hi',k,hk,h⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi',h⟩⟩
  have h (k : ℕ) (hk : k ∈ S) : (V k).card ≤ L/(2*k) := by
    have ht := Nat.mul_pos (by decide : 0<2) (hs k hk).1
    rw [← card_range (L/(2*k))]
    refine card_le_card_of_injOn (fun i => i/(2*k)) ?_ ?_
    · intro i hi
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul ht,Nat.div_mul_cancel (hs k hk).2]
      exact mem_range.mp (mem_filter.mp hi).1
    intro i hi j hj he
    have hr : i % (2*k) = j % (2*k) :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    change i/(2*k) = j/(2*k) at he
    have hh := Nat.mod_add_div i (2*k)
    rw [he,hr,Nat.mod_add_div] at hh
    exact hh.symm
  apply le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le))
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hle := Nat.mul_le_mul_right (2*k) (h k hk)
  rw [Nat.div_mul_cancel (hs k hk).2] at hle
  rw [halfWeight, ← mul_div_assoc, mul_one, le_div_iff₀]
  · exact_mod_cast hle
  · exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (hs k hk).1

private theorem halfRows_split (S : Finset ℕ) (L : ℕ) :
    let E := (S.filter fun k => 2 ∣ k).image (· / 2)
    let O := S.filter fun k => ¬2 ∣ k
    (halfRows S (2*L)).card + (oddFree O L).card ≤ (halfRows E L).card + L := by
  intro E O
  let A := (halfRows E L).image (fun i => 2*i)
  let B := (range L \ oddFree O L).image (fun i => 2*i+1)
  have hb : halfRows S (2*L) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hi',k,hk,h⟩ := mem_filter.mp hi
    have hiL := mem_range.mp hi'
    have e := h.dvd_iff (dvd_mul_right 2 k)
    apply mem_union.mpr
    by_cases he : 2 ∣ k
    · left
      have hkE : k/2 ∈ E := mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,he⟩,rfl⟩
      refine mem_image.mpr ⟨i/2,mem_filter.mpr ⟨mem_range.mpr (by omega),k/2,hkE,?_⟩,
        Nat.mul_div_cancel' (e.mpr he)⟩
      apply Nat.ModEq.mul_left_cancel' (c := 2) (by decide)
      rw [Nat.mul_div_cancel' he, Nat.mul_div_cancel' (e.mpr he)]
      exact h
    right
    have hodd : ¬2 ∣ i := fun hv => he (e.mp hv)
    have hki := (h.dvd_iff (dvd_mul_left k 2)).mpr (dvd_refl k)
    have hiq : 2*(i/2)+1 = i := by omega
    refine mem_image.mpr ⟨i/2,mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩,hiq⟩
    intro hc
    exact (mem_filter.mp hc).2 k (mem_filter.mpr ⟨hk,he⟩) (hiq.symm ▸ hki)
  have hsub : oddFree O L ⊆ range L := filter_subset _ _
  have ha : (halfRows S (2*L)).card ≤
      (halfRows E L).card + (range L \ oddFree O L).card :=
    (card_le_card hb).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_sdiff_of_subset hsub,card_range] at ha
  have hle := card_le_card hsub
  rw [card_range] at hle
  omega

private theorem halfWeight_split (S : Finset ℕ) (n : ℕ) :
    let E := (S.filter fun k => 2 ∣ k).image (· / 2)
    let O := S.filter fun k => ¬2 ∣ k
    2 * (∑ k ∈ S, halfWeight (n+1) k) =
      (∑ k ∈ E, halfWeight n k) + ∑ k ∈ O, 2/(3*((k:ℚ)-1)) := by
  intro E O
  have hi : Set.InjOn (fun k : ℕ => k/2) ↑(S.filter fun k => 2 ∣ k) := by
    intro i hi j hj he
    change i/2 = j/2 at he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (2 * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
  dsimp only [E,O]
  rw [sum_image hi, mul_sum, ← sum_filter_add_sum_filter_not S (fun k => 2 ∣ k)]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun k hk => by
      rw [halfWeight, ite_eq_left (mem_filter.mp hk).2]
      ring
  exact sum_congr rfl fun k hk => by
    rw [halfWeight, ite_eq_right (mem_filter.mp hk).2, ← mul_div_assoc, mul_one]

def halfAllowance : ℕ → ℚ
  | 0 => 0
  | n+1 => (halfAllowance n + 1/15)/2

theorem halfRows_bound {S : Finset ℕ} {L n : ℕ}
    (hl : 0 < L) (hd : 2^n ∣ L) (hs : ∀ k ∈ S, 2^n < k ∧ 2*k ∣ L) :
    ((halfRows S L).card : ℚ) ≤ L * (halfAllowance n + ∑ k ∈ S, halfWeight n k) := by
  induction n generalizing S L with
  | zero =>
    rw [halfAllowance, zero_add]
    exact initial_count fun k hk => ⟨(Nat.two_pow_pos _).trans (hs k hk).1,(hs k hk).2⟩
  | succ n ih =>
    rw [pow_succ'] at hd
    obtain ⟨M,he⟩ : 2 ∣ L := (dvd_mul_right ..).trans hd
    subst L
    have hm : 0 < M := by omega
    let E := (S.filter fun k => 2 ∣ k).image (· / 2)
    let O := S.filter fun k => ¬2 ∣ k
    have hdiv (k : ℕ) (hk : k ∈ S) : k ∣ M :=
      (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (hs k hk).2
    have he' (k : ℕ) (hk : k ∈ E) : 2^n < k ∧ 2*k ∣ M := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
      obtain ⟨ha',ha''⟩ := mem_filter.mp ha
      have hh := (hs a ha').1
      rw [pow_succ'] at hh
      have eq := Nat.mul_div_cancel' ha''
      exact ⟨by omega, by rw [eq]; exact hdiv a ha'⟩
    have ho (k : ℕ) (hk : k ∈ O) : 1 < k ∧ Odd k ∧ k ∣ M := by
      obtain ⟨hk',hk''⟩ := mem_filter.mp hk
      have hpow := (hs k hk').1
      exact ⟨lt_of_le_of_lt (Nat.two_pow_pos _) hpow, Nat.odd_iff.mpr (by omega), hdiv k hk'⟩
    have hi := ih hm ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd) he'
    have hj := oddFree_linear hm ho
    have hr : ((halfRows S (2*M)).card:ℚ) + (oddFree O M).card ≤
        (halfRows E M).card + (M:ℚ) := by exact_mod_cast halfRows_split S M
    have hw : 2 * (∑ k ∈ S, halfWeight (n+1) k) =
        (∑ k ∈ E, halfWeight n k) + ∑ k ∈ O, 2/(3*((k:ℚ)-1)) := halfWeight_split S n
    rw [halfAllowance, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hi,hj,hr,congrArg (fun x : ℚ => (M:ℚ)*x) hw]

#print axioms halfRows_bound

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

private def clippedHalf (k : ℕ) : ℚ :=
  max 0 (halfWeight 4 k - 1/1172)

private def clippedTotal : ℕ → ℚ
  | 0 => 0
  | n+1 => clippedTotal n + clippedHalf (182+n)

private theorem clippedTotal_eq (n : ℕ) :
    (∑ j ∈ range n, clippedHalf (182+j)) = clippedTotal n := by
  induction n with
  | zero => simp [clippedTotal]
  | succ n ih => rw [sum_range_succ, ih, clippedTotal]

private theorem clippedHalf_bound :
    (∑ k ∈ Ico 182 586, clippedHalf k) < 223/2500 := by
  rw [sum_Ico_eq_sum_range, clippedTotal_eq]
  decide +kernel

private theorem small_zero_cost {T : Finset ℕ} {L : ℕ} (hl : 0 < L) (hd : 16 ∣ L)
    (ht : T ⊆ Ico 182 586) (hs : ∀ k ∈ T, 2*k ∣ L) :
    ((halfRows T L).card:ℚ) ≤ L * (1/16 + (T.card:ℚ)/1172 + 223/2500) := by
  have hu : (∑ k ∈ T, halfWeight 4 k) ≤ (T.card:ℚ)/1172 + 223/2500 := by
    calc
      _ ≤ ∑ k ∈ T, (1/1172 + clippedHalf k) := by
        refine sum_le_sum fun k _ => ?_
        exact sub_le_iff_le_add'.mp (le_max_right ..)
      _ = (T.card:ℚ)/1172 + ∑ k ∈ T, clippedHalf k := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      _ ≤ _ := add_le_add_right ((sum_le_sum_of_subset_of_nonneg ht
        (fun k _ _ => le_max_left 0 _)).trans clippedHalf_bound.le) _
  have h := halfRows_bound (n := 4) hl hd (S := T) fun k hk =>
    ⟨lt_of_lt_of_le (by decide : 2^4 < 182) (mem_Ico.mp (ht hk)).1,hs k hk⟩
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show halfAllowance 4 = 1/16 by decide +kernel]
  linarith

private theorem gap_pair_union {P Z : Finset ℕ} {r : ℕ → ℕ} {L : ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r)
    (hd : ∀ p ∈ P, squareOrder p ∣ L) (hz : ∀ p ∈ Z, r p ≡ 0 [MOD p^2]) :
    let T := Z.image fun p => squareOrder p / 2
    L^2 ≤ (halfRows T L).card * L + ∑ p ∈ P \ Z, (pairHits L p (r p)).card := by
  intro T
  let U := range L ×ˢ range L
  let f := fun a : ℕ × ℕ => ((a.1+a.2)%L,a.2)
  let V := (halfRows T L ×ˢ range L).image f
  let H := fun p => pairHits L p (r p)
  have hmap : Set.MapsTo f ↑U ↑(V ∪ (P \ Z).biUnion H) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨p,hp',hm⟩ := hc (i+j,j)
    change 2^(i+j)+2^j ≡ r p [MOD p^2] at hm
    apply mem_union.mpr
    by_cases hZ : p ∈ Z
    · left
      obtain ⟨k,he,hk⟩ := pair_zero_half_period (hp p hp').1 (hp p hp').2 (hm.trans (hz p hZ))
      have hmem : k ∈ T := mem_image.mpr ⟨p,hZ,by omega⟩
      rw [add_comm j] at hk
      exact mem_image.mpr ⟨(i,j),mem_product.mpr
        ⟨mem_filter.mpr ⟨hi,k,hmem,Nat.ModEq.add_right_cancel' j hk⟩,hj⟩,rfl⟩
    right
    apply mem_biUnion.mpr
    have he := (pow_two_modEq_iff (hp p hp').1 (hp p hp').2 _ _).mpr
      ((Nat.mod_modEq (i+j) L).of_dvd (hd p hp'))
    exact ⟨p,mem_sdiff.mpr ⟨hp',hZ⟩,mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (mem_range.mp hi))),hj⟩,
        (he.add_right (2^j)).trans hm⟩⟩
  have hinj : Set.InjOn f ↑U := by
    rintro ⟨i,j⟩ h ⟨k,l⟩ h' he
    obtain ⟨he',e⟩ := Prod.mk.inj he
    change j = l at e
    subst l
    have hm : i+j ≡ k+j [MOD L] := he'
    exact Prod.ext ((Nat.ModEq.add_right_cancel' j hm).eq_of_lt_of_lt
      (mem_range.mp (mem_product.mp h).1) (mem_range.mp (mem_product.mp h').1)) rfl
  have hb := (card_le_card_of_injOn f hmap hinj).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_biUnion_le))
  simpa only [U,card_product,card_range,pow_two] using hb

private theorem nonzero_high_cost {L p r : ℕ} (hw : Wieferich p) (hd : squareOrder p ∣ L)
    (hz : ¬ (r ≡ 0 [MOD p^2] ∧ squareOrder p < 1172 ∧ 2 ∣ squareOrder p)) :
    ((pairHits L p r).card:ℚ) ≤ (L:ℚ)^2 * (1/1172) := by
  by_cases hr : r ≡ 0 [MOD p^2]
  · by_cases hl : 1172 ≤ squareOrder p
    · apply (pairHits_cost hw.1 hw.2.1 hd _).trans
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl)) (sq_nonneg _)
    have hh : pairHits L p r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨k,hk,_⟩ := pair_zero_half_period hw.1 hw.2.1 ((mem_filter.mp ha).2.trans hr)
      exact hz ⟨hr,lt_of_not_ge hl,⟨k,hk⟩⟩
    rw [hh,card_empty,Nat.cast_zero]; positivity
  exact pairHits_cost_1172 hw hr hd

private theorem residual_cost {P Z : Finset ℕ} {r : ℕ → ℕ} {L : ℕ} (hp : OddPrimes P)
    (hd : ∀ p ∈ P, squareOrder p ∣ L)
    (hz : ∀ p ∈ P, Wieferich p →
      r p ≡ 0 [MOD p^2] → squareOrder p < 1172 → 2 ∣ squareOrder p → p ∈ Z) :
    ∀ W : Finset ℕ, (∀ p, p ∈ W ↔ p ∈ P \ Z ∧ Wieferich p) →
      (∑ p ∈ P \ Z, ((pairHits L p (r p)).card:ℚ)) ≤
        (L:ℚ)^2 * ((W.card:ℚ)/1172 + 333/1000) := by
  classical
  intro W hw
  have he : (P \ Z).filter Wieferich = W := by
    ext p
    rw [mem_filter,hw]
  let O := (P \ Z).filter (fun p => ¬Wieferich p)
  have hb : (∑ p ∈ O, 1/(squareOrder p:ℚ)) ≤ 333/1000 :=
    (ordinary_mass (P := O) (fun p h => hp p (mem_sdiff.mp (mem_filter.mp h).1).1)
      (fun p h => (mem_filter.mp h).2)).le
  rw [← sum_filter_add_sum_filter_not (P \ Z) Wieferich, he, mul_add]
  apply add_le_add
  · rw [show (W.card:ℚ) / 1172 = ∑ _p ∈ W, (1:ℚ)/1172 by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one],mul_sum]
    apply sum_le_sum
    intro p ph
    obtain ⟨hm,hw'⟩ := (hw p).mp ph
    obtain ⟨hm',hn⟩ := mem_sdiff.mp hm
    exact nonzero_high_cost hw' (hd p hm') fun h => hn (hz p hm' hw' h.1 h.2.1 h.2.2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg (L:ℚ)))
  rw [mul_sum]
  apply sum_le_sum
  intro p ph
  have hm := (mem_sdiff.mp (mem_filter.mp ph).1).1
  exact pairHits_cost (hp p hm).1 (hp p hm).2 (hd p hm) _

theorem pair_cover_overlap {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ W ⊆ P, 604 ≤ W.card ∧ ∀ p ∈ W, Wieferich p := by
  classical
  let L := 16*coverPeriod P
  have hl : 0 < L := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p h => (squareOrder_pos (hp p h).1 (hp p h).2).ne'))
  have hd (p : ℕ) (ph : p ∈ P) : squareOrder p ∣ L :=
    (dvd_lcm (f := squareOrder) ph).trans (dvd_mul_left _ _)
  let Z := P.filter fun p =>
    Wieferich p ∧ r p ≡ 0 [MOD p^2] ∧ squareOrder p < 1172 ∧ 2 ∣ squareOrder p
  let T := Z.image (fun p => squareOrder p / 2)
  let W := (P \ Z).filter Wieferich
  have ht : T ⊆ Ico 182 586 := by
    intro k hk
    obtain ⟨p,ph,rfl⟩ := mem_image.mp hk
    have hmin := wieferich_order_lower (mem_filter.mp ph).2.1
    have hmax := (mem_filter.mp ph).2.2.2.1
    exact mem_Ico.mpr (by omega)
  have hs (k : ℕ) (hk : k ∈ T) : 2*k ∣ L := by
    obtain ⟨p,ph,rfl⟩ := mem_image.mp hk
    rw [Nat.mul_div_cancel' (mem_filter.mp ph).2.2.2.2]
    exact hd p (mem_filter.mp ph).1
  have hu := gap_pair_union (Z := Z) hp hc hd (fun _ ph => (mem_filter.mp ph).2.2.1)
  have hb := residual_cost (r := r) hp hd
    (fun p h hw hr ht he => mem_filter.mpr ⟨h,hw,hr,ht,he⟩ : ∀ p ∈ P, Wieferich p →
      r p ≡ 0 [MOD p^2] → squareOrder p < 1172 → 2 ∣ squareOrder p → p ∈ Z)
    W (fun _ => mem_filter)
  have hz := small_zero_cost hl (show 16 ∣ L from dvd_mul_right _ _) ht hs
  have hmain : (1:ℚ) ≤
      (1/16 + (T.card:ℚ)/1172 + 223/2500) + ((W.card:ℚ)/1172 + 333/1000) := by
    have hp' : 0 < (L:ℚ) := by exact_mod_cast hl
    apply le_of_mul_le_mul_left _ (pow_pos hp' 2)
    rw [mul_one,mul_add]
    have h' : (L:ℚ)^2 ≤ (halfRows T L).card * (L:ℚ) +
        ∑ p ∈ P \ Z, ((pairHits L p (r p)).card:ℚ) := by exact_mod_cast hu
    apply h'.trans
    refine add_le_add ?_ hb
    apply (mul_le_mul_of_nonneg_right hz hp'.le).trans
    exact le_of_eq (by ring)
  have hdis : Disjoint Z W :=
    disjoint_left.mpr fun _ hz hw => (mem_sdiff.mp (mem_filter.mp hw).1).2 hz
  refine ⟨Z ∪ W, union_subset (filter_subset ..) ((filter_subset ..).trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hdis]
    have hz' : (T.card:ℚ) ≤ Z.card := by exact_mod_cast (card_image_le (s := Z)
      (f := fun p => squareOrder p / 2))
    by_contra! h
    have h' : (Z.card:ℚ) + W.card ≤ 603 := by exact_mod_cast (by omega : Z.card + W.card ≤ 603)
    linarith
  intro p ph
  exact (mem_union.mp ph).elim (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2)

theorem pair_step_gt_6033 {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) : 10^6033 < d := by
  obtain ⟨P,hp,hdiv,r,hc⟩ := two_progression_cover hd ha h
  obtain ⟨W,hsub,hw,hall⟩ := pair_cover_overlap hp hc
  rw [show 6033 = ((604:ℕ)-2)*10+13 by decide]
  exact wieferich_step_gt_of_card hd hall (fun p ph => hdiv p (hsub ph)) (by decide) hw

theorem pair_exists_of_step_6033 {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : d ≤ 10^6033) : ∃ t : ℕ, Two (a + d*t) := by
  by_contra! hn
  exact h.not_gt (pair_step_gt_6033 hd ha hn)

open Filter in
theorem frequent_grid_of_cover_bound {a d k : ℕ} (hd : 0 < d) (ha : Odd a)
    (hf : fewWieferichSquares d k)
    (hc : ∀ {P : Finset ℕ} {r : ℕ → ℕ}, OddPrimes P →
      SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r →
      ∃ W ⊆ P, k ≤ W.card ∧ ∀ p ∈ W, Wieferich p)
    (K B : ℕ) : ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerGrid (a+d*t) K B := by
  refine frequent_from_seed hd ha ?_ (local_power_grid K B)
  by_contra! h
  obtain ⟨P,hp,hdiv,_,hcov⟩ := two_progression_cover (by positivity : 0 < 2*d) ha h
  obtain ⟨W,sub,hW,hw⟩ := hc hp hcov
  apply hW.not_gt
  refine hf W hw ?_
  intro p ph
  have ho : Odd (p^2) := (hw p ph).2.1.pow
  exact ho.coprime_two_right.dvd_of_dvd_mul_left (hdiv p (sub ph))

open Filter in
theorem frequent_grid_of_step_6033 {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : d ≤ 10^6033) (K B : ℕ) :
    ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerGrid (a+d*t) K B := by
  rw [show 6033 = ((604:ℕ)-2)*10+13 by decide] at h
  exact frequent_grid_of_cover_bound hd ha
    (fewWieferichSquares_of_bound hd (by decide : 2 ≤ 604) h) pair_cover_overlap K B

#print axioms frequent_grid_of_cover_bound
#print axioms frequent_grid_of_step_6033
#print axioms pair_cover_overlap
#print axioms pair_step_gt_6033
#print axioms pair_exists_of_step_6033

end Erdos11
end
