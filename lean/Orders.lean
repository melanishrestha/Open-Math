module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Pairs

@[expose] public section

open Finset
namespace Erdos11

theorem missed_criterion {P : Finset ℕ} {c : ℕ → ℕ} {j : ℕ} :
    j ∈ missed P c ↔ j < coverPeriod P ∧ ∀ p ∈ P, ¬ j ≡ c p [MOD squareOrder p] := by
  rw [missed, mem_sdiff, mem_range]
  constructor
  · rintro ⟨hj,he⟩
    exact ⟨hj,fun p ph hm => he (mem_biUnion.mpr
      ⟨p,ph,mem_filter.mpr ⟨mem_range.mpr hj,hm⟩⟩)⟩
  · rintro ⟨hj,he⟩
    refine ⟨hj, ?_⟩
    intro h
    obtain ⟨p,ph,hm⟩ := mem_biUnion.mp h
    exact he p ph (mem_filter.mp hm).2

theorem coverPeriod_positive {P : Finset ℕ} (hp : OddPrimes P) :
    0 < coverPeriod P :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun p h =>
    (squareOrder_pos (hp p h).1 (hp p h).2).ne')

theorem gap_pos_iff_not_cover {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ) :
    0 < gap P c ↔ ¬ ExponentCover P c := by
  constructor
  · exact fun h e => h.ne (gap_eq_zero_of_cover e).symm
  intro h
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hl := coverPeriod_positive hp
  have hm : i % coverPeriod P ∈ missed P c := by
    apply missed_criterion.mpr
    refine ⟨Nat.mod_lt _ hl, ?_⟩
    intro p ph he
    exact hi ⟨p,ph,((Nat.mod_modEq i _).symm.of_dvd (dvd_lcm (f := squareOrder) ph)).trans he⟩
  exact div_pos (by exact_mod_cast card_pos.mpr ⟨_,hm⟩) (by exact_mod_cast hl)

private theorem greedy_residue (U : Finset ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ a : ℕ, ((U.filter fun i => ¬i ≡ a [MOD t]).card : ℚ) ≤ U.card * (1 - 1 / (t : ℚ)) := by
  let H := fun b => U.filter fun i => i % t = b
  obtain ⟨a,ha,hmax⟩ := exists_max_image (range t) (fun b => (H b).card)
    ⟨0,mem_range.mpr ht⟩
  have hcount : U.card ≤ t * (H a).card := by
    calc
      _ = ∑ b ∈ range t, (H b).card := card_eq_sum_card_fiberwise (f := fun i => i%t)
        (fun i _ => mem_range.mpr (Nat.mod_lt _ ht))
      _ ≤ ∑ _b ∈ range t, (H a).card := sum_le_sum hmax
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  have he : U.filter (fun i => i ≡ a [MOD t]) = H a := by
    apply filter_congr
    intro i _
    change i%t = a%t ↔ i%t = a
    rw [Nat.mod_eq_of_lt (mem_range.mp ha)]
  let V := U.filter fun i => ¬i ≡ a [MOD t]
  have htotal : (H a).card + V.card = U.card := by
    rw [← he]
    exact card_filter_add_card_filter_not _
  have hsum : ((H a).card : ℚ) + V.card = U.card := by exact_mod_cast htotal
  have hpart : (U.card : ℚ) / t ≤ (H a).card := by
    rw [div_le_iff₀ (by exact_mod_cast ht), mul_comm]
    exact_mod_cast hcount
  refine ⟨a,?_⟩
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
  exact le_sub_iff_add_le.mpr ((add_le_add_right hpart _).trans_eq (by rwa [add_comm]))

private theorem greedy_on (U P : Finset ℕ) (hp : OddPrimes P) :
    ∃ c : ℕ → ℕ,
      ((U.filter fun i => ∀ p ∈ P, ¬i ≡ c p [MOD squareOrder p]).card : ℚ) ≤
        U.card * ∏ p ∈ P, (1 - 1 / (squareOrder p : ℚ)) := by
  induction P using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p P hn ih =>
    have h := hp p (mem_insert_self _ _)
    obtain ⟨a,ha⟩ := greedy_residue U (squareOrder_pos h.1 h.2)
    let V := U.filter fun i => ¬i ≡ a [MOD squareOrder p]
    have hp' : OddPrimes P := fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨c,hc⟩ := ih V hp'
    let b := Function.update c p a
    have he : (U.filter fun i => ∀ q ∈ insert p P, ¬i ≡ b q [MOD squareOrder q]) =
        (V.filter fun i => ∀ q ∈ P, ¬i ≡ c q [MOD squareOrder q]) := by
      ext i
      simp only [V, mem_filter, forall_mem_insert, b, Function.update_self, and_assoc]
      have he' (q : ℕ) (hq : q ∈ P) : Function.update c p a q = c q :=
        Function.update_of_ne (show q ≠ p from fun h => hn (h ▸ hq)) _ _
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun q => forall_congr' fun hq => by rw [he' q hq]
    refine ⟨b,?_⟩
    rw [he, prod_insert hn, ← mul_assoc]
    apply hc.trans (mul_le_mul_of_nonneg_right ha ?_)
    apply prod_nonneg
    intro q hq
    have hq' := squareOrder_pos (hp' q hq).1 (hp' q hq).2
    apply sub_nonneg.mpr
    exact div_le_self (by norm_num) (by exact_mod_cast hq')

theorem greedy_gap {P : Finset ℕ} (hp : OddPrimes P) :
    ∃ c : ℕ → ℕ, gap P c ≤ ∏ p ∈ P, (1 - 1 / (squareOrder p : ℚ)) := by
  obtain ⟨c,h⟩ := greedy_on (range (coverPeriod P)) P hp
  have he : missed P c =
      ((range (coverPeriod P)).filter fun i => ∀ p ∈ P, ¬i ≡ c p [MOD squareOrder p]) := by
    ext
    rw [missed_criterion, mem_filter, mem_range]
  refine ⟨c,?_⟩
  rw [gap, he, div_le_iff₀ (by exact_mod_cast coverPeriod_positive hp), mul_comm]
  simpa only [card_range] using h

def GapFloor (d : ℚ) : Prop :=
  ∀ P : Finset ℕ, OddPrimes P → ∀ c, 0 < gap P c → d ≤ gap P c

def OrderTail (N : ℕ) (ε : ℚ) : Prop :=
  ∀ P : Finset ℕ, OddPrimes P → (∀ p ∈ P, N < p) →
    (∑ p ∈ P, 1 / (squareOrder p : ℚ)) ≤ ε

theorem GapFloor.member {d : ℚ} (g : GapFloor d) {P : Finset ℕ}
    (hp : OddPrimes P) {c : ℕ → ℕ} (hc : MinimalExponentCover P c)
    {p : ℕ} (ph : p ∈ P) : d ≤ 1 / (squareOrder p : ℚ) := by
  have hs : OddPrimes (P.erase p) := fun q qh => hp q (mem_erase.mp qh).2
  have hh (j : ℕ) :
      (∃ q ∈ P.erase p, j ≡ c q [MOD squareOrder q]) ∨ j ≡ c p [MOD squareOrder p] := by
    obtain ⟨q,qh,h⟩ := hc.1 j
    by_cases eq : q = p
    · subst q
      exact .inr h
    exact .inl ⟨q,mem_erase.mpr ⟨eq,qh⟩,h⟩
  have hh' := completes_gap (hp p ph).1 (hp p ph).2 hs (hc.2 _ (erase_ssubset ph)) hh
  exact (g _ hs c hh'.2.1).trans hh'.2.2

private theorem small_term {d : ℚ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → Odd p → N < p → 1 / (squareOrder p : ℚ) < d := by
  obtain ⟨B, hb⟩ := exists_nat_one_div_lt hd
  refine ⟨2^B,?_⟩
  intro p hp ho h
  have ht : B < squareOrder p := by
    by_contra! hn
    have hpow : 1 < (2:ℕ)^squareOrder p :=
      Nat.one_lt_pow (squareOrder_pos hp ho).ne' (by decide)
    have hdv : p^2 ∣ 2^squareOrder p - 1 := by
      apply (Nat.modEq_iff_dvd' hpow.le).mp
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      exact (pow_orderOf_eq_one _).symm
    have hl := Nat.le_of_dvd (by omega : 0 < 2^squareOrder p - 1) hdv
    have hpp : p ≤ p^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right p hp.pos
    have hright : (2:ℕ)^squareOrder p ≤ 2^B := Nat.pow_le_pow_right (by decide) hn
    omega
  exact (one_div_le_one_div_of_le (by positivity : 0 < (B:ℚ)+1)
    (by exact_mod_cast ht : (B:ℚ)+1 ≤ squareOrder p)).trans_lt hb

private theorem prod_cost (P : Finset ℕ) (hp : OddPrimes P) :
    (∏ p ∈ P, (1 - 1 / (squareOrder p : ℚ))) *
      (1 + ∑ p ∈ P, 1 / (squareOrder p : ℚ)) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hs : OddPrimes S := fun q h => hp q (mem_insert_of_mem h)
    have hnn : 0 ≤ ∏ q ∈ S, (1 - 1 / (squareOrder q : ℚ)) := by
      refine prod_nonneg fun q h => sub_nonneg.mpr ?_
      exact div_le_self (by norm_num) (by exact_mod_cast squareOrder_pos (hs q h).1 (hs q h).2)
    rw [prod_insert hn, sum_insert hn, mul_comm (1 - _), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hnn) (ih hs)
    have ha : 0 ≤ 1 / (squareOrder p : ℚ) := by positivity
    have hb : 0 ≤ ∑ q ∈ S, 1 / (squareOrder q : ℚ) := by positivity
    nlinarith [mul_nonneg ha hb]

theorem GapFloor.bounded_tail {d : ℚ} (g : GapFloor d) (hd : 0 < d) :
    ∃ N, OrderTail N (1/d - 1) := by
  obtain ⟨N,hN⟩ := small_term hd
  refine ⟨N,?_⟩
  intro P hp ht
  obtain ⟨c,hc⟩ := greedy_gap hp
  have hne : ¬ExponentCover P c := by
    intro h
    obtain ⟨S,hs,⟨p,ph⟩,hm⟩ := minimal_exponent_subcover h
    have hq := hp p (hs ph)
    exact (not_lt_of_ge (g.member (fun q hh => hp q (hs hh)) hm ph)) (hN p hq.1 hq.2 (ht p (hs ph)))
  have hle := (g _ hp _ ((gap_pos_iff_not_cover hp c).mpr hne)).trans hc
  rw [le_sub_iff_add_le, le_div_iff₀ hd, mul_comm, add_comm]
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (prod_cost P hp)

theorem OrderTail.cauchy {M : ℚ} {N : ℕ} (h : OrderTail N M)
    {ε : ℚ} (he : 0 < ε) : ∃ T, OrderTail T ε := by
  by_contra! hn
  have big (k : ℕ) : ∃ P : Finset ℕ, OddPrimes P ∧ (∀ p ∈ P, N < p) ∧
      (k:ℚ)*ε ≤ ∑ p ∈ P, 1 / (squareOrder p : ℚ) := by
    induction k with
    | zero => exact ⟨∅, by intro p hp; simp at hp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨P,hp,ht,hb⟩ := ih
      have hf := hn (max N (P.sup id))
      unfold OrderTail at hf
      push Not at hf
      obtain ⟨Q,hq,hu,hv⟩ := hf
      have hd : Disjoint P Q := by
        refine disjoint_left.mpr fun p ph qh => ?_
        have h' : p ≤ P.sup id := le_sup (f := id) ph
        exact (not_lt_of_ge h') (lt_of_le_of_lt (le_max_right ..) (hu p qh))
      refine ⟨P ∪ Q,?_,?_,?_⟩
      · intro p h
        exact (mem_union.mp h).elim (hp p) (hq p)
      · intro p h
        exact (mem_union.mp h).elim (ht p) fun qh => (le_max_left ..).trans_lt (hu p qh)
      rw [sum_union hd, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hb hv.le
  obtain ⟨k,hk⟩ := exists_nat_gt (M/ε)
  obtain ⟨P,hp,ht,hb⟩ := big k
  exact (not_lt_of_ge (hb.trans (h _ hp ht))) ((div_lt_iff₀ he).mp hk)

theorem count_lift_range {A P S : Finset ℕ} {L : ℕ} (hp : OddPrimes A) (c : ℕ → ℕ)
    (h : ∀ i < L, i ∈ S ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p]) :
    (missed A c).card * (L / coverPeriod A) ≤ S.card + ∑ p ∈ P \ A, (hitClass L p (c p)).card := by
  let D := coverPeriod A
  have hd : 0 < D := coverPeriod_positive hp
  let F := fun p => hitClass L p (c p)
  have hle : ((missed A c) ×ˢ (range (L/D))).card ≤ (S ∪ (P \ A).biUnion F).card := by
    refine card_le_card_of_injOn (fun i => i.1+D*i.2) ?_ ?_
    · rintro ⟨j,k⟩ h'
      obtain ⟨hj,hk⟩ := mem_product.mp h'
      obtain ⟨hj',ha⟩ := missed_criterion.mp hj
      have hlt : j+D*k < L := by
        calc
          _ < D + D*k := Nat.add_lt_add_right hj' _
          _ = D*(k+1) := by rw [Nat.mul_succ, add_comm]
          _ ≤ D*(L/D) := Nat.mul_le_mul_left _ (mem_range.mp hk)
          _ ≤ L := Nat.mul_div_le L D
      apply mem_union.mpr
      rcases h _ hlt with hs | ⟨p,ph,hm⟩
      · exact .inl hs
      right
      have hmod : j+D*k ≡ j [MOD D] := Nat.add_mul_mod_self_left _ _ _
      refine mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨ph,?_⟩, mem_filter.mpr ⟨mem_range.mpr hlt,hm⟩⟩
      intro hpa
      exact ha p hpa ((hmod.symm.of_dvd (dvd_lcm (f := squareOrder) hpa)).trans hm)
    · rintro ⟨i,k⟩ hi ⟨j,l⟩ hj he
      change i+D*k = j+D*l at he
      have hi' : i < D := (missed_criterion.mp (mem_product.mp hi).1).1
      have hj' : j < D := (missed_criterion.mp (mem_product.mp hj).1).1
      have h' := congrArg (fun a => a%D) he
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi',
        Nat.mod_eq_of_lt hj'] at h'
      subst j
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he))
  rw [card_product, card_range] at hle
  exact hle.trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

private theorem count_lift {A P : Finset ℕ} (hs : A ⊆ P) (hp : OddPrimes P) (c : ℕ → ℕ) :
    (missed A c).card * (coverPeriod P / coverPeriod A) ≤
      (missed P c).card + ∑ p ∈ P \ A, (hitClass (coverPeriod P) p (c p)).card := by
  apply count_lift_range (fun p h => hp p (hs h)) c
  intro i hi
  by_cases h : i ∈ missed P c
  · exact .inl h
  right
  by_contra! hn
  exact h (missed_criterion.mpr ⟨hi,hn⟩)

theorem gap_drop_le {A P : Finset ℕ} (hs : A ⊆ P) (hp : OddPrimes P) (c : ℕ → ℕ) :
    gap A c ≤ gap P c + ∑ p ∈ P \ A, 1 / (squareOrder p : ℚ) := by
  let L := coverPeriod P
  let D := coverPeriod A
  have hd : 0 < D := coverPeriod_positive fun p h => hp p (hs h)
  have hl : 0 < L := coverPeriod_positive hp
  have hdv : D ∣ L :=
    lcm_dvd (fun p h => dvd_lcm (f := squareOrder) (hs h))
  have hrat : (D:ℚ) * (↑(L/D) : ℚ) = L := by exact_mod_cast Nat.mul_div_cancel' hdv
  have hd' : (0:ℚ) < D := by exact_mod_cast hd
  have hl' : (0:ℚ) < L := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ hl'
  rw [mul_add, gap, gap, mul_div_cancel₀ _ hl'.ne', mul_sum]
  calc
    _ = (↑(missed A c).card : ℚ) * (↑(L/D) : ℚ) := by
      change (L:ℚ) * ((missed A c).card / (D:ℚ)) = _
      field_simp
      nlinarith [congrArg (fun x : ℚ => (↑(missed A c).card : ℚ) * x) hrat]
    _ ≤ (↑(missed P c).card : ℚ) + ↑(∑ p ∈ P \ A, (hitClass L p (c p)).card) := by
      exact_mod_cast count_lift hs hp c
    _ ≤ _ := by
      rw [Nat.cast_sum]
      apply add_le_add_right
      refine sum_le_sum fun p h => ?_
      have hq := hp p (mem_sdiff.mp h).1
      exact hitClass_bound (squareOrder_pos hq.1 hq.2) _ (dvd_lcm (f := squareOrder) (mem_sdiff.mp h).1)

def SmallGapFloor (N : ℕ) (d : ℚ) : Prop :=
  ∀ A : Finset ℕ, OddPrimes A → (∀ p ∈ A, p ≤ N) → ∀ c, 0 < gap A c → d ≤ gap A c

theorem SmallGapFloor.extend {N : ℕ} {d ε : ℚ}
    (hf : SmallGapFloor N d) (ht : OrderTail N ε) : GapFloor (d - ε) := by
  intro P hp c h
  let A := P.filter (fun p => p ≤ N)
  have hs : A ⊆ P := filter_subset _ _
  have ha : OddPrimes A := fun p ph => hp p (hs ph)
  have he : 0 < gap A c := by
    apply (gap_pos_iff_not_cover ha c).mpr
    intro hc
    apply (gap_pos_iff_not_cover hp c).mp h
    intro j
    obtain ⟨p,ph,hm⟩ := hc j
    exact ⟨p,hs ph,hm⟩
  have ht' := ht (P \ A) (fun p ph => hp p (mem_sdiff.mp ph).1)
    (fun p ph => lt_of_not_ge fun hv => (mem_sdiff.mp ph).2
      (mem_filter.mpr ⟨(mem_sdiff.mp ph).1,hv⟩))
  have ha' := hf _ ha (fun p ph => (mem_filter.mp ph).2) c he
  have hr := gap_drop_le hs hp c
  linarith

theorem uniform_positive_gap_iff :
    (∃ d : ℚ, 0 < d ∧ GapFloor d) ↔
    ∃ N : ℕ, ∃ d ε : ℚ, 0 < ε ∧ ε < d ∧ SmallGapFloor N d ∧ OrderTail N ε := by
  constructor
  · rintro ⟨d,hd,g⟩
    obtain ⟨_,h⟩ := g.bounded_tail hd
    obtain ⟨N,ht⟩ := h.cauchy (show 0 < d/2 by linarith)
    exact ⟨N,d,d/2,by linarith,by linarith,fun A hp _ => g A hp,ht⟩
  rintro ⟨_,_,_,_,hl,hf,ht⟩
  exact ⟨_,sub_pos.mpr hl,hf.extend ht⟩

theorem uniform_gap_iff :
    (∃ d : ℚ, 0 < d ∧ ∀ P, OddPrimes P → ∀ c, d ≤ gap P c) ↔
    ∃ N : ℕ, ∃ d ε : ℚ, 0 < ε ∧ ε < d ∧
      (∀ P, OddPrimes P → (∀ p ∈ P, p ≤ N) → ∀ c, d ≤ gap P c) ∧ OrderTail N ε := by
  constructor
  · rintro ⟨d,hd,g⟩
    have gf : GapFloor d := fun P hp c _ => g P hp c
    obtain ⟨_,h⟩ := gf.bounded_tail hd
    obtain ⟨N,ht⟩ := h.cauchy (show 0 < d/2 by linarith)
    exact ⟨N,d,d/2,by linarith,by linarith,fun A hp _ => g A hp,ht⟩
  rintro ⟨N,d,ε,_,hl,hf,ht⟩
  refine ⟨d-ε, sub_pos.mpr hl, ?_⟩
  intro P hp c
  let A := P.filter (fun p => p ≤ N)
  have hs : A ⊆ P := filter_subset _ _
  have ht' := ht (P \ A) (fun p ph => hp p (mem_sdiff.mp ph).1)
    (fun p ph => lt_of_not_ge fun hv => (mem_sdiff.mp ph).2
      (mem_filter.mpr ⟨(mem_sdiff.mp ph).1,hv⟩))
  have ha' := hf A (fun p ph => hp p (hs ph)) (fun p ph => (mem_filter.mp ph).2) c
  have hr := gap_drop_le hs hp c
  linarith

noncomputable def orderReciprocal (p : ℕ) : ℝ :=
  if p.Prime ∧ Odd p then 1 / (squareOrder p : ℝ) else 0

private theorem reciprocal_nonneg (p : ℕ) : 0 ≤ orderReciprocal p := by
  unfold orderReciprocal
  split <;> positivity

private theorem reciprocal_eq {P : Finset ℕ} (hp : OddPrimes P) :
    ∑ p ∈ P, orderReciprocal p =
      ((∑ p ∈ P, 1 / (squareOrder p : ℚ) : ℚ) : ℝ) := by
  push_cast
  exact sum_congr rfl fun p ph => ite_eq_left (hp p ph)

theorem order_tail_iff_summable :
    (∃ N M, OrderTail N M) ↔ Summable orderReciprocal := by
  constructor
  · rintro ⟨N,M,h⟩
    apply summable_of_sum_le (c := (∑ p ∈ range (N+1), orderReciprocal p) + M)
        reciprocal_nonneg
    intro S
    let A := S.filter (· ≤ N)
    let B := S.filter (fun p => N < p ∧ p.Prime ∧ Odd p)
    have hb : OddPrimes B := fun p ph => (mem_filter.mp ph).2.2
    have hle : ∑ p ∈ B, orderReciprocal p ≤ M := by
      rw [reciprocal_eq hb]
      exact_mod_cast h _ hb fun p ph => (mem_filter.mp ph).2.1
    have ht : ∑ p ∈ S.filter (fun p => ¬p ≤ N), orderReciprocal p =
        ∑ p ∈ B, orderReciprocal p := by
      symm
      apply sum_subset
      · exact fun p ph => mem_filter.mpr ⟨(mem_filter.mp ph).1,not_le.mpr (mem_filter.mp ph).2.1⟩
      intro p ph h'
      apply ite_eq_right
      exact fun hv => h' (mem_filter.mpr ⟨(mem_filter.mp ph).1,lt_of_not_ge (mem_filter.mp ph).2,hv⟩)
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ N), ht]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg
      (fun p ph => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ph).2))
      (fun _ _ _ => reciprocal_nonneg _)) hle
  intro h
  obtain ⟨k,hk⟩ := exists_nat_gt (∑' p, orderReciprocal p)
  refine ⟨0,k,?_⟩
  intro P hp _
  have hle := (h.sum_le_tsum P (fun p _ => reciprocal_nonneg p)).trans hk.le
  rw [reciprocal_eq hp] at hle
  exact_mod_cast hle

theorem GapFloor.summable {d : ℚ} (g : GapFloor d) (hd : 0 < d) :
    Summable orderReciprocal := by
  obtain ⟨N,hN⟩ := g.bounded_tail hd
  exact order_tail_iff_summable.mp ⟨N,_,hN⟩

private theorem high_mass (h : ¬Summable orderReciprocal) (N : ℕ) (M : ℚ) :
    ∃ P : Finset ℕ, OddPrimes P ∧ (∀ p ∈ P, N < p ∧ Wieferich p) ∧
      M < ∑ p ∈ P, 1 / (squareOrder p : ℚ) := by
  classical
  by_contra! hn
  apply h
  refine order_tail_iff_summable.mp ⟨N,M+1,?_⟩
  intro S hs ht
  have hw := hn (S.filter Wieferich) (fun p ph => hs p (mem_filter.mp ph).1)
    (fun p ph => ⟨ht p (mem_filter.mp ph).1,(mem_filter.mp ph).2⟩)
  have ho := ordinary_mass (P := S.filter (fun p => ¬Wieferich p))
    (fun p ph => hs p (mem_filter.mp ph).1) fun p ph => (mem_filter.mp ph).2
  rw [← sum_filter_add_sum_filter_not S Wieferich]
  exact add_le_add hw (ho.le.trans (by norm_num))

private theorem interval_prefix {P A : Finset ℕ} (hp : OddPrimes P) (ha : OddPrimes A)
    (c : ℕ → ℕ) {x y : ℚ} (hy : y ≤ gap A c)
    (hc : gap (A ∪ P) c < y)
    (ht : ∀ p ∈ P, 1 / (squareOrder p : ℚ) < y-x) :
    ∃ S ⊆ P, x < gap (A ∪ S) c ∧ gap (A ∪ S) c < y := by
  classical
  let F := P.powerset.filter (fun S => gap (A ∪ S) c < y)
  have hf : F.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image F Finset.card hf
  obtain ⟨hsub,hsmall⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsub
  have hne : S.Nonempty := by
    by_contra! he
    rw [he,union_empty] at hsmall
    exact hy.not_gt hsmall
  obtain ⟨p,ph⟩ := hne
  have hbig : y ≤ gap (A ∪ S.erase p) c := by
    by_contra! hl
    have hh : S.erase p ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans sub),hl⟩
    exact (hmin _ hh).not_gt (card_lt_card (erase_ssubset ph))
  have has : OddPrimes (A ∪ S) := fun q qh =>
    (mem_union.mp qh).elim (ha q) (fun h => hp q (sub h))
  have hle := gap_drop_le (union_subset_union (Subset.refl A) (erase_subset p S)) has c
  have hsub' : (A ∪ S) \ (A ∪ S.erase p) ⊆ {p} := by
    intro q h
    obtain ⟨ht',hn⟩ := mem_sdiff.mp h
    have hq := (mem_union.mp ht').resolve_left fun ha' => hn (mem_union.mpr (.inl ha'))
    exact mem_singleton.mpr (Classical.byContradiction fun he => hn
      (mem_union.mpr (.inr (mem_erase.mpr ⟨he,hq⟩))))
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun q => 1 / (squareOrder q : ℚ)) hsub'
    (fun _ _ _ => by positivity)
  rw [sum_singleton] at hh
  exact ⟨S,sub,by linarith [ht p (sub ph)],hsmall⟩

private theorem greedy_extension {P A : Finset ℕ} (hp : OddPrimes P) (ha : OddPrimes A)
    (hd : Disjoint A P) (c : ℕ → ℕ) {y : ℚ} (hy : 0 < y)
    (hm : 1 / y < ∑ p ∈ P, 1 / (squareOrder p : ℚ)) :
    ∃ b : ℕ → ℕ, (∀ p ∈ A, b p = c p) ∧ gap A b = gap A c ∧ gap (A ∪ P) b < y := by
  let L := coverPeriod (A ∪ P)
  obtain ⟨a,he⟩ := greedy_on (range L) P hp
  let b := fun p => if p ∈ A then c p else a p
  have heq (p : ℕ) (ph : p ∈ A) : b p = c p := ite_eq_left ph
  have hab : missed A b = missed A c := by
    ext i
    rw [missed_criterion,missed_criterion]
    exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun ph => by
      rw [heq p ph]
  refine ⟨b,heq,by rw [gap,gap,hab],?_⟩
  have hpos : 0 < L := coverPeriod_positive fun p ph => (mem_union.mp ph).elim (ha p) (hp p)
  have hh : missed (A ∪ P) b ⊆
      ((range L).filter fun i => ∀ p ∈ P, ¬i ≡ a p [MOD squareOrder p]) := by
    intro i hi
    obtain ⟨hi',hn⟩ := missed_criterion.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr hi',?_⟩
    intro p ph
    have ha' : b p = a p := ite_eq_right (fun ht => disjoint_left.mp hd ht ph)
    rw [← ha']
    exact hn p (mem_union.mpr (.inr ph))
  rw [card_range] at he
  have ht := (show ((missed (A ∪ P) b).card : ℚ) ≤ _ from
    Nat.cast_le.mpr (card_le_card hh)).trans he
  have hz : ∏ p ∈ P, (1 - 1 / (squareOrder p : ℚ)) < y := by
    by_contra! hg
    have hpos' : 0 ≤ 1 + ∑ p ∈ P, 1 / (squareOrder p : ℚ) := by positivity
    have hle := (mul_le_mul_of_nonneg_right hg hpos').trans (prod_cost P hp)
    linarith [(div_lt_iff₀ hy).mp hm]
  rw [gap,div_lt_iff₀ (by exact_mod_cast hpos),mul_comm]
  exact lt_of_le_of_lt ht (mul_lt_mul_of_pos_left hz (by exact_mod_cast hpos))

theorem divergent_iff_dense_tails :
    ¬Summable orderReciprocal ↔
    ∀ (A : Finset ℕ), OddPrimes A → ∀ (c : ℕ → ℕ) (N : ℕ) (x y : ℚ),
      0 ≤ x → x < y → y ≤ gap A c →
      ∃ (P : Finset ℕ) (b : ℕ → ℕ), (∀ p ∈ P, N < p ∧ p ∉ A ∧ Wieferich p) ∧
        (∀ p ∈ A, b p = c p) ∧ x < gap (A ∪ P) b ∧ gap (A ∪ P) b < y := by
  constructor
  · intro h A ha c N x y hx hxy hy
    obtain ⟨D,hD⟩ := small_term (sub_pos.mpr hxy)
    obtain ⟨P,hp,ht,hm⟩ := high_mass h (max (max N D) (A.sup id)) (1/y)
    have hn (p : ℕ) (ph : p ∈ P) : p ∉ A := fun hh => by
      have hge : p ≤ A.sup id := le_sup (f := id) hh
      exact hge.not_gt ((le_max_right ..).trans_lt (ht p ph).1)
    have hd : Disjoint A P := disjoint_left.mpr fun p hh ph => hn p ph hh
    obtain ⟨b,he,hb,hg⟩ := greedy_extension hp ha hd c (hx.trans_lt hxy) hm
    obtain ⟨S,hs,hs',hu⟩ := interval_prefix hp ha b (hy.trans_eq hb.symm) hg
      (fun p ph => hD p (hp p ph).1 (hp p ph).2
        (lt_of_le_of_lt (le_max_of_le_left (le_max_right ..)) (ht p ph).1))
    exact ⟨S,b,fun p ph => ⟨(le_max_of_le_left (le_max_left ..)).trans_lt (ht p (hs ph)).1,
      hn p (hs ph), (ht p (hs ph)).2⟩,he,hs',hu⟩
  intro h hs
  obtain ⟨_,_,hm⟩ := order_tail_iff_summable.mpr hs
  obtain ⟨N,hn⟩ := hm.cauchy (show (0:ℚ) < 1/2 by norm_num)
  obtain ⟨P,b,hp,_,_,hb⟩ := h ∅ (by intro p ph; simp at ph) (fun _ => 0) N 0 (1/2)
    le_rfl (by norm_num) (by norm_num [gap,missed,coverPeriod])
  rw [empty_union] at hb
  have ho : OddPrimes P := fun p ph => ⟨(hp p ph).2.2.1,(hp p ph).2.2.2.1⟩
  linarith [hn _ ho (fun p ph => (hp p ph).1),missing_weight P b ho]

end Erdos11

#print axioms Erdos11.missed_criterion
#print axioms Erdos11.count_lift_range
#print axioms Erdos11.coverPeriod_positive
#print axioms Erdos11.gap_pos_iff_not_cover
#print axioms Erdos11.greedy_gap
#print axioms Erdos11.GapFloor.member
#print axioms Erdos11.GapFloor.bounded_tail
#print axioms Erdos11.OrderTail.cauchy
#print axioms Erdos11.gap_drop_le
#print axioms Erdos11.SmallGapFloor.extend
#print axioms Erdos11.uniform_positive_gap_iff
#print axioms Erdos11.uniform_gap_iff
#print axioms Erdos11.order_tail_iff_summable
#print axioms Erdos11.GapFloor.summable
#print axioms Erdos11.divergent_iff_dense_tails
end

@[expose] public section

open Finset Filter
namespace Erdos11

theorem slide_gap (S P : Finset ℕ) (hp : OddPrimes P) (c : ℕ → ℕ) :
    ∃ (A : Finset ℕ) (b : ℕ → ℕ), A ⊆ S ∧
      (A.card:ℝ) ≤ S.card * (gap P c:ℝ) ∧
      ∀ i ∈ S, i ∈ A ∨ ∃ p ∈ P, i ≡ b p [MOD squareOrder p] := by
  let D := coverPeriod P
  have hD : 0 < D := coverPeriod_positive hp
  let U := missed P c
  let R (t i : ℕ) := (t+i)%D ∈ U
  let A := fun t => S.filter (R t)
  have hf (i : ℕ) : ((range D).filter (fun t => R t i)).card ≤ U.card := by
    refine card_le_card_of_injOn (fun t => (t+i)%D) (fun _ h => (mem_filter.mp h).2) ?_
    intro a ha b hb e
    have hm : a ≡ b [MOD D] :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl i) (show a+i ≡ b+i [MOD D] from e)
    exact hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  have hsum : (∑ t ∈ range D, (A t).card) ≤ S.card * U.card := by
    calc
      _ = ∑ t ∈ range D, ∑ i ∈ S, if R t i then 1 else (0:ℕ) := by
        simp only [sum_boole, Nat.cast_id, A]
      _ = ∑ i ∈ S, ((range D).filter (fun t => R t i)).card := by
        rw [sum_comm]
        simp only [sum_boole,Nat.cast_id]
      _ ≤ ∑ _i ∈ S, U.card := sum_le_sum fun i _ => hf i
      _ = _ := by simp
  obtain ⟨t,ht,hmin⟩ := exists_min_image (range D) (fun t => (A t).card)
    ⟨0,mem_range.mpr hD⟩
  have ht' : (A t).card * D ≤ S.card * U.card := by
    have := (sum_le_sum hmin).trans hsum
    rw [sum_const,card_range,smul_eq_mul,mul_comm] at this
    exact this
  let b := fun p => c p + D - t
  refine ⟨A t,b,filter_subset _ _,?_,?_⟩
  · rw [gap]
    push_cast
    rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hD)]
    exact_mod_cast ht'
  intro i hi
  by_cases h : R t i
  · exact .inl (mem_filter.mpr ⟨hi,h⟩)
  right
  have he : ∃ p ∈ P, (t+i)%D ≡ c p [MOD squareOrder p] := by
    by_contra! hn
    exact h (missed_criterion.mpr ⟨Nat.mod_lt _ hD,hn⟩)
  obtain ⟨p,ph,hm⟩ := he
  have hd : squareOrder p ∣ D := dvd_lcm (f := squareOrder) ph
  have hb : t + b p ≡ c p [MOD D] := by
    rw [show t + b p = c p + D by have := mem_range.mp ht; dsimp only [b]; omega]
    exact Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  exact ⟨p,ph,Nat.ModEq.add_left_cancel (Nat.ModEq.refl t)
    ((((Nat.mod_modEq (t+i) D).symm.of_dvd hd).trans hm).trans (hb.of_dvd hd).symm)⟩

end Erdos11

#print axioms Erdos11.slide_gap
end

@[expose] public section
open Finset Filter
namespace Erdos11

private theorem choose_residue (S : Finset ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ j : ℕ, let A := S.filter (fun i => i % t ≠ j)
             (A.card : ℝ) ≤ S.card * Real.exp (-(1/(t:ℝ))) := by
  have h : ∑ j ∈ range t, S.card ≤ ∑ j ∈ range t, t * (S.filter (fun i => i%t = j)).card := by
    rw [sum_const, smul_eq_mul, card_range, ← mul_sum,
      sum_card_fiberwise_eq_card_filter S (range t) (fun i => i % t)]
    rw [filter_true_of_mem (fun i _ => mem_range.mpr (Nat.mod_lt i ht))]
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr ht.ne') h
  refine ⟨j, ?_⟩
  let B := S.filter (fun i => i%t = j)
  let A := S.filter (fun i => i%t ≠ j)
  have hsum : (B.card : ℝ) + A.card = S.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) (fun i => i % t = j))
  have hbig : (S.card : ℝ) / t ≤ B.card := by
    rw [div_le_iff₀ (by positivity : 0 < (t:ℝ)), mul_comm]
    exact_mod_cast hj
  change (A.card : ℝ) ≤ _
  calc
    _ ≤ (S.card:ℝ) * (-(1/(t:ℝ)) + 1) := by
      rw [mul_add, mul_neg, mul_one_div, mul_one]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

theorem choose_run_classes (S P : Finset ℕ) (hp : OddPrimes P) :
    ∃ (A : Finset ℕ) (c : ℕ → ℕ), A ⊆ S ∧
      (A.card:ℝ) ≤ S.card * Real.exp (-(∑ p ∈ P, 1 / (squareOrder p:ℝ))) ∧
      ∀ i ∈ S, i ∈ A ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨S,fun _ => 0,Subset.refl _, by simp, fun i h => Or.inl h⟩
  | @insert p P hn ih =>
    obtain ⟨B,c,hs,hb,hc⟩ := ih fun q h => hp q (mem_insert_of_mem h)
    obtain ⟨pp,ho⟩ := hp p (mem_insert_self ..)
    obtain ⟨j,hj⟩ := choose_residue B (squareOrder_pos pp ho)
    let A := B.filter (fun i => i % squareOrder p ≠ j)
    refine ⟨A, fun q => if q = p then j else c q, (filter_subset _ _).trans hs, ?_, ?_⟩
    · refine hj.trans ((mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq ?_)
      rw [sum_insert hn, add_comm, neg_add, Real.exp_add, mul_assoc]
    · intro i hi
      rcases hc i hi with h|⟨q,hq,he⟩
      · by_cases he : i % squareOrder p = j
        · refine Or.inr ⟨p,mem_insert_self ..,?_⟩
          simp only [ite_true, ← he]
          exact (Nat.mod_modEq i _).symm
        exact Or.inl (mem_filter.mpr ⟨h,he⟩)
      have hne : q ≠ p := fun heq => hn (heq ▸ hq)
      exact Or.inr ⟨q,mem_insert_of_mem hq, by simpa only [ite_eq_right hne]⟩

theorem thin_window (S P A : Finset ℕ) (hp : OddPrimes P) (ha : A ⊆ P) (c : ℕ → ℕ) :
    ∃ (U : Finset ℕ) (b : ℕ → ℕ), U ⊆ S ∧
      (U.card:ℝ) ≤ S.card * (gap A c:ℝ) *
        Real.exp (-(∑ p ∈ P \ A, 1 / (squareOrder p:ℝ))) ∧
      ∀ i ∈ S, i ∈ U ∨ ∃ p ∈ P, i ≡ b p [MOD squareOrder p] := by
  obtain ⟨T,a,ht,htc,hta⟩ := slide_gap S A (fun q h => hp q (ha h)) c
  obtain ⟨U,d,hu,huc,hud⟩ := choose_run_classes T (P \ A)
    (fun q h => hp q (mem_sdiff.mp h).1)
  refine ⟨U,fun p => if p ∈ A then a p else d p,hu.trans ht,
    huc.trans (mul_le_mul_of_nonneg_right htc (Real.exp_pos _).le),?_⟩
  intro i h
  rcases hta i h with ht'|⟨p,ph,he⟩
  · rcases hud i ht' with hh|⟨p,ph,he⟩
    · exact .inl hh
    obtain ⟨hp',hn⟩ := mem_sdiff.mp ph
    exact .inr ⟨p,hp',by simpa only [ite_eq_right hn]⟩
  exact .inr ⟨p,ha ph,by simpa only [ite_eq_left ph]⟩

private theorem assign_fresh (A Q : Finset ℕ) (h : A.card ≤ Q.card) :
    ∃ R ⊆ Q, R.card ≤ A.card ∧ ∃ c : ℕ → ℕ, ∀ i ∈ A, ∃ p ∈ R, c p = i := by
  induction A using Finset.induction_on generalizing Q with
  | empty => exact ⟨∅, empty_subset _, le_rfl, fun _ => 0, by simp⟩
  | @insert i A hne ih =>
    rw [card_insert_of_notMem hne] at h
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨R,hs,hr,c,hc⟩ := ih (Q.erase p) (by rw [card_erase_of_mem hp]; omega)
    have hnr : p ∉ R := fun h => notMem_erase _ _ (hs h)
    refine ⟨insert p R,insert_subset hp (hs.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hne,card_insert_of_notMem hnr]; omega,
      fun q => if q = p then i else c q, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|ha
    · exact ⟨p,mem_insert_self ..,by simp⟩
    obtain ⟨q,hq,hval⟩ := hc j ha
    exact ⟨q,mem_insert_of_mem hq, by simpa only [ite_eq_right (show q ≠ p from fun he => hnr (he ▸ hq))]⟩

private theorem complete_run {L : ℕ} (P Q : Finset ℕ) (hp : OddPrimes P) (hq : OddPrimes Q)
    (hdis : Disjoint P Q) (hsize : L ≤ Q.card) (W : Finset ℕ) (hw : W ⊆ P) (b : ℕ → ℕ) :
    ∃ R ⊆ Q, (R.card:ℝ) ≤ L * (gap W b:ℝ) * Real.exp (-(∑ p ∈ P \ W, 1 / (squareOrder p:ℝ))) ∧
      OddPrimes (P ∪ R) ∧ ∃ c, RunCover (P ∪ R) c L := by
  obtain ⟨A,c,hsub,hcard,hc⟩ := thin_window (Icc 1 L) P W hp hw b
  have hL : (Icc 1 L).card = L := by simp
  rw [hL] at hcard
  obtain ⟨R,hr,hrc,d,hd⟩ := assign_fresh A Q ((card_le_card hsub).trans (hL.le.trans hsize))
  refine ⟨R,hr,(Nat.cast_le.mpr hrc).trans hcard,?_,fun p => if p ∈ P then c p else d p,?_⟩
  · intro p h
    exact (mem_union.mp h).elim (hp p) (fun he => hq p (hr he))
  intro i h1 h2
  rcases hc i (mem_Icc.mpr ⟨h1,h2⟩) with h|⟨p,hp,he⟩
  · obtain ⟨p,hp,he⟩ := hd i h
    refine ⟨p,mem_union_right _ hp,?_⟩
    simp only [ite_eq_right (show p ∉ P from fun h => disjoint_left.mp hdis h (hr hp)),he, Nat.ModEq.refl]
  exact ⟨p,mem_union_left _ hp,by simpa only [ite_eq_left hp]⟩

private theorem order_product_bound (P : Finset ℕ) (hp : OddPrimes P) {T : ℕ}
    (ht : ∀ p ∈ P, squareOrder p ≤ T) :
    (∏ p ∈ P, p^2) ≤ 2^(T*T) ∧ P.card ≤ T*T := by
  let D := ∏ t ∈ Icc 1 T, ((2:ℕ)^t-1)
  have hpos : 0 < D := by
    apply prod_pos
    intro t h
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by have := (mem_Icc.mp h).1; omega))
  have hd (p : ℕ) (h : p ∈ P) : p^2 ∣ D := by
    have ho : 1 ≤ squareOrder p := squareOrder_pos (hp p h).1 (hp p h).2
    have he : 2 ^ squareOrder p ≡ 1 [MOD p^2] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      exact pow_orderOf_eq_one _
    exact he.symm.dvd'.trans (dvd_prod_of_mem (fun t => (2:ℕ)^t-1) (mem_Icc.mpr ⟨ho,ht p h⟩))
  have hall : (∏ p ∈ P, p^2) ∣ D := by
    clear ht
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hn ih =>
      rw [prod_insert hn]
      have hprime := (hp p (mem_insert_self ..)).1
      have hcop : (p^2).Coprime (∏ q ∈ P, q^2) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact Nat.coprime_pow_primes _ _ hprime (hp _ (mem_insert_of_mem hq)).1
          (fun h => hn (h.symm ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self ..))
        (ih (fun q h => hp q (mem_insert_of_mem h)) (fun q h => hd q (mem_insert_of_mem h)))
  have hmax : D ≤ 2^(T*T) := by
    calc
      _ ≤ ∏ _t ∈ Icc 1 T, (2:ℕ)^T :=
        Finset.prod_le_prod fun t h => (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide)
          (mem_Icc.mp h).2)
      _ = _ := by rw [prod_const, ← pow_mul]; simp
  have hbound := (Nat.le_of_dvd hpos hall).trans hmax
  refine ⟨hbound,(Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ?_⟩
  apply le_trans _ hbound
  rw [← prod_const]
  apply Finset.prod_le_prod
  intro p h
  exact (hp _ h).1.two_le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

private theorem many_small_primes (m : ℕ) (hm : 4 ≤ 2^m) :
    ∃ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ≤ 2^(m+1)) ∧ 2^m < (m+1)*Q.card := by
  let n := (2:ℕ)^m
  let Q := n.centralBinom.primeFactors
  have he : 2*n = 2^(m+1) := by simp [n,pow_succ,mul_comm]
  have hh : (2:ℕ)^n < n.centralBinom := by
    have hu := Nat.four_pow_lt_mul_centralBinom n hm
    rw [show (4:ℕ) = 2*2 by decide,mul_pow] at hu
    have hl := Nat.mul_le_mul_right n.centralBinom (show n ≤ 2^n from Nat.lt_two_pow_self.le)
    exact Nat.lt_of_mul_lt_mul_left (hu.trans_le hl)
  refine ⟨Q,fun p h => ⟨Nat.prime_of_mem_primeFactors h,?_⟩,?_⟩
  · rw [← he]
    exact Nat.le_two_mul_of_factorization_centralBinom_pos
      ((Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) (Nat.mem_primeFactors.mp h).2.1)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  refine hh.trans_le ?_
  rw [pow_mul, ← he, ← prod_const, Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero n)]
  apply Finset.prod_le_prod
  intro p _
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.pow_factorization_choose_le (by dsimp [n]; positivity)

private theorem large_window {k : ℕ} (hk : 3 ≤ k) :
    2 * (6*k+1) ≤ 2^(3*k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [show 3*(k+1) = 3*k+3 by omega,pow_add]
    omega

theorem cheap_run_of_gap_mass {k : ℕ} (hk : 3 ≤ k) (P : Finset ℕ) (hp : OddPrimes P)
    (ht : ∀ p ∈ P, squareOrder p ≤ 2^k)
    (W : Finset ℕ) (hw : W ⊆ P) (b : ℕ → ℕ)
    (hm : (32:ℝ)*k*(gap W b:ℝ) ≤ Real.exp (∑ p ∈ P \ W, 1 / (squareOrder p:ℝ))) :
    let L := 2^(3*k)
    ∃ B c, OddPrimes B ∧ RunCover B c L ∧ 4 * (∏ p ∈ B, p^2) ≤ 2^L := by
  let T := (2:ℕ)^k
  let L := (2:ℕ)^(3*k)
  have ht8 : 8 ≤ T := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have hwin : 2 * (6*k+1) ≤ L := large_window hk
  have hL : T*T*8 ≤ L := by
    have he : L = T*T*T := by dsimp [L,T]; rw [← pow_add,← pow_add]; congr 1; omega
    exact (Nat.mul_le_mul_left (T*T) ht8).trans_eq he.symm
  obtain ⟨hprod,hcard⟩ := order_product_bound P hp ht
  change (∏ p ∈ P, p^2) ≤ 2^(T*T) at hprod
  change P.card ≤ T*T at hcard
  obtain ⟨Q,hq,hqc⟩ := many_small_primes (6*k)
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ 6*k))
  have hqq : 2*L < Q.card := by
    have he : L*L = 2^(6*k) := by dsimp [L]; rw [← pow_add]; congr 1; omega
    apply Nat.lt_of_mul_lt_mul_left (a:=6*k+1)
    rw [← mul_assoc,mul_comm (6*k+1)]
    exact (Nat.mul_le_mul_right L hwin).trans_lt (he.trans_lt hqc)
  let U := Q \ insert 2 P
  have hu : L ≤ U.card := by
    have hh : (insert 2 P ∩ Q).card ≤ P.card+1 :=
      (card_le_card inter_subset_left).trans (card_insert_le _ _)
    unfold U
    rw [card_sdiff]
    omega
  have hodd : OddPrimes U := by
    intro p h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    have hpr := (hq _ h1).1
    exact ⟨hpr,hpr.odd_of_ne_two (fun e => h2 (mem_insert.mpr (Or.inl e)))⟩
  have hdis : Disjoint P U := disjoint_left.mpr fun _ h1 h2 =>
    (mem_sdiff.mp h2).2 (mem_insert_of_mem h1)
  obtain ⟨R,hr,hcost,ho,c,hc⟩ := complete_run P U hp hodd hdis hu W hw b
  have hkc : 32*k*R.card ≤ L := by
    have hpos : 0 < (32:ℝ)*k := by positivity
    have hreal : (32:ℝ)*k*R.card ≤ L := by
      apply le_trans (mul_le_mul_of_nonneg_left hcost hpos.le)
      rw [Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    exact_mod_cast hreal
  have hR : (∏ p ∈ R, p^2) ≤ 2^((6*k+1)*2*R.card) := by
    rw [pow_mul,pow_mul,← prod_const]
    apply Finset.prod_le_prod
    intro p h
    exact Nat.pow_le_pow_left (hq p (mem_sdiff.mp (hr h)).1).2 _
  refine ⟨P ∪ R,c,ho,hc,?_⟩
  rw [prod_union (Disjoint.mono_right hr hdis)]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hprod hR)).trans ?_
  rw [show (4:ℕ) = 2^2 by decide, ← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  have hh := Nat.mul_le_mul_right R.card (show 2*((6*k+1)*2) ≤ 32*k by omega)
  rw [mul_assoc 2] at hh
  change 2 + (T*T + (6*k+1)*2*R.card) ≤ L
  omega

theorem gap_mass_of_erdos_11 (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Finset ℕ, OddPrimes P →
      (∀ p ∈ P, squareOrder p ≤ 2^k) → ∀ A ⊆ P, ∀ c,
      Real.exp (∑ p ∈ P \ A, 1 / (squareOrder p:ℝ)) < (32:ℝ)*k*(gap A c:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (run_cost_of_erdos_11 h)
  refine (eventually_ge_atTop (max K 3)).mono ?_
  intro k hk P hp ht A ha c
  by_contra! hm
  obtain ⟨B,b,hb,hc,hs⟩ := cheap_run_of_gap_mass (le_of_max_le_right hk) P hp ht A ha c hm
  have hkk : K ≤ 2^(3*k) :=
    (show K ≤ 3*k by omega).trans Nat.lt_two_pow_self.le
  exact (hK _ hkk B b hb hc).not_ge hs

theorem gap_of_erdos_11 (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Finset ℕ, OddPrimes P →
      (∀ p ∈ P, squareOrder p ≤ 2^k) → ∀ c, 1 < (32:ℚ)*k*gap P c := by
  refine (gap_mass_of_erdos_11 h).mono ?_
  intro k hk P hp ht c
  have he := hk P hp ht P (Subset.refl P) c
  rw [show P \ P = ∅ by ext p; simp, sum_empty, Real.exp_zero] at he
  exact_mod_cast he

theorem order_mass_of_erdos_11 (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Finset ℕ, OddPrimes P →
      (∀ p ∈ P, squareOrder p ≤ 2^k) →
      (∑ p ∈ P, 1/(squareOrder p:ℝ)) < Real.log (32*k) := by
  refine (gap_mass_of_erdos_11 h).mono ?_
  intro k hk P hp ht
  have he := hk P hp ht ∅ (empty_subset _) (fun _ => 0)
  have hem : gap ∅ (fun _ => 0) = 1 := by simp [gap,missed,coverPeriod]
  rw [sdiff_empty,hem,Rat.cast_one,mul_one] at he
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans he)).mpr he

private theorem log_bracket {K : ℕ} (hK : 9 ≤ K) {T : ℕ} (ht : 2^K ≤ T) :
    ∃ k : ℕ, K ≤ k ∧ T ≤ 2^k ∧ 32*k ≤ T := by
  have bound (k : ℕ) (hk : 9 ≤ k) : 32*(k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  induction T, ht using Nat.le_induction with
  | base => exact ⟨K,le_rfl,le_rfl,by have := bound _ hK; omega⟩
  | succ T _ ih =>
    obtain ⟨k,hk,ha,hb⟩ := ih
    by_cases h : T+1 ≤ 2^k
    · exact ⟨k,hk,h,by omega⟩
    exact ⟨k+1,by omega,by rw [pow_succ]; omega,by have := bound _ (hK.trans hk); omega⟩

theorem threshold_of_erdos_11 (h : erdos_11) : ∃ B : ℕ, gapThreshold B := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (gap_of_erdos_11 h)
  refine ⟨2^(max n 9),?_⟩
  intro T ht P hp ho c hg
  obtain ⟨k,hk,ha,hb⟩ := log_bracket (le_max_right n 9) ht.le
  have he := hn k (le_of_max_le_left hk) P hp (fun p ph => (ho p ph).trans ha) c
  rw [div_lt_iff₀ (by exact_mod_cast (Nat.zero_lt_of_lt ht)),mul_comm]
  exact he.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hg.le)

end Erdos11

#print axioms Erdos11.choose_run_classes
#print axioms Erdos11.thin_window
#print axioms Erdos11.cheap_run_of_gap_mass
#print axioms Erdos11.gap_mass_of_erdos_11
#print axioms Erdos11.gap_of_erdos_11
#print axioms Erdos11.order_mass_of_erdos_11
#print axioms Erdos11.threshold_of_erdos_11
end

@[expose] public section

open Finset Polynomial ArithmeticFunction
namespace Erdos11

noncomputable def cycloTwo (n : ℕ) : ℕ := ((cyclotomic n ℤ).eval 2).natAbs

theorem cycloTwo_prod {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, cycloTwo d = 2^n - 1 := by
  have h := congrArg (eval (2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  rw [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at h
  have h' := congrArg Int.natAbs h
  have he : ((2:ℤ)^n-1).natAbs = (2:ℕ)^n-1 := by
    rw [show (2:ℤ)^n-1 = (((2:ℕ)^n-1:ℕ):ℤ) by rw [Nat.cast_sub (Nat.two_pow_pos _)];norm_num]
    exact Int.natAbs_natCast _
  rw [he] at h'
  rw [Int.natAbs_prod] at h'
  exact h'

private theorem positive_cycloTwo {n : ℕ} (hn : 0 < n) : 0 < cycloTwo n := by
  have he := dvd_prod_of_mem cycloTwo (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)
  rw [cycloTwo_prod hn] at he
  exact Nat.pos_of_dvd_of_pos he (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne'))

private def cycloFactor (d : ℕ) : ℚ := (1:ℚ) - 1/2^d

private theorem cycloFactor_bounds {d : ℕ} (hd : 0 < d) :
    0 < cycloFactor d ∧ cycloFactor d ≤ 1 := by
  unfold cycloFactor
  exact ⟨sub_pos.mpr (div_lt_self (by norm_num) (one_lt_pow₀ (by norm_num) hd.ne')),
    sub_le_self _ (by positivity)⟩

private theorem factor_prod {n : ℕ} (hn : 1 ≤ n) :
    1/4 + 1/(2:ℚ)^(n+1) ≤ ∏ d ∈ Icc 1 n, cycloFactor d := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [cycloFactor]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega)]
    have ht := (cycloFactor_bounds (show 0 < n+1 by omega)).1.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih ht)
    have hu : 1/(2:ℚ)^(n+1) ≤ 1/4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact (show (4:ℚ) = 2^2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have h : 1/(2:ℚ)^(n+1+1) = 1/(2:ℚ)^(n+1)/2 := by rw [pow_succ _ (n+1),← div_div]
    rw [h,cycloFactor]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(2:ℚ)^(n+1)) (sub_nonneg.mpr hu)]

private theorem factor_subset {n : ℕ} (hn : 0 < n) :
    (1:ℚ)/4 ≤ ∏ d ∈ n.divisors, cycloFactor d := by
  have hs : n.divisors ⊆ Icc 1 n := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have h := factor_prod hn
  rw [← prod_sdiff hs] at h
  have hu : ∏ d ∈ Icc 1 n \ n.divisors, cycloFactor d ≤ 1 :=
    prod_le_one₀ (fun _ h => (cycloFactor_bounds (mem_Icc.mp (mem_sdiff.mp h).1).1).1.le)
      fun _ h => (cycloFactor_bounds (mem_Icc.mp (mem_sdiff.mp h).1).1).2
  have hp : 0 ≤ ∏ d ∈ n.divisors, cycloFactor d := prod_nonneg fun _ hd =>
    (cycloFactor_bounds (Nat.pos_of_mem_divisors hd)).1.le
  exact (le_add_of_nonneg_right (by positivity)).trans
    (h.trans ((mul_le_mul_of_nonneg_right hu hp).trans_eq (one_mul _)))

theorem cycloTwo_lower {n : ℕ} (hn : 0 < n) :
    2 ^ n.totient ≤ 4 * cycloTwo n := by
  let f := fun d : ℕ => (cycloTwo d : ℚ) / 2^d.totient
  have hf (d : ℕ) (hd : 0 < d) : f d ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (positive_cycloTwo hd).ne') (by positivity)
  have hg (d : ℕ) (hd : 0 < d) : cycloFactor d ≠ 0 := (cycloFactor_bounds hd).1.ne'
  have he (d : ℕ) (hd : 0 < d) : ∏ j ∈ d.divisors, f j = cycloFactor d := by
    unfold f cycloFactor
    rw [prod_div_distrib, ← Nat.cast_prod, cycloTwo_prod hd, prod_pow_eq_pow_sum,
      Nat.sum_totient, Nat.cast_sub (Nat.two_pow_pos _), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [sub_div,div_self (by positivity)]
  have ho := (prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf hg).mp he n hn
  have hle : (1:ℚ)/4 ≤ f n := by
    refine le_trans (factor_subset hn) ?_
    rw [← ho, Nat.prod_divisorsAntidiagonal' (fun i j => cycloFactor j ^ moebius i)]
    apply prod_le_prod₀ (fun d hd => (cycloFactor_bounds (Nat.pos_of_mem_divisors hd)).1.le)
    intro d hd
    obtain ⟨h0,h1⟩ := cycloFactor_bounds (Nat.pos_of_mem_divisors hd)
    rcases moebius_eq_or (n/d) with h|h|h
    · rw [h,zpow_zero]; exact h1
    · rw [h,zpow_one]
    · rw [h,zpow_neg_one]
      exact h1.trans ((one_le_inv₀ h0).mpr h1)
  unfold f at hle
  rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm (cycloTwo n:ℚ)] at hle
  exact_mod_cast hle

private theorem totient_sqrt_two (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  let R := ∏ p ∈ n.primeFactors, p
  let B := ∏ p ∈ n.primeFactors, (p-1)
  have hr : R ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have hrp : 0 < R := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) (Nat.pos_of_ne_zero hn)
  have hsmall : (∏ p ∈ n.primeFactors.erase 2, p) ≤
      (∏ p ∈ n.primeFactors.erase 2, (p-1)) ^ 2 := by
    rw [← prod_pow]
    apply prod_le_prod
    intro p ph
    obtain ⟨h2,h⟩ := mem_erase.mp ph
    have h3 : 3 ≤ p := by have := (Nat.prime_of_mem_primeFactors h).two_le; omega
    have hb : p = (p-1)+1 := by omega
    nlinarith [show 2 ≤ p-1 by omega]
  have hR : R ≤ 2 * B ^ 2 := by
    unfold R B
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← mul_prod_erase _ (fun p => p) h2,← mul_prod_erase _ (fun p => p-1) h2, show (2:ℕ)-1 = 1 by decide, one_mul]
      exact Nat.mul_le_mul_left 2 hsmall
    rw [erase_eq_of_notMem h2] at hsmall
    omega
  have he : n.totient * R = n * B := Nat.totient_mul_prod_primeFactors n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R^2 by positivity)
  calc
    n * R^2 = n * (R * R) := by ring
    _ ≤ n * (n * (2 * B^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hR)
    _ = 2 * (n * B)^2 := by ring
    _ = 2 * n.totient^2 * R^2 := by rw [← he]; ring

theorem cycloTwo_gt {n : ℕ} (hn : 163 ≤ n) : n < cycloTwo n := by
  have ht := totient_sqrt_two n
  have hg : 10 ≤ n.totient := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show n.totient ≤ 9 by omega) 2
    omega
  have h (t : ℕ) (h10 : 10 ≤ t) : 8*t^2 < 2^t := by
    induction t, h10 using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ 2 t]; nlinarith
  have he := cycloTwo_lower (show 0 < n by omega)
  linarith [h _ hg]

end Erdos11

#print axioms Erdos11.cycloTwo_prod
#print axioms Erdos11.cycloTwo_lower
#print axioms Erdos11.cycloTwo_gt
end

@[expose] public section
open Finset
namespace Erdos11

theorem order_dvd_mersenne (p m : ℕ) :
    orderOf (2 : ZMod p) ∣ m ↔ p ∣ 2^m-1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.two_pow_pos m),
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, eq_comm]

private theorem linear_powers {p x : ℕ} (h : p ∣ x-1) (hx : 1 ≤ x) :
    ∃ c : ZMod (p^2), ∀ m : ℕ, (x : ZMod (p^2))^m = 1 + (m:ZMod (p^2)) * ((p:ZMod (p^2)) * c) := by
  obtain ⟨z,hz⟩ := h
  have he : (x:ZMod (p^2)) = 1 + p * z := by
    have hh := congrArg (fun a : ℕ => (a:ZMod (p^2))) (show x = 1 + p * z by omega)
    simpa using hh
  have hn : (p:ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  refine ⟨z,?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (x:ZMod (p^2)) m,ih,he,Nat.cast_succ]
    linear_combination (m:ZMod (p^2)) * z^2 * hn

theorem mersenne_geom (a b : ℕ) :
    (2:ℕ)^(a*b)-1 = (2^a-1) * ∑ i ∈ range b, (2^a)^i := by
  have h : 1 ≤ (2:ℕ)^a := Nat.two_pow_pos _
  rw [pow_mul]
  have he := geom_sum_mul_add ((2:ℕ)^a-1) b
  rw [Nat.sub_add_cancel h, mul_comm _ ((2:ℕ)^a-1)] at he
  omega

private theorem geometric_mod {p x n : ℕ} (hd : p ∣ x-1) (hx : 1 ≤ x)
    (h : p ∣ ∑ i ∈ range n, x^i) : p ∣ n := by
  have he : (x:ZMod p) = 1 := by
    have hh := (Nat.modEq_iff_dvd' hx).mpr hd
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at hh
    exact hh.symm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum] at h
  simp only [Nat.cast_pow,he,one_pow,sum_const, card_range,nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

theorem geometric_square {p x : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ x-1) (hx : 1 ≤ x) : ¬p^2 ∣ ∑ i ∈ range p, x^i := by
  intro hs
  have hsum : p ∣ ∑ i ∈ range p, i := by
    apply (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_right
    rw [sum_range_id_mul_two]
    exact dvd_mul_right ..
  obtain ⟨z,hz⟩ := hsum
  obtain ⟨c,hc⟩ := linear_powers hd hx
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum] at hs
  simp only [Nat.cast_pow,hc,sum_add_distrib,sum_const, card_range,nsmul_one,← sum_mul] at hs
  rw [← Nat.cast_sum (R := ZMod (p^2)) (range p) (fun i => i),hz,Nat.cast_mul] at hs
  have hn : (p:ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hpp : (p:ZMod (p^2)) = 0 := by
    linear_combination hs - (z:ZMod (p^2))*c*hn
  have hpp' := (ZMod.natCast_eq_zero_iff _ _).mp hpp
  exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [pow_two] using hpp'))

private theorem cycloTwo_geom (d q : ℕ) (hd : 0 < d) (hq : q.Prime) :
    cycloTwo (d*q) ∣ ∑ i ∈ range q, ((2:ℕ)^d)^i := by
  have hn := Nat.mul_pos hd hq.pos
  have hs := Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_right d q)
  have he : d < d*q := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hd
  have hm : d*q ∈ (d*q).divisors \ d.divisors :=
    mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩,fun h => he.not_ge (Nat.divisor_le h)⟩
  have ht := dvd_prod_of_mem cycloTwo hm
  have hl : 0 < (2:ℕ)^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  apply Nat.dvd_of_mul_dvd_mul_left hl
  rw [← mersenne_geom,← cycloTwo_prod hn,← prod_sdiff hs,cycloTwo_prod hd,mul_comm _ (2^d-1)]
  exact Nat.mul_dvd_mul_left _ ht

private theorem exceptional_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hc : p ∣ cycloTwo n) (hnot : orderOf (2:ZMod p) ≠ n) :
    p ∣ n ∧ ¬ p^2 ∣ cycloTwo n := by
  have ht := dvd_prod_of_mem cycloTwo (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)
  rw [cycloTwo_prod hn] at ht
  have hx := hc.trans ht
  have ho : Odd p := by
    apply hp.odd_of_ne_two
    rintro rfl
    have := dvd_pow_self 2 hn.ne'
    have := Nat.two_pow_pos n
    omega
  let a := orderOf (2 : ZMod p)
  obtain ⟨b,hb⟩ := (order_dvd_mersenne p n).mpr hx
  change n = a * b at hb
  have hb' : b ≠ 1 := by
    rintro rfl
    rw [mul_one] at hb
    exact hnot hb.symm
  obtain ⟨q,hq,w,hw⟩ := Nat.exists_prime_and_dvd hb'
  let d := a*w
  have hnd : d*q = n := by rw [hb,hw]; unfold d; ring
  have hdp : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hnd;omega
  have hg := cycloTwo_geom d q hdp hq
  rw [hnd] at hg
  have hd := (order_dvd_mersenne p d).mp (dvd_mul_right a w)
  have hh := geometric_mod hd (Nat.two_pow_pos _) (hc.trans hg)
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hh
  subst q
  exact ⟨hnd ▸ dvd_mul_left _ _,fun h => geometric_square hp ho hd (Nat.two_pow_pos _) (h.trans hg)⟩

private theorem primitive_two_of_gt {n : ℕ} (hpos : 0 < n) (hgt : n < cycloTwo n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ orderOf (2:ZMod p) = n := by
  by_contra! h
  have bad (p : ℕ) (hp : p.Prime) (hd : p ∣ cycloTwo n) :
      p ∣ n ∧ ¬ p^2 ∣ cycloTwo n := by
    apply exceptional_prime hpos hp hd
    apply h p hp
    have ht := dvd_prod_of_mem cycloTwo (Nat.mem_divisors.mpr ⟨dvd_refl n,hpos.ne'⟩)
    rw [cycloTwo_prod hpos] at ht
    apply hp.odd_of_ne_two
    rintro rfl
    have := hd.trans ht
    have := dvd_pow_self 2 hpos.ne'
    have := Nat.two_pow_pos n
    omega
  have hsq : Squarefree (cycloTwo n) := Nat.squarefree_iff_prime_squarefree.mpr
    fun p hp h => (bad p hp (dvd_of_mul_left_dvd h)).2 (by rwa [pow_two])
  have hdiv : cycloTwo n ∣ n := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (show (cycloTwo n).primeFactors ⊆ n.primeFactors from
      fun p ph => Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors ph,(bad p (Nat.prime_of_mem_primeFactors ph)
          (Nat.dvd_of_mem_primeFactors ph)).1,hpos.ne'⟩)).trans (Nat.prod_primeFactors_dvd n)
  exact hgt.not_ge (Nat.le_of_dvd hpos hdiv)

private theorem order_minimal {n p : ℕ} (hn : 0 < n)
    (hd : p ∣ 2^n-1) (hm : ∀ i : Fin n, 0 < i.val → ¬p ∣ 2^i.val-1) :
    orderOf (2:ZMod p) = n := by
  have ht := (order_dvd_mersenne p n).mpr hd
  have hne : orderOf (2:ZMod p) ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at ht
    exact hn.ne' ht
  exact (Nat.le_of_dvd hn ht).antisymm (le_of_not_gt (fun h =>
    hm ⟨_,h⟩ (Nat.pos_of_ne_zero hne) ((order_dvd_mersenne p _).mp (dvd_refl _))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem finite_totient : ∀ n : Fin 163, 2 ≤ n.val → n.val ≠ 6 →
    4*n.val < 2^n.val.totient ∨ ∃ p : Fin 32, p.val.Prime ∧ Odd p.val ∧
    p.val ∣ 2^n.val-1 ∧ ∀ i : Fin n.val, 0 < i.val → ¬p.val ∣ 2^i.val-1 := by decide +kernel

theorem primitive_two {n : ℕ} (hn : 2 ≤ n) (he : n ≠ 6) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ orderOf (2:ZMod p) = n := by
  by_cases hl : 163 ≤ n
  · exact primitive_two_of_gt (by omega) (cycloTwo_gt hl)
  rcases finite_totient ⟨n,by omega⟩ hn he with h|⟨p,hp,ho,hd,hm⟩
  · change 4*n < 2^n.totient at h
    exact primitive_two_of_gt (by omega) (by linarith [cycloTwo_lower (n:=n) (by omega)])
  exact ⟨p,hp,ho,order_minimal (by omega) hd hm⟩

theorem cyclo_square_order {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hs : p^2 ∣ cycloTwo n) : Odd p ∧ squareOrder p = n := by
  have hu : p ∣ cycloTwo n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs
  have he : orderOf (2:ZMod p) = n := by
    by_contra hne
    exact (exceptional_prime hn hp hu hne).2 hs
  have ht := dvd_prod_of_mem cycloTwo (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)
  rw [cycloTwo_prod hn] at ht
  have hf : squareOrder p ∣ n := (order_dvd_mersenne (p^2) n).mpr (hs.trans ht)
  refine ⟨?_,Nat.dvd_antisymm hf ?_⟩
  · apply hp.odd_of_ne_two
    rintro rfl
    have := hu.trans ht
    have := dvd_pow_self 2 hn.ne'
    have := Nat.two_pow_pos n
    omega
  rw [← he]
  exact (order_dvd_mersenne _ _).mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans
    ((order_dvd_mersenne (p^2) _).mp (dvd_refl (squareOrder p))))

end Erdos11

#print axioms Erdos11.order_dvd_mersenne
#print axioms Erdos11.mersenne_geom
#print axioms Erdos11.geometric_square
#print axioms Erdos11.primitive_two
#print axioms Erdos11.cyclo_square_order
end

@[expose] public section
open Finset Filter
namespace Erdos11

private theorem exp_count (X : ℕ) (B : Finset ℕ) (hb : B ⊆ Icc 1 X) :
    (X:ℝ)+1 ≤ ((X - B.card:ℕ) + 1:ℝ) * Real.exp (∑ i ∈ B, 1/(i:ℝ)) := by
  induction X generalizing B with
  | zero =>
    have he : B = ∅ := by simpa using hb
    simp [he]
  | succ X ih =>
    by_cases h : X+1 ∈ B
    · have he : B.erase (X+1) ⊆ Icc 1 X := by
        intro d hd
        obtain ⟨hne,hd⟩ := mem_erase.mp hd
        have := mem_Icc.mp (hb hd)
        exact mem_Icc.mpr ⟨this.1,by omega⟩
      have hc : X+1-B.card = X-(B.erase (X+1)).card := by
        rw [card_erase_of_mem h]
        have := card_pos.mpr (show B.Nonempty from ⟨_,h⟩)
        omega
      rw [hc,← sum_erase_add _ _ h, Real.exp_add,← mul_assoc,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih _ he) (Real.exp_pos _).le)
      calc
        _ = ((X:ℝ)+1)*(1/((X:ℝ)+1)+1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    · have he : B ⊆ Icc 1 X := by
        intro d hd
        have hne : d ≠ X+1 := fun e => h (e ▸ hd)
        have := mem_Icc.mp (hb hd)
        exact mem_Icc.mpr ⟨this.1,by omega⟩
      have hs : B.card ≤ X := by simpa using card_le_card he
      have hl : 1 ≤ Real.exp (∑ i ∈ B, 1/(i:ℝ)) :=
        Real.one_le_exp_iff.mpr (sum_nonneg (fun i _ => by positivity))
      rw [show X+1-B.card = X-B.card+1 by omega,Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add (ih _ he) hl

def freeOrder (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → squareOrder p ≠ d

open scoped Classical in
noncomputable def freeOrders (T : ℕ) : Finset ℕ := (Icc 1 T).filter freeOrder

private theorem support_image {T : ℕ} (B : Finset ℕ) (ht : ∀ d ∈ B, d ≤ T)
    (hb : ∀ d ∈ B, ¬freeOrder d) :
    ∃ P : Finset ℕ, OddPrimes P ∧ (∀ p ∈ P, squareOrder p ≤ T) ∧
      (∑ d ∈ B, 1/(d:ℝ)) = ∑ p ∈ P, 1/(squareOrder p:ℝ) := by
  classical
  have hx (d : ℕ) (hd : d ∈ B) : ∃ p : ℕ, p.Prime ∧ Odd p ∧ squareOrder p = d := by
    have hh := hb d hd
    unfold freeOrder at hh
    push Not at hh
    exact hh
  let f := fun d => if h : d ∈ B then (hx d h).choose else 0
  have hf (d : ℕ) (hd : d ∈ B) : (f d).Prime ∧ Odd (f d) ∧ squareOrder (f d) = d := by
    dsimp only [f]
    rw [dite_eq_left hd]
    exact (hx d hd).choose_spec
  have hi : Set.InjOn f (B : Set ℕ) := by
    intro d hd e he hh
    rw [← (hf d hd).2.2,← (hf e he).2.2,hh]
  refine ⟨B.image f,?_,?_,?_⟩
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact ⟨(hf d hd).1,(hf d hd).2.1⟩
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    rw [(hf d hd).2.2]
    exact ht d hd
  rw [sum_image hi]
  refine sum_congr rfl ?_
  intro d hd
  rw [(hf d hd).2.2]

theorem support_weight_of_erdos_11 (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ B : Finset ℕ, (∀ d ∈ B, d ≤ 2^k) →
      (∀ d ∈ B, ¬freeOrder d) → (∑ d ∈ B, 1/(d:ℝ)) < Real.log (32*k) := by
  refine (order_mass_of_erdos_11 h).mono ?_
  intro k hk B ht hb
  obtain ⟨P,hp,he,hm⟩ := support_image B ht hb
  exact hm.trans_lt (hk P hp he)

theorem exceptions_of_order_mass {k : ℕ} (hk : 3 ≤ k) (P : Finset ℕ)
    (hp : OddPrimes P) (ht : ∀ p ∈ P, squareOrder p ≤ 2^k)
    (hm : (32:ℝ)*k ≤ Real.exp (∑ p ∈ P, 1/(squareOrder p:ℝ))) :
    ∃ n : ℕ, 2^(2^(3*k)) < n ∧ n < 2^(2^(3*k)+1) ∧ Odd n ∧ ¬One n := by
  have hem : gap ∅ (fun _ => 0) = 1 := by simp [gap,missed,coverPeriod]
  obtain ⟨B,c,hb,hc,hw⟩ := cheap_run_of_gap_mass hk P hp ht ∅ (empty_subset _)
    (fun _ => 0) (by rwa [hem,sdiff_empty,Rat.cast_one,mul_one])
  obtain ⟨n,hlo,_,he⟩ := exceptions_of_run (r:=1) hb hc le_rfl (by simpa)
  obtain ⟨hhi,hn,hno⟩ := he 0 (by decide)
  rw [mul_zero,add_zero] at hhi hn hno
  exact ⟨n,hlo,hhi,hn,hno⟩

theorem low_supply_exception {k : ℕ} (hk : 3 ≤ k)
    (h : 32*k*((freeOrders (2^k)).card+1) ≤ 2^k+1) :
    ∃ n : ℕ, 2^(2^(3*k)) < n ∧ n < 2^(2^(3*k)+1) ∧ Odd n ∧ ¬One n := by
  classical
  let T := (2:ℕ)^k
  let B := (Icc 1 T).filter (fun d => ¬freeOrder d)
  have hcard : B.card+(freeOrders T).card = T := by
    unfold freeOrders B
    rw [add_comm,card_filter_add_card_filter_not,Nat.card_Icc,Nat.add_sub_cancel]
  have hs : B ⊆ Icc 1 T := filter_subset _ _
  obtain ⟨P,hp,ht,hm⟩ := support_image B (fun _ h => (mem_Icc.mp (hs h)).2)
    (fun _ h => (mem_filter.mp h).2)
  refine exceptions_of_order_mass hk P hp ht ?_
  rw [← hm]
  have hl := exp_count T B hs
  rw [show T-B.card = (freeOrders T).card by omega, mul_comm] at hl
  refine le_of_mul_le_mul_right (le_trans ?_ hl) (by positivity)
  exact_mod_cast h

theorem order_supply_of_erdos_11 (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, 2^k+1 < 32*k*((freeOrders (2^k)).card+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine (eventually_ge_atTop (max N 3)).mono ?_
  intro k hk
  by_contra! hs
  obtain ⟨n,hlo,_,hn,hno⟩ := low_supply_exception (le_of_max_le_right hk) hs
  have hu : 3*k < 2^(3*k) := Nat.lt_two_pow_self
  have hv : 2^(3*k) < 2^(2^(3*k)) := Nat.lt_two_pow_self
  exact hno (hN n (by omega) hn)

private theorem free_ne_six {d : ℕ} (hf : freeOrder d) : d ≠ 6 := by
  rintro rfl
  exact hf 3 Nat.prime_three (by decide)
    (order_minimal (p:=3^2) (by decide) (by decide) (by decide))

theorem squarefree_of_freeOrder {d : ℕ} (hd : 0 < d) (hf : freeOrder d) :
    Squarefree (cycloTwo d) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp he
  rw [← pow_two] at he
  obtain ⟨ho,he⟩ := cyclo_square_order hd hp he
  exact hf p hp ho he

def ordinaryCyclo (d : ℕ) : Prop :=
  Squarefree (cycloTwo d) ∧
  (∃ p : ℕ, p.Prime ∧ Odd p ∧ orderOf (2:ZMod p) = d) ∧
  ∀ p : ℕ, p.Prime → Odd p → orderOf (2:ZMod p) = d → ¬Wieferich p

theorem missed_cyclo_weight (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ B ⊆ Icc 2 (2^k),
      (∀ d ∈ B, ¬ordinaryCyclo d) → (∑ d ∈ B, 1/(d:ℝ)) < Real.log (32*k) := by
  refine (support_weight_of_erdos_11 h).mono ?_
  intro k hk B hs hb
  apply hk B (fun _ h => (mem_Icc.mp (hs h)).2)
  intro d hd hf
  have h1 := (mem_Icc.mp (hs hd)).1
  exact hb d hd ⟨squarefree_of_freeOrder (by omega) hf,primitive_two h1 (free_ne_six hf),
    fun p hp ho he hw => hf p hp ho ((wieferich_prime_order_eq hw).symm.trans he)⟩

open scoped Classical in
noncomputable def squarefreeCyclo (T : ℕ) : Finset ℕ :=
  (Icc 1 T).filter (fun d => Squarefree (cycloTwo d))

open scoped Classical in
noncomputable def ordinaryPrimes (T : ℕ) : Finset ℕ :=
  (Icc 3 (2^T-1)).filter (fun p =>
    p.Prime ∧ Odd p ∧ ¬Wieferich p ∧ orderOf (2:ZMod p) ≤ T)

theorem freeOrder_counts (T : ℕ) :
    (freeOrders T).card ≤ (squarefreeCyclo T).card ∧
    (freeOrders T).card ≤ (ordinaryPrimes T).card+1 := by
  classical
  constructor
  · apply card_le_card
    intro d hd
    obtain ⟨hi,hf⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hi,squarefree_of_freeOrder (mem_Icc.mp hi).1 hf⟩
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  have hs : freeOrders T ⊆ (ordinaryPrimes T).image f ∪ Icc 1 1 := by
    intro d hd
    obtain ⟨hi,hf⟩ := mem_filter.mp hd
    obtain ⟨h1,ht⟩ := mem_Icc.mp hi
    by_cases hu : 2 ≤ d
    · obtain ⟨p,hp,ho,he⟩ := primitive_two hu (free_ne_six hf)
      have hw : ¬Wieferich p :=
        fun hw => hf p hp ho ((wieferich_prime_order_eq hw).symm.trans he)
      have hdv := (order_dvd_mersenne p d).mp (dvd_of_eq he)
      have hpd := Nat.le_of_dvd (Nat.sub_pos_of_lt
        (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : d ≠ 0))) hdv
      have hdt := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht
      have hp2 := hp.two_le
      have ho' := Nat.odd_iff.mp ho
      exact mem_union_left _ (mem_image.mpr ⟨p,mem_filter.mpr
        ⟨mem_Icc.mpr (by omega),hp,ho,hw,he.trans_le ht⟩,he⟩)
    exact mem_union_right _ (mem_Icc.mpr (by omega))
  refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.add_le_add_right card_image_le _

theorem cyclo_supply_dichotomy {k : ℕ} (hk : 3 ≤ k) :
    (2^k+1 < 32*k*((squarefreeCyclo (2^k)).card+1) ∧
      2^k+1 < 32*k*((ordinaryPrimes (2^k)).card+2)) ∨
    ∃ n : ℕ, 2^(2^(3*k)) < n ∧ n < 2^(2^(3*k)+1) ∧ Odd n ∧ ¬One n := by
  by_cases h : 32*k*((freeOrders (2^k)).card+1) ≤ 2^k+1
  · exact Or.inr (low_supply_exception hk h)
  obtain ⟨h₁,h₂⟩ := freeOrder_counts (2^k)
  exact Or.inl ⟨(lt_of_not_ge h).trans_le (Nat.mul_le_mul_left _ (by omega)),
    (lt_of_not_ge h).trans_le (Nat.mul_le_mul_left _ (by omega))⟩

theorem cyclo_supply_of_erdos_11 (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, 2^k+1 < 32*k*((squarefreeCyclo (2^k)).card+1) ∧
      2^k+1 < 32*k*((ordinaryPrimes (2^k)).card+2) := by
  refine (order_supply_of_erdos_11 h).mono ?_
  intro k hk
  obtain ⟨h₁,h₂⟩ := freeOrder_counts (2^k)
  exact ⟨hk.trans_le (Nat.mul_le_mul_left _ (by omega)),
    hk.trans_le (Nat.mul_le_mul_left _ (by omega))⟩

end Erdos11

#print axioms Erdos11.support_weight_of_erdos_11
#print axioms Erdos11.exceptions_of_order_mass
#print axioms Erdos11.low_supply_exception
#print axioms Erdos11.order_supply_of_erdos_11
#print axioms Erdos11.squarefree_of_freeOrder
#print axioms Erdos11.missed_cyclo_weight
#print axioms Erdos11.freeOrder_counts
#print axioms Erdos11.cyclo_supply_dichotomy
#print axioms Erdos11.cyclo_supply_of_erdos_11
end

@[expose] public section
open Finset Filter
namespace Erdos11

def ordinaryBlock (m i : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → m*(i-1) < d → d ≤ m*i → ordinaryCyclo d

open scoped Classical in
theorem ordinary_blocks (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ m N : ℕ, 0 < m → m*N ≤ 2^k →
      N+1 < (32*k)^m * (((Icc 1 N).filter (ordinaryBlock m)).card+1) := by
  classical
  refine ((missed_cyclo_weight h).and (eventually_ge_atTop 1)).mono ?_
  rintro k ⟨hk,hk1⟩ m N hm hN
  let B := (Icc 1 N).filter (fun i => ¬ordinaryBlock m i)
  have hb : B ⊆ Icc 1 N := filter_subset _ _
  have he (i : ℕ) (hi : i ∈ B) :
      ∃ d : ℕ, 2 ≤ d ∧ m*(i-1) < d ∧ d ≤ m*i ∧ ¬ordinaryCyclo d := by
    have := (mem_filter.mp hi).2
    unfold ordinaryBlock at this
    push Not at this
    exact this
  choose! f h2 hl hu hn using he
  have hmono (i j : ℕ) (hi : i ∈ B) (hj : j ∈ B) (he : i < j) : f i < f j :=
    (hu i hi).trans_lt ((Nat.mul_le_mul_left m (show i ≤ j-1 by omega)).trans_lt (hl j hj))
  have hinj : Set.InjOn f B := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun hlt => (hmono j i hj hi hlt).ne he.symm)
      (le_of_not_gt fun hlt => (hmono i j hi hj hlt).ne he)
  have ht := hk (B.image f) (by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨h2 i hi,(hu i hi).trans ((Nat.mul_le_mul_left m
      (mem_Icc.mp (hb hi)).2).trans hN)⟩) (by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact hn i hi)
  rw [sum_image hinj] at ht
  have hs : (∑ i ∈ B, 1/(i:ℝ)) < m*Real.log (32*k) := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left ht (by positivity : 0 < (m:ℝ)))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' : 0 < i := (mem_Icc.mp (hb hi)).1
    have hf' : 0 < f i := lt_of_lt_of_le (by decide) (h2 _ hi)
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hu i hi
  have hpos : 0 < k := hk1
  have hlog := Real.exp_lt_exp.mpr hs
  rw [Real.exp_nat_mul,Real.exp_log (by positivity)] at hlog
  have hc : N-B.card = ((Icc 1 N).filter (ordinaryBlock m)).card := by
    have := card_filter_add_card_filter_not (s := Icc 1 N) (ordinaryBlock m)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at this
    exact Nat.sub_eq_of_eq_add this.symm
  have hr := (exp_count N B hb).trans_lt (mul_lt_mul_of_pos_left hlog (by positivity))
  rw [hc,mul_comm] at hr
  exact_mod_cast hr

theorem late_ordinary_block (h : erdos_11) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ i : ℕ, N < i ∧ ordinaryBlock m i := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ordinary_blocks h)
  let u := K+m+N+8
  let k := (2:ℕ)^u
  let X := (32*k)^m*(N+1)
  have hk : u < k := Nat.lt_two_pow_self
  have big (v : ℕ) (hv : 8 ≤ v) : v*(v+7) ≤ 2^v := by
    induction v,hv using Nat.le_induction with
    | base => decide
    | succ v h ih => rw [pow_succ]; nlinarith
  have hm' : m ≤ u := by dsimp only [u]; omega
  have hN : N+1 ≤ u := by dsimp only [u]; omega
  have hx : m*X ≤ 2^k := by
    have he : 32*k = 2^(5+u) := by rw [pow_add]; rfl
    unfold X
    rw [he,← pow_mul]
    calc
      _ ≤ 2^u * (2^((5+u)*m) * 2^u) :=
        Nat.mul_le_mul (hm'.trans hk.le) (Nat.mul_le_mul_left _ (hN.trans hk.le))
      _ = (2:ℕ)^(u+((5+u)*m+u)) := by rw [← pow_add,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_trans
        (show u+((5+u)*m+u) ≤ u*(u+7) by nlinarith) (big u (by dsimp [u];omega)))
  have he := hK k (by dsimp only [u] at hk; omega) m X hm hx
  by_contra! hn
  have hs : (Icc 1 X).filter (ordinaryBlock m) ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,le_of_not_gt (fun ht => hn i ht hb)⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.not_lt_of_ge (Nat.le_succ X))
    (he.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1)))

theorem progression_ordinary (h : erdos_11) {m : ℕ} (hm : 0 < m) (a N : ℕ) :
    ∃ p j : ℕ, N < j ∧ p.Prime ∧ Odd p ∧ ¬Wieferich p ∧
      orderOf (2:ZMod p) = a+m*j ∧ Squarefree (cycloTwo (a+m*j)) := by
  let b := m*(a+1)
  obtain ⟨i,hi,ho⟩ := late_ordinary_block h (m:=b) (by dsimp [b]; positivity) (N+1)
  let j := (a+1)*(i-1)+1
  have hj : i ≤ j := by
    have := Nat.le_mul_of_pos_left (i-1) (show 0 < a+1 by omega)
    dsimp [j]
    omega
  have he : a+m*j = b*(i-1)+(a+m) := by dsimp only [j,b]; ring
  have hle : a+m*j ≤ b*i := by
    rw [he,show b*i = b*(i-1)+b by rw [← mul_add_one,Nat.sub_add_cancel (by omega)]]
    apply Nat.add_le_add_left
    dsimp only [b]
    nlinarith
  obtain ⟨hs,⟨p,hp,hodd,hord⟩,hw⟩ := ho (a+m*j)
    (by have := Nat.le_mul_of_pos_left j hm; omega) (by omega) hle
  exact ⟨p,j,by omega,hp,hodd,hw p hp hodd hord,hord,hs⟩

end Erdos11

#print axioms Erdos11.ordinary_blocks
#print axioms Erdos11.late_ordinary_block
#print axioms Erdos11.progression_ordinary
end

@[expose] public section
open Finset Filter
namespace Erdos11

private theorem mersenne_not_power {n p e : ℕ} (hn : 2 ≤ n) (hp : 1 < p) (ho : Odd p)
    (he : 1 < e) (ha : 2^n-1 = p^e) : False := by
  have hb : p^e+1 = 2^n := by have := Nat.two_pow_pos n; omega
  have hs : 1 ≡ p^2 [MOD 2*(p+1)] := by
    obtain ⟨u,hu⟩ := ho
    rw [Nat.modEq_iff_dvd' (one_le_pow₀ (by omega))]
    exact ⟨u,by rw [Nat.sub_eq_iff_eq_add (one_le_pow₀ (by omega)),hu]; ring⟩
  rcases Nat.even_or_odd e with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,← two_mul,pow_mul] at hb
    have hd : 4 ∣ 2*(p+1) := by
      obtain ⟨u,hu⟩ := ho
      exact ⟨u+1,by omega⟩
    have hr : 2 ≡ (p^2)^k+1 [MOD 4] := by
      simpa only [one_pow] using (((hs.of_dvd hd).pow k).add_right 1)
    rw [hb] at hr
    have hh : 4 ∣ 2^n := pow_dvd_pow 2 hn
    exact (by decide : ¬(4:ℕ) ∣ 2)
      (Nat.modEq_zero_iff_dvd.mp (hr.trans (Nat.modEq_zero_iff_dvd.mpr hh)))
  have lt : p+1 < 2^n := by
    rw [← hb]
    have := Nat.pow_lt_pow_right hp he
    rw [pow_one] at this
    omega
  rw [hk,pow_succ,pow_mul] at hb
  have hr : p+1 ≡ (p^2)^k*p+1 [MOD 2*(p+1)] := by
    simpa only [one_pow,one_mul] using (((hs.pow k).mul_right p).add_right 1)
  rw [hb] at hr
  have hd : p+1 ∣ 2^n := Nat.modEq_zero_iff_dvd.mp
    ((hr.symm.of_dvd (dvd_mul_left _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨w,hw,hwe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hlt : w < n := hw.lt_of_ne (fun eq => lt.ne (hwe.trans (congrArg _ eq)))
  have hdd : 2*(p+1) ∣ 2^n := by
    rw [hwe,mul_comm,← pow_succ]
    exact pow_dvd_pow 2 hlt
  have hf := Nat.modEq_zero_iff_dvd.mp (hr.trans (Nat.modEq_zero_iff_dvd.mpr hdd))
  exact (show p+1 < 2*(p+1) by omega).not_ge (Nat.le_of_dvd (by omega) hf)

def ordinaryAt (d : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ Odd p ∧ ¬Wieferich p ∧ orderOf (2 : ZMod p) = d

theorem prime_exponent_obstruction {q : ℕ} (hq : q.Prime) (h : ¬ordinaryAt q) :
    ∃ p r : ℕ, p ≠ r ∧ Wieferich p ∧ Wieferich r ∧ squareOrder p = q ∧ squareOrder r = q := by
  let m := (2:ℕ)^q-1
  have hl : 1 < m := by
    have h4 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hq.two_le
    dsimp only [m]
    omega
  have hn : m ≠ 0 := by omega
  have facts (p : ℕ) (ph : p ∈ m.primeFactors) :
      Wieferich p ∧ squareOrder p = q := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ph
    have ho : Odd p := by
      apply hp.odd_of_ne_two
      rintro rfl
      have := dvd_pow_self 2 hq.ne_zero
      have := Nat.two_pow_pos q
      dsimp only [m] at hd
      omega
    have ht := (order_dvd_mersenne p q).mpr hd
    have he := (Nat.dvd_prime hq).mp ht |>.resolve_left (fun he =>
      hp.not_dvd_one ((order_dvd_mersenne p 1).mp (dvd_of_eq he)))
    have hw : Wieferich p := by
      by_contra hw
      exact h ⟨p,hp,ho,hw,he⟩
    exact ⟨hw,(wieferich_prime_order_eq hw).symm.trans he⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hl.ne'
  have ph := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  obtain ⟨hw,he⟩ := facts p ph
  by_cases hr : ∃ r ∈ m.primeFactors, p ≠ r
  · obtain ⟨r,rh,hne⟩ := hr
    exact ⟨p,r,hne,hw,(facts r rh).1,he,(facts r rh).2⟩
  have hm : m.primeFactors = {p} := by
    ext r
    simp only [mem_singleton]
    exact ⟨fun rh => by_contra fun h => hr ⟨r,rh,Ne.symm h⟩,fun e => e.symm ▸ ph⟩
  have hs : p^2 ∣ m := (order_dvd_mersenne (p^2) q).mp (dvd_of_eq he)
  have ht := (hp.pow_dvd_iff_le_factorization hn).mp hs
  have hu := Nat.prod_primeFactors_pow_factorization hn
  rw [hm,prod_singleton] at hu
  exact (mersenne_not_power hq.two_le hp.one_lt hw.2.1 ht hu).elim

end Erdos11

#print axioms Erdos11.prime_exponent_obstruction
end

@[expose] public section
open Finset
namespace Erdos11

private theorem log_le_harmonic (N : ℕ) :
    Real.log (N+1 : ℝ) ≤ ∑ i ∈ Icc 1 N, (1:ℝ)/i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n)]
    have h := Real.log_le_sub_one_of_pos
      (show 0 < ((n:ℝ)+1+1)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have he : ((n:ℝ)+1+1)/(n+1)-1 = 1/(n+1) := by field_simp; ring
    rw [he] at h
    push_cast
    linarith

private theorem product_harmonic_aux (N : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, 1 < p) :
    (∏ p ∈ P, (1-(1:ℝ)/p)) * (∑ i ∈ Icc 1 N, (1:ℝ)/i) ≤
      ∑ i ∈ (Icc 1 N).filter (fun i => ∀ p ∈ P, ¬p ∣ i), (1:ℝ)/i := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hne ih =>
    specialize ih (fun q hq => hp q (mem_insert_of_mem hq))
    let A := (Icc 1 N).filter (fun i => ∀ q ∈ P, ¬q ∣ i)
    let B := A.filter (fun i => p ∣ i)
    have hp1 := hp p (mem_insert_self ..)
    have hp0 : 0 < p := by omega
    have hpreal : (1:ℝ) < p := by exact_mod_cast hp1
    have hb : ∑ i ∈ B, (1:ℝ)/i ≤ (1:ℝ)/p * ∑ i ∈ A, (1:ℝ)/i := by
      rw [mul_sum]
      refine sum_le_sum_of_injOn (fun i => i/p) ?_ ?_ ?_ (by intros; positivity)
      · intro i hi j hj he
        have hi' := Nat.div_mul_cancel (mem_filter.mp hi).2
        have hj' := Nat.div_mul_cancel (mem_filter.mp hj).2
        exact hi'.symm.trans ((congrArg (· * p) he).trans hj')
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        obtain ⟨ha,hdiv⟩ := mem_filter.mp hi
        obtain ⟨hi',hn⟩ := mem_filter.mp ha
        have hpos := (mem_Icc.mp hi').1
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.div_le_self ..).trans
          (mem_Icc.mp hi').2⟩,?_⟩
        · exact Nat.div_pos (Nat.le_of_dvd hpos hdiv) hp0
        · intro q hq hd
          exact hn q hq (hd.trans (Nat.div_dvd_of_dvd hdiv))
      · intro i hi
        have he : (p:ℝ) * (↑(i/p:ℕ):ℝ) = i := by
          exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hi).2
        rw [div_mul_div_comm, one_mul, he]
    have hco : (Icc 1 N).filter (fun i => ∀ q ∈ insert p P, ¬q ∣ i) =
        A.filter (fun i => ¬ p ∣ i) := by
      ext i
      simp [A, and_assoc,and_left_comm,and_comm]
    have hsum : (∑ i ∈ B, (1:ℝ)/i) + ∑ i ∈ A.filter (fun i => ¬p ∣ i), (1:ℝ)/i =
        ∑ i ∈ A, (1:ℝ)/i := sum_filter_add_sum_filter_not A (fun i => p ∣ i) _
    rw [prod_insert hne, mul_assoc, hco]
    refine (mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
        (by simpa using hpreal.le)))).trans ?_
    change (1-(1:ℝ)/p) * (∑ i ∈ A, (1:ℝ)/i) ≤ _
    linarith

private theorem product_harmonic (N : ℕ) (hn : 1 ≤ N) :
    (∏ p ∈ (Icc 2 N).filter Nat.Prime, (1-(1:ℝ)/p)) * Real.log (N+1:ℝ) ≤ 1 := by
  let P := (Icc 2 N).filter Nat.Prime
  have hp (p : ℕ) (h : p ∈ P) : 1 < p := (mem_filter.mp h).2.one_lt
  have hu : (Icc 1 N).filter (fun i => ∀ p ∈ P, ¬p ∣ i) = {1} := by
    ext i
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hi,h⟩
      by_contra he
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
      exact h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd
        (mem_Icc.mp hi).1 hd).trans (mem_Icc.mp hi).2⟩,hp⟩) hd
    · rintro rfl
      exact ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,fun p h => Nat.not_dvd_of_pos_of_lt
        (by decide) (hp p h)⟩
  have h := product_harmonic_aux N P hp
  rw [hu,sum_singleton,Nat.cast_one,div_one] at h
  refine (mul_le_mul_of_nonneg_left (log_le_harmonic N) ?_).trans h
  refine prod_nonneg fun p h => sub_nonneg.mpr ?_
  have h1 : (1:ℝ) < p := by exact_mod_cast hp p h
  exact (div_le_self (by norm_num) h1.le)

private theorem reciprocal_correction (N : ℕ) :
    (∑ i ∈ Icc 2 N, ((1:ℝ)/(i-1) - 1/i)) ≤ 1 := by
  cases N with
  | zero => simp
  | succ n =>
    suffices ∑ i ∈ Icc 2 (n+1), ((1:ℝ)/(i-1) - 1/i) = 1-1/(n+1:ℝ) by
      rw [this]
      exact sub_le_self _ (by positivity)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 2 ≤ n+1+1), ih]
      push_cast
      rw [add_sub_cancel_right]
      ring

private theorem log_prime_bound {p : ℕ} (hp : 1 < p) :
    -Real.log (1-(1:ℝ)/p) ≤ 1/(p-1:ℝ) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp
  have hr : 0 < (1-(1:ℝ)/p) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < (p:ℝ))).mpr (by simpa using h1))
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  refine h.trans_eq ?_
  have hpos : 0 < (p:ℝ)-1 := by linarith
  field_simp
  ring

theorem prime_reciprocal_lower {N : ℕ} (hn : 1 ≤ N) :
    Real.log (Real.log (N+1:ℝ)) - 1 ≤ ∑ p ∈ (Icc 2 N).filter Nat.Prime, (1:ℝ)/p := by
  let P := (Icc 2 N).filter Nat.Prime
  have hp (p : ℕ) (h : p ∈ P) : 1 < p := (mem_filter.mp h).2.one_lt
  have hprod (p : ℕ) (h : p ∈ P) : 0 < 1-(1:ℝ)/p := by
    have h1 : (1:ℝ) < p := by exact_mod_cast hp p h
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < (p:ℝ))).mpr (by simpa using h1))
  have hlog : 0 < Real.log (N+1:ℝ) := Real.log_pos (by
    have h : 0 < (N:ℝ) := by positivity
    linarith)
  have hpos := prod_pos hprod
  have h := Real.log_le_log (mul_pos hpos hlog) (product_harmonic N hn)
  rw [Real.log_mul hpos.ne' hlog.ne', Real.log_one, Real.log_prod
    (fun p h => (hprod p h).ne')] at h
  have hle : (∑ p ∈ P, -Real.log (1-(1:ℝ)/p)) ≤ ∑ p ∈ P, 1/(p-1:ℝ) :=
    sum_le_sum fun p hh => log_prime_bound (hp p hh)
  have hh : (∑ p ∈ P, ((1:ℝ)/(p-1) - 1/p)) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans
      (reciprocal_correction N)
    intro p hp _
    have he : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  rw [sum_sub_distrib] at hh
  rw [sum_neg_distrib] at hle
  change _ ≤ ∑ p ∈ P, (1:ℝ)/p
  linarith

end Erdos11

open Finset Filter
namespace Erdos11
def exponentPrimes (M k : ℕ) : Finset ℕ :=
  ((Icc 2 (2^k)).filter Nat.Prime).filter (fun p => M ≤ p)

private theorem exponent_mass (M k : ℕ) (hk : 1 ≤ k) :
    Real.log k - M - 2 ≤ ∑ p ∈ exponentPrimes M k, 1/(p:ℝ) := by
  let S := (Icc 2 (2^k)).filter Nat.Prime
  have h0 := prime_reciprocal_lower (N := 2^k) (Nat.two_pow_pos _)
  have hc : (∑ p ∈ S.filter (fun p => ¬M ≤ p), 1/(p:ℝ)) ≤ M := by
    have hs : S.filter (fun p => ¬M ≤ p) ⊆ range M := by
      intro p hp
      exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => ¬M ≤ p), (1:ℝ) := by
        apply sum_le_sum
        intro p hp
        have h1 : (1:ℝ) ≤ p := by
          exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt.le
        exact div_le_self (by norm_num) h1
      _ ≤ M := by simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  have ht := sum_filter_add_sum_filter_not S (fun p => M ≤ p) (fun p => 1/(p:ℝ))
  have hl : 1/2 ≤ Real.log 2 := by
    have hx := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at hx
    linarith
  have hu := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  have hh : (k:ℝ)/2 ≤ Real.log ((↑((2:ℕ)^k):ℝ)+1) := by
    push_cast
    calc
      _ ≤ (k:ℝ) * Real.log 2 := by
        linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (k:ℝ) by positivity)]
      _ = Real.log ((2:ℝ)^k) := (Real.log_pow _ _).symm
      _ ≤ _ := Real.log_le_log (by positivity) (by linarith)
  have hk0 : 0 < k := hk
  have hx := Real.log_le_log (by positivity) hh
  rw [Real.log_div (by positivity) (by norm_num)] at hx
  unfold exponentPrimes
  dsimp only [S] at hc ht
  linarith

theorem missed_prime_weight (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ q ≤ 2^k ∧ ¬ordinaryAt q) →
      2 * (∑ q ∈ Q, 1/(q:ℝ)) < Real.log (32*k) := by
  classical
  refine (order_mass_of_erdos_11 h).mono ?_
  intro k hk Q hQ
  have data (q : ℕ) (hq : q ∈ Q) := prime_exponent_obstruction (hQ q hq).1 (hQ q hq).2.2
  choose! f g hne hf hg he hi using data
  have hdis : Disjoint (Q.image f) (Q.image g) := by
    apply disjoint_left.mpr
    intro p ph pg
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ph
    obtain ⟨r,hr,hrq⟩ := mem_image.mp pg
    have : r = q := by rw [← hi _ hr,hrq,he _ hq]
    subst r
    exact hne q hq hrq.symm
  let P := Q.image f ∪ Q.image g
  have ho (p : ℕ) (ph : p ∈ P) : Wieferich p ∧ squareOrder p ≤ 2^k := by
    rcases mem_union.mp ph with h1|h2
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h1
      exact ⟨hf _ hq,(he _ hq).trans_le (hQ _ hq).2.1⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h2
    exact ⟨hg _ hq,(hi _ hq).trans_le (hQ _ hq).2.1⟩
  have hs (u : ℕ → ℕ) (hu : ∀ q ∈ Q, squareOrder (u q) = q) :
      (∑ p ∈ Q.image u, 1/(squareOrder p:ℝ)) = ∑ q ∈ Q, 1/(q:ℝ) := by
    have hinj : Set.InjOn u Q := by
      intro a ha b hb e
      rw [← hu a ha,e,hu b hb]
    rw [sum_image hinj]
    exact sum_congr rfl fun q hq => by rw [hu q hq]
  have ht := hk P (fun _ ph => ⟨(ho _ ph).1.1,(ho _ ph).1.2.1⟩) (fun _ ph => (ho _ ph).2)
  unfold P at ht
  rwa [sum_union hdis,hs f he,hs g hi,← two_mul] at ht

open scoped Classical in
theorem ordinary_prime_weight (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ M : ℕ, Real.log k - 2*M - 4 - Real.log 32 <
      2 * ∑ q ∈ (exponentPrimes M k).filter ordinaryAt, 1/(q:ℝ) := by
  classical
  refine ((missed_prime_weight h).and (eventually_ge_atTop 1)).mono ?_
  rintro k ⟨hk,hk1⟩ M
  have hb := hk ((exponentPrimes M k).filter (fun q => ¬ordinaryAt q)) (by
    intro q hq
    obtain ⟨hq,hno⟩ := mem_filter.mp hq
    obtain ⟨hi,hp⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact ⟨hp,(mem_Icc.mp hi).2,hno⟩)
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show k ≠ 0 by omega))] at hb
  have hu := sum_filter_add_sum_filter_not (exponentPrimes M k) ordinaryAt (fun q => (1:ℝ)/q)
  linarith [exponent_mass M k hk1]

theorem unbounded_ordinary_prime_order (h : erdos_11) (N : ℕ) :
    ∃ p q : ℕ, N < q ∧ q < p ∧ q.Prime ∧ p.Prime ∧ Odd p ∧ ¬Wieferich p ∧
      orderOf (2 : ZMod p) = q ∧ p ∣ 2^q-1 ∧ ¬p^2 ∣ 2^q-1 := by
  classical
  let M := N+1
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp (2*M + 4 + Real.log 32))
  obtain ⟨k,hk,hu⟩ := ((ordinary_prime_weight h).and (eventually_ge_atTop K)).exists
  have he := hK.trans_le (Nat.cast_le (α := ℝ) |>.mpr hu)
  have hl := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans he)).mpr he
  have hs := hk M
  have hs' : 0 < ∑ q ∈ (exponentPrimes M k).filter ordinaryAt, 1/(q:ℝ) := by linarith
  obtain ⟨q,hq⟩ := nonempty_of_sum_ne_zero hs'.ne'
  obtain ⟨hq,p,hp,ho,hw,hord⟩ := mem_filter.mp hq
  obtain ⟨hq,hq1⟩ := mem_filter.mp hq
  have hqp := prime_order_dvd hp ho
  rw [hord] at hqp
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqp
  refine ⟨p,q,hq1,by omega,(mem_filter.mp hq).2,hp,ho,hw,hord,
    (order_dvd_mersenne p q).mp (dvd_of_eq hord),?_⟩
  intro hd
  have ht := ((order_dvd_mersenne (p^2) q).mpr hd).trans hqp
  exact hw ⟨hp,ho,((Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr
    ((order_dvd_mersenne (p^2) _).mp ht)).symm⟩

end Erdos11

#print axioms Erdos11.prime_reciprocal_lower
#print axioms Erdos11.missed_prime_weight
#print axioms Erdos11.ordinary_prime_weight
#print axioms Erdos11.unbounded_ordinary_prime_order
end

@[expose] public section
open Finset Filter
namespace Erdos11

def primePairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun z => z.1 < z.2)

noncomputable def pairWeight (z : ℕ × ℕ) : ℝ := 1 / ((z.1:ℝ)*z.2)

private theorem exponent_facts {M k : ℕ} {z : ℕ × ℕ}
    (h : z ∈ primePairs (exponentPrimes M k)) :
    z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧ M ≤ z.1 ∧ z.2 ≤ 2^k := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_product.mp h1
  obtain ⟨a',ha⟩ := mem_filter.mp a
  obtain ⟨b',_⟩ := mem_filter.mp b
  exact ⟨(mem_filter.mp a').2,(mem_filter.mp b').2,h2,ha,
    (mem_Icc.mp (mem_filter.mp b').1).2⟩

private theorem prime_min {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime)
    (hd : d.Prime) (hlt : c < d) (he : a*b = c*d) : c ≤ a := by
  have h : a ∣ c*d := he ▸ dvd_mul_right _ _
  rcases ha.dvd_mul.mp h with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq ha hc).mp h).ge
  exact hlt.le.trans ((Nat.prime_dvd_prime_iff_eq ha hd).mp h).ge

private theorem paired_injective {M k : ℕ} {z w : ℕ × ℕ}
    (hz : z ∈ primePairs (exponentPrimes M k))
    (hw : w ∈ primePairs (exponentPrimes M k))
    (he : z.1*z.2 = w.1*w.2) : z = w := by
  obtain ⟨ha,hb,h1,_⟩ := exponent_facts hz
  obtain ⟨hc,hd,h2,_⟩ := exponent_facts hw
  have h : z.1 = w.1 := le_antisymm (prime_min hc ha hb h1 he.symm)
    (prime_min ha hc hd h2 he)
  rw [h] at he
  exact Prod.ext h (Nat.mul_left_cancel hc.pos he)

open scoped Classical in
theorem missed_paired_orders (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ M : ℕ, 2 ≤ M →
      (∑ z ∈ (primePairs (exponentPrimes M k)).filter
        (fun z => ¬ordinaryCyclo (z.1*z.2)), pairWeight z) < Real.log (64*k) := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.mp (missed_cyclo_weight h)
  refine (eventually_ge_atTop K).mono ?_
  intro k hk M _
  let B := (primePairs (exponentPrimes M k)).filter (fun z => ¬ordinaryCyclo (z.1*z.2))
  let f := fun z : ℕ × ℕ => z.1*z.2
  have hinj : Set.InjOn f B := fun _ hz _ hw he =>
    paired_injective (mem_filter.mp hz).1 (mem_filter.mp hw).1 he
  have hs : B.image f ⊆ Icc 2 (2^(k+k)) := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    obtain ⟨hq,hr,hlt,_,hb⟩ := exponent_facts (mem_filter.mp hz).1
    exact mem_Icc.mpr ⟨hq.two_le.trans (Nat.le_mul_of_pos_right _ hr.pos),
      by rw [pow_add];exact Nat.mul_le_mul (hlt.le.trans hb) hb⟩
  have hh := hK (k+k) (by omega) _ hs (by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hz).2)
  rw [sum_image hinj,Nat.cast_add, show (32:ℝ)*(k+k:ℝ) = 64*k by ring] at hh
  refine lt_of_eq_of_lt (sum_congr rfl ?_) hh
  intro z _
  simp only [pairWeight,f,Nat.cast_mul]

private theorem pair_square (S : Finset ℕ) :
    (∑ p ∈ S, (1:ℝ)/p)^2 =
      2*(∑ z ∈ primePairs S, pairWeight z) + ∑ p ∈ S, (1:ℝ)/((p:ℝ)*p) := by
  let A := S ×ˢ S
  let B := A.filter (fun z => ¬ z.1 < z.2)
  let C := B.filter (fun z => z.2 < z.1)
  let D := B.filter (fun z => ¬ z.2 < z.1)
  have hC : ∑ z ∈ C, pairWeight z = ∑ z ∈ primePairs S, pairWeight z := by
    refine sum_bij (fun z _ => (z.2,z.1)) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨h,hh⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hh⟩
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ hh
      simp only [Prod.mk.injEq] at hh
      exact Prod.ext hh.2 hh.1
    · rintro ⟨a,b⟩ h
      obtain ⟨h',hlt⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp h'
      refine ⟨(b,a),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hb,ha⟩,not_lt.mpr hlt.le⟩,hlt⟩,rfl⟩
    · intro z _
      simp [pairWeight,mul_comm]
  have hD : ∑ z ∈ D, pairWeight z = ∑ p ∈ S, (1:ℝ)/((p:ℝ)*p) := by
    symm
    refine sum_bij (fun p _ => (p,p)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hp⟩,lt_irrefl _⟩,lt_irrefl _⟩
    · intro p _ q _ he
      exact congrArg Prod.fst he
    · intro z h
      obtain ⟨hb,hb'⟩ := mem_filter.mp h
      obtain ⟨ha,ha'⟩ := mem_filter.mp hb
      refine ⟨z.1,(mem_product.mp ha).1,Prod.ext rfl ?_⟩
      exact le_antisymm (not_lt.mp hb') (not_lt.mp ha')
  have hA : (∑ z ∈ primePairs S, pairWeight z) + ∑ z ∈ B, pairWeight z =
      ∑ z ∈ A, pairWeight z := sum_filter_add_sum_filter_not A (fun z => z.1 < z.2) _
  have hB : (∑ z ∈ C, pairWeight z) + ∑ z ∈ D, pairWeight z =
      ∑ z ∈ B, pairWeight z := sum_filter_add_sum_filter_not B (fun z => z.2 < z.1) _
  have he : (∑ p ∈ S, (1:ℝ)/p)^2 = ∑ z ∈ A, pairWeight z := by
    unfold A
    rw [pow_two,sum_product, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    simp [pairWeight,mul_comm]
  rw [he, ← hA, ← hB, hC,hD]
  ring

open scoped Classical in
theorem ordinary_paired_orders (h : erdos_11) (M : ℕ) (hm : 2 ≤ M) :
    ∀ᶠ k : ℕ in atTop, (Real.log k)^2/4 <
      ∑ z ∈ (primePairs (exponentPrimes M k)).filter
        (fun z => ordinaryCyclo (z.1*z.2)), pairWeight z := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (16*((M:ℝ)+100)))
  refine ((missed_paired_orders h).and (eventually_ge_atTop (N+1))).mono ?_
  rintro k ⟨hmiss,hk⟩
  have hk1 : 1 ≤ k := by omega
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk1
  have hlarge : 16*((M:ℝ)+100) ≤ Real.log k :=
    (Real.le_log_iff_exp_le hk0).mpr (hN.le.trans (by exact_mod_cast (show N ≤ k by omega)))
  let S := exponentPrimes M k
  let H := ∑ p ∈ S, (1:ℝ)/p
  have hH : 7/8 * Real.log k ≤ H := by
    dsimp only [H,S]
    linarith [exponent_mass M k hk1]
  have hdiag : (∑ p ∈ S, (1:ℝ)/((p:ℝ)*p)) ≤ H := by
    apply sum_le_sum
    intro p hp
    have h1 : (1:ℝ) ≤ p := by
      exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt.le
    exact one_div_le_one_div_of_le (by linarith) (le_mul_of_one_le_right (by positivity) h1)
  have hM := hmiss M hm
  rw [Real.log_mul (by norm_num) hk0.ne'] at hM
  have h64 := Real.log_le_sub_one_of_pos (show 0 < (64:ℝ) by norm_num)
  have hsum := sum_filter_add_sum_filter_not (primePairs S)
    (fun z => ordinaryCyclo (z.1*z.2)) pairWeight
  have he : H^2 = 2*(∑ z ∈ primePairs S, pairWeight z) +
      ∑ p ∈ S, (1:ℝ)/((p:ℝ)*p) := pair_square S
  have hlog : 1600 ≤ Real.log k := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hquad : (7/8 * Real.log k)^2 - 7/8*Real.log k ≤ H^2-H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hH)
      (show 0 ≤ H+7/8*Real.log k-1 by linarith)]
  have hbudget : (Real.log k)^2/2 + 2*(63 + Real.log k) <
      (7/8*Real.log k)^2 - 7/8*Real.log k := by
    nlinarith
  change (Real.log k)^2/4 < ∑ z ∈ (primePairs S).filter
    (fun z => ordinaryCyclo (z.1*z.2)), pairWeight z
  change (∑ z ∈ (primePairs S).filter (fun z => ¬ordinaryCyclo (z.1*z.2)), pairWeight z) <
    Real.log 64 + Real.log k at hM
  linarith

theorem unbounded_ordinary_semiprime (h : erdos_11) (N : ℕ) :
    ∃ p q r : ℕ, p.Prime ∧ Odd p ∧ ¬Wieferich p ∧ q.Prime ∧ r.Prime ∧
      N < q ∧ q < r ∧ r < p ∧ orderOf (2 : ZMod p) = q*r ∧ Squarefree (cycloTwo (q*r)) := by
  classical
  let M := N+5
  obtain ⟨k,hk⟩ := (ordinary_paired_orders h M (by dsimp [M]; omega)).exists
  have hpos := lt_of_le_of_lt (by positivity : 0 ≤ (Real.log k)^2/4) hk
  obtain ⟨z,hz⟩ := nonempty_of_sum_ne_zero hpos.ne'
  obtain ⟨hz',hs,⟨p,hp,ho,he⟩,hw⟩ := mem_filter.mp hz
  have hn := hw p hp ho he
  obtain ⟨hq,hr,hlt,hm,_⟩ := exponent_facts hz'
  have hd := prime_order_dvd hp ho
  rw [he] at hd
  have hv := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  have hl := Nat.le_mul_of_pos_left z.2 hq.pos
  exact ⟨p,z.1,z.2,hp,ho,hn,hq,hr,by dsimp [M] at hm; omega,hlt,by omega,he,hs⟩

end Erdos11

#print axioms Erdos11.missed_paired_orders
#print axioms Erdos11.ordinary_paired_orders
#print axioms Erdos11.unbounded_ordinary_semiprime
end

@[expose] public section
open Filter Finset
namespace Erdos11

theorem ordinaryCyclo_iff_squarefree {d : ℕ} (hd : 2 ≤ d) (h6 : d ≠ 6) :
    ordinaryCyclo d ↔ Squarefree (cycloTwo d) := by
  refine ⟨fun h => h.1, fun hs => ⟨hs,primitive_two hd h6,?_⟩⟩
  intro p hp ho he hw
  have hd' : 0 < d := by omega
  have hall := (order_dvd_mersenne (p^2) d).mp
    (dvd_of_eq ((wieferich_prime_order_eq hw).symm.trans he))
  rw [← cycloTwo_prod hd', ← mul_prod_erase _ _
    (Nat.mem_divisors.mpr ⟨dvd_refl d,hd'.ne'⟩)] at hall
  have hcop : p.Coprime (∏ i ∈ d.divisors.erase d, cycloTwo i) := by
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hi' := Nat.pos_of_mem_divisors hi
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hh
    have H := dvd_prod_of_mem cycloTwo (Nat.mem_divisors.mpr ⟨dvd_refl i,hi'.ne'⟩)
    rw [cycloTwo_prod hi'] at H
    have ht := (order_dvd_mersenne p i).mpr (hh.trans H)
    rw [he] at ht
    exact hne ((Nat.divisor_le hi).antisymm (Nat.le_of_dvd hi' ht))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
    (by rw [← pow_two]; exact (hcop.pow_left 2).dvd_of_dvd_mul_right hall)

#print axioms Erdos11.ordinaryCyclo_iff_squarefree

theorem eventually_of_all_odd
    (H : ∀ n : ℕ, Odd n → 1 < n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l :=
  eventually_atTop.mpr ⟨2, fun n hn ho => H n ho hn⟩

theorem erdos_11.non_wieferich (h : erdos_11) :
    {p : ℕ | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,q,hq,hp,_,hp',ho,hw,_⟩ := unbounded_ordinary_prime_order h N
  refine ⟨p,⟨hp',?_⟩,hq.trans hp⟩
  intro he
  apply hw
  refine ⟨hp',ho,Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_right.mpr ho).pow_left 2) ?_⟩
  rwa [← pow_succ, Nat.sub_add_cancel hp'.pos, one_mul]

theorem erdos_11.variants.granville_soundararajan
    (H : ∀ n : ℕ, Odd n → 1 < n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l) :
    {p : ℕ | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite :=
  erdos_11.non_wieferich (eventually_of_all_odd H)

#print axioms Erdos11.eventually_of_all_odd
#print axioms Erdos11.erdos_11.non_wieferich
#print axioms Erdos11.erdos_11.variants.granville_soundararajan
end Erdos11
end
