module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Choose
public import GrowingCaps

@[expose] public section

open Filter Finset
namespace Erdos11

private theorem difference_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p^2 ∣ 1 + 2^q) : q ∣ squareOrder p ∧ squareOrder p ∣ 2*q := by
  have he : (2 : ZMod (p^2))^q = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      add_comm, add_eq_zero_iff_eq_neg] at hd
    exact hd
  have ht : squareOrder p ∣ 2*q := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul', he, neg_one_sq]
  refine ⟨?_,ht⟩
  by_contra h
  have ht2 := (hq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right ht
  have h2 : (2 : ZMod (p^2))^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp ht2
  have h3 : p^2 ∣ 3 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat]
    linear_combination h2
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
    ((by decide : 3 < 2^2).trans_le (Nat.pow_le_pow_left hp.two_le 2)) h3

theorem prime_difference_obstruction_cost {B : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hb : ∀ q ∈ B, q.Prime ∧ 2 < q)
    (hbad : ∀ q ∈ B, ∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n ∧ p^2 ∣ 1 + 2^q) :
    (∏ q ∈ B, q)^2 ≤ n := by
  choose! f hp ho hd he using hbad
  have ht (q : ℕ) (h : q ∈ B) := difference_order (hp q h) (hb q h).1 (he q h)
  have hle (q : ℕ) (h : q ∈ B) : q ≤ f q := by
    have hv := (ht q h).1.trans (squareOrder_dvd (hp q h) (ho q h))
    rcases (hb q h).1.dvd_mul.mp hv with hv | hv
    · exact Nat.le_of_dvd (hp q h).pos hv
    · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (hp q h).one_lt) hv).trans (Nat.sub_le _ _)
  have hi : Set.InjOn f B := by
    intro q hq r hr eq
    have hv : q ∣ 2*r := (ht q hq).1.trans (by rw [eq]; exact (ht r hr).2)
    exact (Nat.prime_dvd_prime_iff_eq (hb q hq).1 (hb r hr).1).mp
      (((hb q hq).1.dvd_mul.mp hv).resolve_left
        (Nat.not_dvd_of_pos_of_lt (by decide) (hb q hq).2))
  refine (Nat.pow_le_pow_left (prod_le_prod hle) 2).trans (Nat.le_of_dvd hn ?_)
  rw [← prod_pow]
  apply prod_dvd_of_isRelPrime _ hd
  intro q hq r hr hqr
  exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes 2 2 (hp q hq) (hp r hr)
    (fun e => hqr (hi hq hr e)))

private theorem difference_scale_aux {j : ℕ} (hj : 32 ≤ j) : 4096 * (j+1) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

private theorem difference_scale {L : ℕ} (hL : 2^64 ≤ L) :
    let K := L.log2
    let T := 2^(K/2+1)
    L < T^2 ∧ 512*((K+1)*(T+1)) ≤ L := by
  let K := L.log2
  have hk : 64 ≤ K := (Nat.le_log2 (by omega : L ≠ 0)).mpr hL
  constructor
  · rw [← pow_mul]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · have hj := difference_scale_aux (j:=K/2) (by omega)
    have hu : 2048*(K+1) ≤ 2^(K/2) := by omega
    have hv : 2^(K/2+1)+1 ≤ 4*2^(K/2) := by rw [pow_succ]; omega
    calc
      _ ≤ 512*((K+1)*(4*2^(K/2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
      _ = 2048*(K+1)*2^(K/2) := by ring
      _ ≤ 2^(K/2)*2^(K/2) := Nat.mul_le_mul_right _ hu
      _ ≤ 2^K := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ L := Nat.log2_self_le (by omega)

private theorem difference_small_product {L : ℕ} (hL : 64 ≤ L)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 64*p ≤ L) :
    (∏ p ∈ P, p) ≤ 2^(L/16) := by
  have h := dyadic_product ((L/64).log2+1) P (fun p ph =>
    ⟨(hp p ph).1, (show p ≤ L/64 by have := (hp p ph).2; omega).trans Nat.lt_log2_self.le⟩)
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul] at h
  apply h.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [pow_succ]
  have := Nat.log2_self_le (by omega : L/64 ≠ 0)
  omega

private theorem difference_binomial_bound {m L T : ℕ} (hm : 4 ≤ m)
    (hl : 2*m ≤ L) (ht : L < T^2) :
    2^(2*m) ≤ 2^((L.log2+1)*(T+1)) * ∏ q ∈ m.centralBinom.primeFactors, q := by
  let P := m.centralBinom.primeFactors
  let f := fun q => q ^ m.centralBinom.factorization q
  let K := L.log2+1
  have hmax : L ≤ 2^K := Nat.lt_log2_self.le
  have hcard : (P.filter (· < T)).card ≤ T := by
    apply le_trans _ (card_range T).le
    exact card_le_card (fun q hq => mem_range.mpr (mem_filter.mp hq).2)
  have hh : m.centralBinom ≤ 2^(K*T) * ∏ q ∈ P, q := by
    calc
      m.centralBinom = ∏ q ∈ P, f q :=
        Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero m)
      _ ≤ ∏ q ∈ P, (if q < T then 2^K else 1) * q := by
        apply Finset.prod_le_prod
        intro q hq
        have hpos := (Nat.prime_of_mem_primeFactors hq).pos
        unfold f
        rw [Nat.centralBinom_eq_two_mul_choose]
        split
        · exact (Nat.pow_factorization_choose_le (by omega : 0 < 2*m)).trans
            (hl.trans (hmax.trans (Nat.le_mul_of_pos_right _ hpos)))
        · rename_i hq'
          have htq : 2*m < q^2 := (hl.trans_lt ht).trans_le
            (Nat.pow_le_pow_left (le_of_not_gt hq') 2)
          rw [one_mul]
          exact (Nat.pow_le_pow_right hpos (Nat.factorization_choose_le_one htq)).trans_eq
            (pow_one q)
      _ ≤ 2^(K*T) * ∏ q ∈ P, q := by
        rw [prod_mul_distrib, ← prod_filter, prod_const, ← pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hcard))
  calc
    2^(2*m) = 4^m := by rw [pow_mul]; rfl
    _ ≤ m*m.centralBinom := (Nat.four_pow_lt_mul_centralBinom m hm).le
    _ ≤ 2^K * (2^(K*T) * ∏ q ∈ P, q) := Nat.mul_le_mul ((show m ≤ L by omega).trans hmax) hh
    _ = _ := by
      rw [← mul_assoc, ← pow_add, mul_add, mul_one, add_comm (K*T)]

private theorem difference_prime_supply {L : ℕ} (hL : 2^64 ≤ L) :
    ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ L < 64*q ∧ 8*q ≤ 7*L) ∧
      2^(2*(7*L/16)) ≤ 2^(L/512 + L/16) * ∏ q ∈ P, q := by
  let m := 7*L/16
  let P := m.centralBinom.primeFactors
  obtain ⟨ht,hu⟩ := difference_scale hL
  have hb := difference_binomial_bound (m:=m) (by dsimp [m]; omega) (by dsimp [m]; omega) ht
  have hs : (∏ q ∈ P with ¬L < 64*q, q) ≤ 2^(L/16) := by
    apply difference_small_product (by omega)
    intro q hq
    obtain ⟨hp,hle⟩ := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hp,le_of_not_gt hle⟩
  refine ⟨P.filter (fun q => L < 64*q),?_,hb.trans ?_⟩
  · intro q hq
    obtain ⟨hq,hl⟩ := mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hq' := Nat.le_two_mul_of_factorization_centralBinom_pos
      (hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero m) (Nat.mem_primeFactors.mp hq).2.1)
    refine ⟨hp,hl,?_⟩
    dsimp [m] at hq'
    omega
  · rw [← prod_filter_mul_prod_filter_not P (fun q => L < 64*q), pow_add (2:ℕ) (L/512),
      mul_assoc, mul_comm (2^(L/16))]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.mul_le_mul_left _ hs)

theorem prime_differences {L n : ℕ} (hL : 2^64 ≤ L) (hn : 0 < n) (hu : n ≤ 2^(10*L/9)) :
    ∃ Q : Finset ℕ, L ≤ 4*L.log2*Q.card ∧ ∀ q ∈ Q,
      q.Prime ∧ L < 64*q ∧ 8*q ≤ 7*L ∧
      ∀ p : ℕ, p.Prime → Odd p → p^2 ∣ n → ¬p^2 ∣ 1 + 2^q := by
  classical
  obtain ⟨P,hp,hprod⟩ := difference_prime_supply hL
  let S := fun q : ℕ => ∀ p : ℕ, p.Prime → Odd p → p^2 ∣ n → ¬p^2 ∣ 1 + 2^q
  let Q := P.filter S
  let B := P.filter fun q => ¬S q
  refine ⟨Q,?_,?_⟩
  · have hb : (∏ q ∈ B, q)^2 ≤ 2^(10*L/9) := by
      refine (prime_difference_obstruction_cost hn ?_ ?_).trans hu
      · intro q hq
        obtain ⟨hq,hl,-⟩ := hp q (mem_filter.mp hq).1
        exact ⟨hq,by omega⟩
      · intro q hq
        have h := (mem_filter.mp hq).2
        unfold S at h
        push Not at h
        exact h
    have hq : (∏ q ∈ Q, q) ≤ 2^((L.log2+1)*Q.card) := by
      rw [pow_mul, ← prod_const]
      apply Finset.prod_le_prod
      intro q hq
      have hl := (hp q (mem_filter.mp hq).1).2.2
      exact (show q ≤ L by omega).trans Nat.lt_log2_self.le
    have h : 2^(2*(7*L/16)) ≤ 2^(L/512 + L/16 + (L.log2+1)*Q.card) * ∏ q ∈ B, q := by
      rw [← prod_filter_mul_prod_filter_not P S] at hprod
      apply hprod.trans
      rw [pow_add (2:ℕ) (L/512 + L/16), mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
    have h2 := Nat.pow_le_pow_left h 2
    rw [mul_pow, ← pow_mul, ← pow_mul] at h2
    replace h2 := h2.trans (Nat.mul_le_mul_left _ hb)
    rw [← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2), add_mul L.log2 1, one_mul] at h2
    have hk := Nat.mul_le_mul_right Q.card ((Nat.le_log2 (by omega : L ≠ 0)).mpr hL)
    rw [mul_assoc]
    omega
  · intro q hq
    obtain ⟨hq,hs⟩ := mem_filter.mp hq
    obtain ⟨ha,hb,hc⟩ := hp q hq
    exact ⟨ha,hb,hc,hs⟩

#print axioms Erdos11.prime_difference_obstruction_cost
#print axioms Erdos11.prime_differences

open scoped Classical
namespace PrimeRows

variable {p H q n L i j : ℕ} {P : Finset ℕ}

def Good (n q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p^2 ∣ n → ¬p^2 ∣ 1+2^q

def row (H p n q : ℕ) : Finset ℕ :=
  (range H).filter fun i => (1+2^q)*2^(i+1) ≡ n [MOD p^2]

theorem row_shift (q i : ℕ) : (1+2^q)*2^(i+1) = pairShift (i,i+q) := by
  rw [pairShift,add_mul,one_mul,← pow_add,add_comm q,add_right_comm]

#print axioms Erdos11.PrimeRows.row_shift

private theorem row_mod (hi : i ∈ row H p n q) :
    (1+2^q)*2^(i+1) ≡ n [MOD p^2] := (mem_filter.mp hi).2

private theorem row_div (hp : p.Prime) (ho : Odd p) (hi : i ∈ row H p n q) :
    p ∣ 1+2^q ↔ p ∣ n := by
  have h := (row_mod hi).dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))
  rw [← h,hp.dvd_mul]
  exact (or_iff_left (fun h => hp.coprime_iff_not_dvd.mp ho.coprime_two_right (hp.dvd_of_dvd_pow h))).symm

private theorem row_unit (hp : p.Prime) (ho : Odd p) (hn : ¬p ∣ n) :
    ∃ c : ℕ, row H p n q ⊆ hitClass H p c := by
  by_cases h : (row H p n q).Nonempty
  · obtain ⟨c,hc⟩ := h
    refine ⟨c,fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,?_⟩⟩
    have hv : ¬ p ∣ 1+2^q := fun hv => hn ((row_div hp ho ha).mp hv)
    have he := Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hv).pow_left 2)
      ((row_mod ha).trans (row_mod hc).symm)
    exact Nat.ModEq.add_right_cancel' 1 ((pow_two_modEq_iff hp ho _ _).mp he)
  exact ⟨0,fun _ ih => (h ⟨_,ih⟩).elim⟩

private theorem row_nonunit (hp : p.Prime) (ho : Odd p) (hn : p ∣ n) (hg : Good n q)
    (hi : i ∈ row H p n q) (hj : j ∈ row H p n q) :
    i ≡ j [MOD orderOf (2 : ZMod p)] := by
  have hv := (row_div hp ho hi).mpr hn
  have hh : ¬ p^2 ∣ 1+2^q := by
    intro hh
    exact hg p hp ho (((row_mod hi).dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_left hh _)) hh
  have h := (row_mod hi).trans (row_mod hj).symm
  obtain ⟨k,hk⟩ := hv
  have cop : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hh (by rw [hk,sq]; exact Nat.mul_dvd_mul_left p hd)
  rw [hk,mul_assoc,mul_assoc,sq] at h
  have he := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.mul_left_cancel' hp.ne_zero h)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at he
  let : NeZero p := ⟨hp.ne_zero⟩
  have hu := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
  rw [Nat.cast_ofNat] at hu
  exact Nat.ModEq.add_right_cancel' 1 (hu.isOfFinOrder.pow_eq_pow_iff_modEq.mp he)

theorem large_factor (hp : p.Prime) (ho : Odd p) (hq : q.Prime) (hne : p ≠ 3)
    (hf : p ∣ 1+2^q) : q ≤ orderOf (2 : ZMod p) ∧ q < p := by
  let d := orderOf (2 : ZMod p)
  have hd : d ∣ p-1 := prime_order_dvd hp ho
  have hpos := Nat.sub_pos_of_lt hp.one_lt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  have hdp : d ≤ p-1 := Nat.le_of_dvd hpos hd
  have hu : d ∣ 2*q := by
    have he : (1:ZMod p) + 2^q = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (1+2^q) p).mpr hf
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [mul_comm,pow_mul,eq_neg_of_add_eq_zero_right he]
    ring
  have hdq : q ∣ d := by
    by_contra hv
    have h2 : d ∣ 2 := (hq.coprime_iff_not_dvd.mpr hv).symm.dvd_of_dvd_mul_right hu
    have h3 : p ∣ 3 := (order_dvd_mersenne p 2).mp h2
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3)
  have h := Nat.le_of_dvd hd0 hdq
  exact ⟨h,by omega⟩

#print axioms Erdos11.PrimeRows.large_factor

private theorem three_row (hn : 3 ∣ n) (hg : Good n q) :
    2*(row H 3 n q).card ≤ H+1 := by
  have hd : orderOf (2:ZMod 3) = 2 := by
    exact orderOf_eq_prime (by decide : (2:ZMod 3)^2 = 1) (by decide : (2:ZMod 3) ≠ 1)
  have h : (row H 3 n q).card ≤ (range ((H+1)/2)).card := by
    refine card_le_card_of_injOn (fun i => i/2) ?_ ?_
    · intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      apply mem_range.mpr
      change i/2 < (H+1)/2
      omega
    intro i hi j hj he
    have hm := row_nonunit (by decide) (by decide) hn hg hi hj
    rw [hd] at hm
    change i%2 = j%2 at hm
    change i/2 = j/2 at he
    omega
  rw [card_range] at h
  omega

private theorem nonunit_union (hp : OddPrimes P) (hd : ∀ p ∈ P, p ∣ n)
    (hH : 2^4096 ≤ H) (hq : q.Prime) (h1 : H ≤ q) (hg : Good n q)
    (hn : 0 < n) (hu : n ≤ 2^(130*H)) :
    1000*(P.biUnion fun p => row H p n q).card ≤ 532*H + 500 := by
  let U := P.filter fun p => p = 3
  let V := P.filter fun p => p ≠ 3 ∧ (row H p n q).Nonempty
  let A := U.biUnion fun p => row H p n q
  let B := V.biUnion fun p => row H p n q
  have ha : 2*A.card ≤ H+1 := by
    by_cases h : 3 ∈ P
    · have hs : A ⊆ row H 3 n q := by
        intro i ih
        obtain ⟨p,ph,hi⟩ := mem_biUnion.mp ih
        rwa [(mem_filter.mp ph).2] at hi
      exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (three_row (hd _ h) hg)
    have he : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i ih
      obtain ⟨p,ph,_⟩ := mem_biUnion.mp ih
      obtain ⟨ph,rfl⟩ := mem_filter.mp ph
      exact h ph
    simp [he]
  have hv (p) (ph : p ∈ V) : 2^4096 ≤ p ∧ (row H p n q).card ≤ 1 := by
    obtain ⟨ph,hne,⟨i,hi⟩⟩ := mem_filter.mp ph
    obtain ⟨hpr,hod⟩ := hp p ph
    obtain ⟨ha,hb⟩ := large_factor hpr hod hq hne ((row_div hpr hod hi).mpr (hd _ ph))
    refine ⟨hH.trans (h1.trans hb.le),card_le_one.mpr ?_⟩
    intro a ah b bh
    exact (row_nonunit hpr hod (hd p ph) hg ah bh).eq_of_lt_of_lt
      ((mem_range.mp (mem_filter.mp ah).1).trans_le (h1.trans ha))
      ((mem_range.mp (mem_filter.mp bh).1).trans_le (h1.trans ha))
  have hb : B.card ≤ V.card := by
    calc
      _ ≤ ∑ p ∈ V, (row H p n q).card := card_biUnion_le
      _ ≤ ∑ _p ∈ V, 1 := sum_le_sum fun p ph => (hv p ph).2
      _ = _ := by simp
  have hc : 4096*V.card ≤ 130*H := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ V, (2:ℕ)^4096 := by rw [pow_mul,prod_const]
      _ ≤ ∏ p ∈ V, p := prod_le_prod fun p ph => (hv p ph).1
      _ ≤ n := Nat.le_of_dvd hn (prod_primes_dvd _ (fun p ph => (hp p (mem_filter.mp ph).1).1.prime)
        (fun p ph => hd p (mem_filter.mp ph).1))
      _ ≤ _ := hu
  have hs : (P.biUnion fun p => row H p n q) ⊆ A ∪ B := by
    intro i ih
    obtain ⟨p,ph,h⟩ := mem_biUnion.mp ih
    by_cases he : p = 3
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ph,he⟩,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ph,he,i,h⟩,h⟩)
  have := (card_le_card hs).trans (card_union_le ..)
  omega

private theorem units_known (hp : OddPrimes P) (hn : ∀ p ∈ P, ¬p ∣ n)
    (hw : ∀ p ∈ P, Wieferich p ∧ p ≤ 100000) (hh : 1000 ≤ H) :
    100*(P.biUnion fun p => row H p n q).card ≤ H := by
  have hm (p) (ph : p ∈ P) : p = 1093 ∨ p = 3511 := by
    by_contra! h
    exact (hw p ph).2.not_gt (wieferich_gt (hw p ph).1 h.1 h.2)
  have hs : P ⊆ {1093,3511} := by
    intro p ph
    simpa only [mem_insert,mem_singleton] using hm p ph
  have hc : P.card ≤ 2 := (card_le_card hs).trans (by decide)
  have hb (p) (ph : p ∈ P) : 200*(row H p n q).card ≤ H := by
    obtain ⟨c,h⟩ := row_unit (H:=H) (q:=q) (hp p ph).1 (hp p ph).2 (hn p ph)
    have ht : 364 ≤ squareOrder p := by
      rcases hm p ph with rfl|rfl
      · exact known_square_orders.1.ge
      rw [known_square_orders.2]
      decide
    have h1 := hitClass_interval (squareOrder_pos (hp p ph).1 (hp p ph).2) H c
    have h2 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 364)
      (show (364:ℚ) ≤ squareOrder p by exact_mod_cast ht)) (Nat.cast_nonneg (α:=ℚ) H)
    have h3 : 200*((hitClass H p c).card:ℚ) ≤ H := by
      linarith only [h1,h2,show (1000:ℚ) ≤ H by exact_mod_cast hh]
    exact (Nat.mul_le_mul_left _ (card_le_card h)).trans (by exact_mod_cast h3)
  have h4 : 200*(P.biUnion fun p => row H p n q).card ≤ 2*H := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    exact (sum_le_sum hb).trans (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc)
  omega

private def OrdinaryBudget (H : ℕ) : Prop :=
  ∀ P : Finset ℕ, OddPrimes P → (∀ p ∈ P, ¬Wieferich p) →
    (∀ p ∈ P, squareOrder p ≤ 130*H) → ∀ c : ℕ → ℕ,
      1000*(∑ p ∈ P, (hitClass H p (c p)).card) ≤ 334*H

private theorem ordinary_budget : ∀ᶠ H : ℕ in atTop, OrdinaryBudget H := by
  filter_upwards [ordinary_prefix (by norm_num : (0:ℚ) < 1/1000) 130] with H h
  intro P hp hw ht c
  have : (1000:ℚ)*(↑(∑ p ∈ P, (hitClass H p (c p)).card):ℚ) ≤ 334*H := by
    linarith only [h P hp hw ht c]
  exact_mod_cast this

private theorem survivor_bound (hp : OddPrimes P) (hH : 2^4096 ≤ H)
    (hq : q.Prime) (h1 : H ≤ q) (hg : Good n q)
    (hn : 0 < n) (hu : n ≤ 2^(130*H)) (hb : OrdinaryBudget H)
    (hl : 2*L ≤ 130*H) (hm : 1000 ≤ H) :
    ∃ S ⊆ range H, H ≤ 10*S.card ∧ ∀ i ∈ S, ∀ p ∈ P, i ∈ row H p n q →
      ¬p ∣ n ∧ (2*L < squareOrder p ∨ Wieferich p ∧ 100000 < p) := by
  classical
  let A := P.filter fun p => p ∣ n
  let B := P.filter fun p => ¬p ∣ n ∧ ¬Wieferich p ∧ squareOrder p ≤ 2*L
  let C := P.filter fun p => ¬p ∣ n ∧ Wieferich p ∧ p ≤ 100000
  let U (R : Finset ℕ) := R.biUnion fun p => row H p n q
  have ha : 1000*(U A).card ≤ 532*H + 500 :=
    nonunit_union (fun p ph => hp p (mem_filter.mp ph).1)
      (fun _ h => (mem_filter.mp h).2) hH hq h1 hg hn hu
  have hc : 100*(U C).card ≤ H := units_known
    (fun p ph => hp p (mem_filter.mp ph).1) (fun _ h => (mem_filter.mp h).2.1)
    (fun _ h => (mem_filter.mp h).2.2) hm
  have hB : OddPrimes B := fun p ph => hp p (mem_filter.mp ph).1
  have hbu : 1000*(U B).card ≤ 334*H := by
    have ex (p) (ph : p ∈ B) := row_unit (H:=H) (q:=q) (hB p ph).1 (hB p ph).2
      (mem_filter.mp ph).2.1
    choose! c he using ex
    refine le_trans ?_ (hb B hB (fun _ h => (mem_filter.mp h).2.2.1)
      (fun _ h => (mem_filter.mp h).2.2.2.trans hl) c)
    exact Nat.mul_le_mul_left _ (card_biUnion_le.trans
      (sum_le_sum fun p ph => card_le_card (he p ph)))
  let D := U A ∪ U B ∪ U C
  have hd : D.card ≤ (U A).card + (U B).card + (U C).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  refine ⟨range H \ D,sdiff_subset,?_,?_⟩
  · have h := card_le_card_sdiff_add_card (s:=range H) (t:=D)
    rw [card_range] at h
    clear hH
    omega
  intro i ih p ph hi
  have hu := (mem_sdiff.mp ih).2
  have hh : ¬p ∣ n := fun h => hu (mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ph,h⟩,hi⟩)))
  refine ⟨hh,or_iff_not_imp_left.mpr ?_⟩
  intro ht
  have hw : Wieferich p := by
    by_contra hw
    exact hu (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨ph,hh,hw,le_of_not_gt ht⟩,hi⟩)))
  exact ⟨hw,lt_of_not_ge (fun he => hu (mem_union_right _
    (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ph,hh,hw,he⟩,hi⟩)))⟩

theorem prime_row_sieve :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, 2^(L+1) < n → n ≤ 2^(10*L/9) →
      ∃ Q : Finset ℕ, L ≤ 4*L.log2*Q.card ∧ ∀ q ∈ Q,
        q.Prime ∧ L < 64*q ∧ 8*q ≤ 7*L ∧
        ∃ S ⊆ range (L/64), L ≤ 650*S.card ∧ ∀ i ∈ S,
          pairShift (i,i+q) < n ∧ ∀ p : ℕ, p.Prime → p^2 ∣ n-pairShift (i,i+q) →
            Odd p → ¬p ∣ n ∧ (2*L < squareOrder p ∨ Wieferich p ∧ 100000 < p) := by
  classical
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ordinary_budget
  filter_upwards [eventually_ge_atTop (2^64 : ℕ),eventually_ge_atTop (J*64),
      eventually_ge_atTop ((2^4096)*64 : ℕ)] with L h64 hJ' hH n hn hu
  let H := L/64
  have hb : OrdinaryBudget H := hJ H ((Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr hJ')
  have hH' : 2^4096 ≤ H := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr hH
  have h0 : 0 < n := (Nat.two_pow_pos _).trans hn
  obtain ⟨Q,hQ,hq⟩ := prime_differences h64 h0 hu
  refine ⟨Q,hQ,fun q qh => ?_⟩
  obtain ⟨hp,h1,h2,hg⟩ := hq q qh
  clear hH
  have h65 : L ≤ 65*H := by
    unfold H
    omega
  let P := (range (n+1)).filter fun p => p.Prime ∧ Odd p
  have hP : OddPrimes P := fun _ ph => (mem_filter.mp ph).2
  have hh : n ≤ 2^(130*H) := hu.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨S,hS,hc,hs⟩ := survivor_bound (L:=L) hP hH' hp
    (by unfold H; omega) hg h0 hh hb (by omega) (by unfold H; omega)
  clear hH'
  refine ⟨hp,h1,h2,S,hS,by omega,fun i ih => ?_⟩
  have hi : i < L/64 := mem_range.mp (hS ih)
  have hl : pairShift (i,i+q) < n := by
    have h3 : (2:ℕ)^(i+1) ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : (2:ℕ)^(i+q+1) ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hn
    change 2^(i+1) + 2^(i+q+1) < n
    omega
  refine ⟨hl,fun p hpr hd ho => ?_⟩
  have hp' : p ≤ n :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd).trans (Nat.sub_le ..))
  refine hs _ ih p (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,ho⟩)
    (mem_filter.mpr ⟨hS ih,?_⟩)
  rw [row_shift]
  exact (Nat.modEq_iff_dvd' hl.le).mpr hd

#print axioms Erdos11.PrimeRows.prime_row_sieve

private theorem high_or_low {S : Finset ℕ} (hL : 2^64 ≤ L)
    (hS : S ⊆ range (L/64)) (hc : L ≤ 650*S.card)
    (hs : ∀ i ∈ S, ∃ p, p.Prime ∧ Odd p ∧ ¬p ∣ n ∧ i ∈ row (L/64) p n q ∧
      (2*L < squareOrder p ∨ Wieferich p ∧ 100000 < p)) :
    ∃ P : Finset ℕ, OddPrimes P ∧ (∀ p ∈ P, ¬p ∣ n ∧ ∃ i ∈ S, i ∈ row (L/64) p n q) ∧
      ((35 ≤ P.card ∧ ∀ p ∈ P, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L) ∨
        (L ≤ 16384*P.card ∧ ∀ p ∈ P, 2*L < squareOrder p)) := by
  classical
  choose! f hp ho hn hi ht using hs
  let P := S.image f
  let U := P.filter fun p => squareOrder p ≤ 2*L
  let V := P.filter fun p => 2*L < squareOrder p
  have hh (p) (ph : p ∈ P) : (p.Prime ∧ Odd p) ∧
      (¬p ∣ n ∧ ∃ i ∈ S, i ∈ row (L/64) p n q) ∧
      (2*L < squareOrder p ∨ Wieferich p ∧ 100000 < p) := by
    obtain ⟨i,ih,rfl⟩ := mem_image.mp ph
    exact ⟨⟨hp i ih,ho i ih⟩,⟨hn i ih,i,ih,hi i ih⟩,ht i ih⟩
  have hU (p) (ph : p ∈ U) : Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L := by
    obtain ⟨ph,he⟩ := mem_filter.mp ph
    obtain ⟨hw,hl⟩ := (hh p ph).2.2.resolve_left he.not_gt
    exact ⟨hw,hl,he⟩
  by_cases hu : 35 ≤ U.card
  · exact ⟨U,fun _ ph => (hh _ (mem_filter.mp ph).1).1,fun _ ph =>
      (hh _ (mem_filter.mp ph).1).2.1,.inl ⟨hu,hU⟩⟩
  refine ⟨V,fun _ ph => (hh _ (mem_filter.mp ph).1).1,fun _ ph =>
    (hh _ (mem_filter.mp ph).1).2.1,.inr ⟨?_,fun _ ph => (mem_filter.mp ph).2⟩⟩
  let F (p) := row (L/64) p n q
  have hA : 364*(U.biUnion F).card ≤ 34*(L/64+364) := by
    have hl (p) (ph : p ∈ U) : 364*(F p).card ≤ L/64+364 := by
      obtain ⟨⟨hpr,hod⟩,⟨hn',_⟩,_⟩ := hh p (mem_filter.mp ph).1
      obtain ⟨c,hc'⟩ := row_unit (H:=L/64) (q:=q) hpr hod hn'
      have h := hitClass_interval (squareOrder_pos hpr hod) (L/64) c
      have h1 : (364:ℚ) ≤ squareOrder p := by exact_mod_cast wieferich_order_lower (hU p ph).1
      have h2 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h1)
        (Nat.cast_nonneg (α:=ℚ) (L/64))
      have h3 : ((F p).card:ℚ) ≤ (hitClass (L/64) p c).card := by exact_mod_cast card_le_card hc'
      have h4 : 364*((F p).card:ℚ) ≤ (↑(L/64:ℕ):ℚ)+364 := by linarith only [h,h2,h3]
      exact_mod_cast h4
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    exact (sum_le_sum hl).trans (by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega))
  let B := S \ U.biUnion F
  have hm : Set.MapsTo f B V := by
    intro i ih
    obtain ⟨ih,h⟩ := mem_sdiff.mp ih
    have ph : f i ∈ P := mem_image_of_mem f ih
    exact mem_filter.mpr ⟨ph,lt_of_not_ge (fun he => h (mem_biUnion.mpr
      ⟨f i,mem_filter.mpr ⟨ph,he⟩,hi i ih⟩))⟩
  have he : Set.InjOn f B := by
    intro i ih j jh h
    have h1 := (mem_filter.mp (hm ih)).2
    have h2 := (mem_sdiff.mp ih).1
    have h3 := (mem_sdiff.mp jh).1
    obtain ⟨c,hc⟩ := row_unit (H:=L/64) (q:=q) (hp i h2) (ho i h2) (hn i h2)
    have hj := hi j h3
    rw [← h] at hj
    have h4 : i ≡ j [MOD squareOrder (f i)] :=
      (mem_filter.mp (hc (hi i h2))).2.trans (mem_filter.mp (hc hj)).2.symm
    have h5 := mem_range.mp (hS h2)
    have h6 := mem_range.mp (hS h3)
    exact h4.eq_of_lt_of_lt (by omega) (by omega)
  have hv := card_le_card_of_injOn f hm he
  have hd : S.card ≤ B.card + (U.biUnion F).card := card_le_card_sdiff_add_card
  omega

theorem prime_gap_failure :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let L := n.log2-2
      ∃ Q : Finset ℕ, L ≤ 4*L.log2*Q.card ∧ ∀ q ∈ Q,
        q.Prime ∧ L < 64*q ∧ 8*q ≤ 7*L ∧
        ∃ P : Finset ℕ, OddPrimes P ∧ (∀ p ∈ P, ¬p ∣ n ∧ ∃ i < L/64,
          pairShift (i,i+q) < n ∧ p^2 ∣ n-pairShift (i,i+q)) ∧
          ((35 ≤ P.card ∧ ∀ p ∈ P, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L) ∨
          (L ≤ 16384*P.card ∧ ∀ p ∈ P, 2*L < squareOrder p)) := by
  classical
  obtain ⟨J,hJ⟩ := eventually_atTop.mp prime_row_sieve
  filter_upwards [eventually_ge_atTop (2^(J+2^64+2) : ℕ)] with n hn ho hf
  let L := n.log2-2
  have hn' : n ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hn).ne'
  have hlog := (Nat.le_log2 hn').mpr hn
  have h64 : 2^64 ≤ L := by unfold L; omega
  have ha : 2^(L+1) < n := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
    (show L+1 < n.log2 by unfold L; omega)).trans_le (Nat.log2_self_le hn')
  have hb : n ≤ 2^(10*L/9) := Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  obtain ⟨Q,hQ,hq⟩ := hJ L (by unfold L; omega) n ha hb
  refine ⟨Q,hQ,fun q qh => ?_⟩
  obtain ⟨hpr,h1,h2,S,hS,hc,hs⟩ := hq q qh
  have hh (i) (ih : i ∈ S) : ∃ p : ℕ, p.Prime ∧ Odd p ∧ ¬p ∣ n ∧ i ∈ row (L/64) p n q ∧
      (2*L < squareOrder p ∨ Wieferich p ∧ 100000 < p) := by
    obtain ⟨hl,h⟩ := hs i ih
    have he : ¬ Squarefree (n-pairShift (i,i+q)) := by
      intro he
      apply hf
      exact ⟨_,i+1,(i+q)+1,he,by rw [add_assoc]; exact (Nat.sub_add_cancel hl.le).symm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at he
    push Not at he
    obtain ⟨p,hp,hd⟩ := he
    have hd' : p^2 ∣ n-pairShift (i,i+q) := by simpa only [sq] using hd
    have hp' : Odd p := by
      apply hp.odd_of_ne_two
      rintro rfl
      have hv : 2 ∣ pairShift (i,i+q) :=
        dvd_add (dvd_pow_self _ (Nat.succ_ne_zero _)) (dvd_pow_self _ (Nat.succ_ne_zero _))
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨hu,hv⟩ := h p hp hd' hp'
    refine ⟨p,hp,hp',hu,mem_filter.mpr ⟨hS ih,?_⟩,hv⟩
    rw [row_shift]
    exact (Nat.modEq_iff_dvd' hl.le).mpr hd'
  obtain ⟨P,hp,he,hv⟩ := high_or_low h64 hS hc hh
  refine ⟨hpr,h1,h2,P,hp,fun p ph => ?_,hv⟩
  obtain ⟨hu,i,ih,hr⟩ := he p ph
  have hl := (hs i ih).1
  have hm := row_mod hr
  rw [row_shift] at hm
  exact ⟨hu,i,mem_range.mp (hS ih),hl,(Nat.modEq_iff_dvd' hl.le).mp hm⟩

#print axioms Erdos11.PrimeRows.prime_gap_failure
end PrimeRows
end Erdos11
end
