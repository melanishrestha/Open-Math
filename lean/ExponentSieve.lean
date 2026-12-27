module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Log
public import SquareWindows

@[expose] public section
open Finset
namespace Erdos11

namespace ExpSieve

def survivors (L : ℕ) (P : Finset ℕ) (m c : ℕ → ℕ) : Finset ℕ :=
  (range L).filter fun t => ∀ i ∈ P, ¬ t ≡ c i [MOD m i]

private def active (P : Finset ℕ) (m c : ℕ → ℕ) (q r : ℕ) : Finset ℕ :=
  P.filter fun i => q ∣ m i → c i % q = r

private def shrink (m : ℕ → ℕ) (q i : ℕ) : ℕ := if q ∣ m i then m i / q else m i

def factor (U : Finset ℕ) : ℚ := ∏ i ∈ U, (1 - 1/(i:ℚ))

private def cost (U : Finset ℕ) (q : ℕ) : ℕ := if q ∈ U then q-1 else q

def Structured (U : Finset ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ p ∈ U, Nat.Prime p ∧ p ∣ m p ∧ m p ∣ p*(p-1)

private theorem shrink_dvd {L q i : ℕ} {m : ℕ → ℕ}
    (hq : q.Prime) (hd : q ∣ L) (hm : m i ∣ L) : shrink m q i ∣ L/q := by
  apply Nat.dvd_div_of_mul_dvd
  unfold shrink
  split
  · next h => rwa [Nat.mul_div_cancel' h]
  · next h => exact (hq.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd hd hm

private theorem preimage_residue {q r d c : ℕ} (hq : q.Prime) (hr : r < q)
    (hs : q ∣ d → c%q = r) : ∃ u, r + q*u ≡ c [MOD d] := by
  by_cases h : q ∣ d
  · refine ⟨c/q,?_⟩
    rw [← hs h, Nat.mod_add_div]
  obtain ⟨x,hx,he⟩ := Nat.chineseRemainder (hq.coprime_iff_not_dvd.mpr h) r c
  have heq : x%q = r := Eq.trans hx (Nat.mod_eq_of_lt hr)
  exact ⟨x/q,by rwa [← heq,Nat.mod_add_div]⟩

private theorem restrict_residue {q r i u : ℕ} {m c : ℕ → ℕ} (hq : q.Prime)
    (hu : r + q*u ≡ c i [MOD m i]) (t : ℕ) :
    t ≡ u [MOD shrink m q i] ↔ r + q*t ≡ c i [MOD m i] := by
  unfold shrink
  split
  · next h =>
    constructor
    · intro hh
      have hh' := hh.mul_left' q
      rw [Nat.mul_div_cancel' h] at hh'
      exact (hh'.add_left r).trans hu
    intro hh
    apply Nat.ModEq.mul_left_cancel' hq.ne_zero
    rw [Nat.mul_div_cancel' h]
    exact Nat.ModEq.add_left_cancel' r (hh.trans hu.symm)
  · next h =>
    exact ⟨fun hh => ((hh.mul_left q).add_left r).trans hu, fun hh =>
      Nat.ModEq.cancel_left_of_coprime (hq.coprime_iff_not_dvd.mpr h).symm
        (Nat.ModEq.add_left_cancel' r (hh.trans hu.symm))⟩

private theorem branch_witness {P : Finset ℕ} {m c : ℕ → ℕ} {q r a : ℕ}
    (hq : q.Prime) (hr : r < q) (ha : ∀ i ∈ P, ¬ a ≡ c i [MOD m i])
    (he : ∀ i ∈ P, q ∣ m i → r = a%q) :
    ∃ t : ℕ, ∀ i ∈ P, ¬ r + q*t ≡ c i [MOD m i] := by
  by_cases h : r = a%q
  · exact ⟨a/q,by rwa [h,Nat.mod_add_div]⟩
  have hc : q.Coprime (∏ i ∈ P, m i) :=
    Nat.coprime_prod_right_iff.mpr (fun i hi =>
      hq.coprime_iff_not_dvd.mpr (fun hd => h (he i hi hd)))
  obtain ⟨t,ht⟩ := preimage_residue (d:=∏ i ∈ P, m i) (c:=a) hq hr
    (fun hd => (hq.coprime_iff_not_dvd.mp hc hd).elim)
  exact ⟨t,fun i hi hh => ha i hi
    ((ht.symm.of_dvd (dvd_prod_of_mem m hi)).trans hh)⟩

private theorem branch {P : Finset ℕ} {m c : ℕ → ℕ} {L q r a : ℕ}
    (hq : q.Prime) (hr : r < q) (ha : ∀ i ∈ P, ¬ a ≡ c i [MOD m i])
    (he : ∀ i ∈ active P m c q r, q ∣ m i → r = a%q) :
    ∃ (b : ℕ → ℕ) (t : ℕ), (∀ i ∈ active P m c q r, ¬ t ≡ b i [MOD shrink m q i]) ∧
      (survivors (L/q) (active P m c q r) (shrink m q) b).card ≤
        ((survivors L P m c).filter fun x => x%q = r).card := by
  let V := active P m c q r
  choose! b hb using (fun i (hi : i ∈ V) =>
    preimage_residue hq hr (mem_filter.mp hi).2)
  obtain ⟨t,ht⟩ := branch_witness (P:=V) (m:=m) (c:=c) hq hr
    (fun i hi => ha i (mem_filter.mp hi).1) he
  refine ⟨b,t,fun i hi hh => ht i hi ((restrict_residue (m:=m) (c:=c) (i:=i)
    hq (hb i hi) t).mp hh),?_⟩
  apply card_le_card_of_injOn (fun j => r+q*j)
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    have heq : (r+q*j)%q = r := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,heq⟩
    · calc
        _ < q + q*j := Nat.add_lt_add_right hr _
        _ = q*(j+1) := by rw [Nat.mul_succ,add_comm]
        _ ≤ q*(L/q) := Nat.mul_le_mul_left _ (mem_range.mp h1)
        _ ≤ _ := Nat.mul_div_le _ _
    intro i hi hm
    have hi' : i ∈ V := mem_filter.mpr ⟨hi,fun hd => Eq.trans (hm.symm.of_dvd hd) heq⟩
    exact h2 i hi' ((restrict_residue (m:=m) (c:=c) (i:=i) hq (hb i hi') j).mpr hm)
  intro i _ j _ hh
  exact Nat.mul_left_cancel hq.pos (Nat.add_left_cancel hh)

private theorem save {t r s : ℕ} (ht : t ≤ r+s) (hr : 0 < r) (n : ℕ) :
    t * 2^n ≤ r * 2^(n+s) := by
  have h : t ≤ r*2^s := calc
    _ ≤ r+s := ht
    _ ≤ r+r*s := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hr) _
    _ = r*(s+1) := by rw [Nat.mul_succ,add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  rw [Nat.add_comm n s,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

private theorem forced {t s : ℕ} (ht : t ≤ s) (n : ℕ) :
    t * 2^(n+1) ≤ 2^(n+s) := by
  have h : t*2 ≤ 2^s := by
    cases s with
    | zero => simp [Nat.eq_zero_of_le_zero ht]
    | succ s => rw [pow_succ]; exact Nat.mul_le_mul_right _ (ht.trans Nat.lt_two_pow_self)
  rw [pow_succ (2:ℕ) n,Nat.add_comm n s,pow_add (2:ℕ) s n,mul_comm (2^n),← mul_assoc]
  exact Nat.mul_le_mul_right _ h

private theorem select {P U : Finset ℕ} {m c : ℕ → ℕ} {q : ℕ}
    (hq : q.Prime) (hQ : q ∈ U → q ∣ m q)
    (hsmall : ∀ i ∈ U.erase q, ¬q ∣ m i) (a : ℕ) :
    ∃ R ⊆ range q, ∃ n : ℕ,
      cost U q * 2^n ≤ R.card * 2^(P \ U).card ∧
      ∀ r ∈ R, ((active P m c q r) \ U.erase q).card ≤ n ∧
        ∀ i ∈ active P m c q r, q ∣ m i → r = a%q := by
  let W := P \ U
  let S := W.filter fun i => q ∣ m i ∧ c i%q ≠ a%q
  let D := W \ S
  let F := S.image (fun i => c i%q)
  let T := range q \ F
  have hsub : T ⊆ range q := sdiff_subset
  have hS : D.card + S.card = (P \ U).card :=
    card_sdiff_add_card_eq_card (show S ⊆ W from filter_subset ..)
  have hT : q ≤ T.card + S.card := by
    have hF : F ⊆ range q := by
      rintro r hr
      obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ hq.pos)
    have he : T.card + F.card = q := (card_sdiff_add_card_eq_card hF).trans (card_range _)
    exact he.ge.trans (Nat.add_le_add_left card_image_le _)
  have ha : a%q ∈ T := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq.pos),?_⟩
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2.2 he
  have avoid {r i : ℕ} (hr : r ∈ T) (hi : i ∈ active P m c q r) (hu : i ∉ U) :
      i ∈ D := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,hu⟩,?_⟩
    intro h
    exact (mem_sdiff.mp hr).2 (mem_image.mpr
      ⟨i,h,(mem_filter.mp hi).2 (mem_filter.mp h).2.1⟩)
  have good {r : ℕ} (hr : r ∈ T) (hc : q ∈ U → c q%q ≠ r) :
      ((active P m c q r) \ U.erase q).card ≤ D.card ∧
        ∀ i ∈ active P m c q r, q ∣ m i → r = a%q := by
    have hx {i : ℕ} (hi : i ∈ active P m c q r) (hu : i ∈ U) : i ∈ U.erase q := by
      refine mem_erase.mpr ⟨?_,hu⟩
      rintro rfl
      exact hc hu ((mem_filter.mp hi).2 (hQ hu))
    constructor
    · apply card_le_card
      intro i h
      obtain ⟨hi,hn⟩ := mem_sdiff.mp h
      exact avoid hr hi (fun hu => hn (hx hi hu))
    intro i hi hd
    have hu : i ∉ U := fun h => hsmall i (hx hi h) hd
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (avoid hr hi hu)
    by_contra h
    exact hn (mem_filter.mpr ⟨hm,hd,fun he => h (((mem_filter.mp hi).2 hd).symm.trans he)⟩)
  by_cases hq' : q ∈ U
  · let R := T.erase (c q%q)
    have hR : R ⊆ T := erase_subset ..
    have hr : T.card - 1 ≤ R.card := pred_card_le_card_erase
    by_cases h : 0 < R.card
    · refine ⟨R,hR.trans hsub,D.card,?_,fun r hh => good (hR hh)
        (fun _ => (mem_erase.mp hh).1.symm)⟩
      rw [cost,ite_eq_left hq',← hS]
      exact save (by omega) h _
    refine ⟨{a%q}, singleton_subset_iff.mpr (hsub ha),D.card+1,?_,?_⟩
    · rw [cost,ite_eq_left hq',card_singleton,one_mul,← hS]
      exact forced (by omega) _
    rintro r hr'
    obtain rfl := mem_singleton.mp hr'
    refine ⟨(card_le_card ?_).trans (card_insert_le q D),fun _ _ _ => rfl⟩
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hne =>
      avoid ha hi (fun hu => hn (mem_erase.mpr ⟨hne,hu⟩)))
  refine ⟨T,hsub,D.card,?_,fun _ hr => good hr (fun h => (hq' h).elim)⟩
  rw [cost,ite_eq_right hq',← hS]
  exact save hT (card_pos.mpr ⟨_,ha⟩) _

private theorem factor_nonneg {U : Finset ℕ} (hu : ∀ p ∈ U, Nat.Prime p) : 0 ≤ factor U := by
  refine prod_nonneg fun p ph => sub_nonneg.mpr ?_
  exact div_le_self (by norm_num) (by exact_mod_cast (hu p ph).one_lt.le)

private theorem factor_erase {U : Finset ℕ} {q : ℕ} (hq : q.Prime) :
    (q:ℚ) * factor U = (cost U q : ℚ) * factor (U.erase q) := by
  by_cases h : q ∈ U
  · rw [cost,ite_eq_left h,Nat.cast_sub hq.one_lt.le,Nat.cast_one,factor,factor,
      ← mul_prod_erase _ _ h,← mul_assoc,mul_sub,mul_one,
      mul_div_cancel₀ _ (by exact_mod_cast hq.ne_zero : (q:ℚ) ≠ 0)]
  rw [cost,ite_eq_right h,erase_eq_of_notMem h]

private theorem prime_choice {L : ℕ} {P U : Finset ℕ} {m : ℕ → ℕ}
    (hne : L ≠ 1) (hs : U ⊆ P) (ho : Structured U m) (hd : ∀ i ∈ P, m i ∣ L) :
    ∃ q : ℕ, q.Prime ∧ q ∣ L ∧ ∀ i ∈ U.erase q, ¬ q ∣ m i := by
  by_cases h : U.Nonempty
  · let q := U.max' h
    have hq := ho q (max'_mem _ _)
    refine ⟨q,hq.1,hq.2.1.trans (hd _ (hs (max'_mem _ _))),?_⟩
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    have hlt : i < q := lt_of_le_of_ne (U.le_max' i hm) hne
    obtain ⟨hi,_,hv⟩ := ho i hm
    intro ht
    rcases hq.1.dvd_mul.mp (ht.trans hv) with h1|h2
    · exact hlt.not_ge (Nat.le_of_dvd hi.pos h1)
    exact hlt.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt hi.one_lt) h2).trans (Nat.sub_le ..))
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
  exact ⟨q,hq,hd,fun p ph => (h ⟨p,mem_of_mem_erase ph⟩).elim⟩

private theorem combine {L q w n : ℕ} {U R A : Finset ℕ}
    (hq : q.Prime) (hd : q ∣ L) (hu : 0 ≤ factor (U.erase q))
    (hcost : cost U q * 2^n ≤ R.card * 2^w)
    (h : ∀ r ∈ R, (↑(L/q):ℚ) * factor (U.erase q) ≤
      ((A.filter fun x => x%q = r).card:ℚ) * (2:ℚ)^n) :
    (L:ℚ) * factor U ≤ (A.card:ℚ) * (2:ℚ)^w := by
  have hc : (cost U q:ℚ) * 2^n ≤ R.card * (2:ℚ)^w := by exact_mod_cast hcost
  have he : (q:ℚ) * ↑(L/q) = L := by exact_mod_cast Nat.mul_div_cancel' hd
  have ht : (R.card:ℚ) * (↑(L/q) * factor (U.erase q)) ≤
      (A.card:ℚ) * (2:ℚ)^n := by
    have hb := sum_le_sum h
    rw [sum_const,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,
      sum_card_fiberwise_eq_card_filter] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset ..))) (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2^n)
  calc
    _ = ((cost U q:ℚ) * 2^n) * (↑(L/q) * factor (U.erase q)) := by
      rw [← he, mul_right_comm (q:ℚ),factor_erase hq]
      ring
    _ ≤ ((R.card:ℚ) * 2^w) * (↑(L/q) * factor (U.erase q)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (R.card:ℚ) * (↑(L/q) * factor (U.erase q)) * 2^w := by ring
    _ ≤ (A.card:ℚ) * 2^n * 2^w := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

theorem count {L : ℕ} {P U : Finset ℕ} {m c : ℕ → ℕ} {a : ℕ} (hl : 0 < L)
    (hs : U ⊆ P) (ho : Structured U m) (hd : ∀ i ∈ P, m i ∣ L)
    (ha : ∀ i ∈ P, ¬ a ≡ c i [MOD m i]) :
    (L:ℚ) * factor U ≤ ((survivors L P m c).card:ℚ) * 2^(P \ U).card := by
  induction L using Nat.strong_induction_on generalizing P U m c a with
  | ind L ih =>
    by_cases h : L = 1
    · subst L
      have hP : P = ∅ := eq_empty_of_forall_notMem fun i hi =>
        ha i hi ((by simp [Nat.ModEq,Nat.mod_one] : a ≡ c i [MOD 1]).of_dvd (hd i hi))
      have hU : U = ∅ := eq_empty_of_forall_notMem fun i hi => by
        have := hs hi
        simp [hP] at this
      simp [hP,hU,survivors,factor]
    obtain ⟨q,hq,hqL,hsmall⟩ := prime_choice h hs ho hd
    obtain ⟨R,hR,n,hcost,hr⟩ := select (P:=P) (c:=c) hq (fun h => (ho q h).2.1) hsmall a
    refine combine hq hqL (factor_nonneg (fun i hi => (ho i (mem_of_mem_erase hi)).1))
      hcost ?_
    intro r rh
    have hh : 0 < L/q := Nat.div_pos (Nat.le_of_dvd hl hqL) hq.pos
    have hU : U.erase q ⊆ active P m c q r := fun i hi =>
      mem_filter.mpr ⟨hs (mem_of_mem_erase hi),fun hd => (hsmall i hi hd).elim⟩
    have ho' : Structured (U.erase q) (shrink m q) := by
      intro i hi
      rw [shrink,ite_eq_right (hsmall i hi)]
      exact ho i (mem_of_mem_erase hi)
    obtain ⟨b,t,ht,hcard⟩ := branch (L:=L) hq (mem_range.mp (hR rh)) ha (hr r rh).2
    have hres := ih (L/q) (Nat.div_lt_self hl hq.one_lt) hh hU ho'
      (fun i hi => shrink_dvd hq hqL (hd i (mem_filter.mp hi).1)) ht
    exact hres.trans (mul_le_mul (Nat.cast_le.mpr hcard)
      (pow_le_pow_right₀ (by norm_num) (hr r rh).1) (by positivity) (by positivity))

#print axioms Erdos11.ExpSieve.count

end ExpSieve

namespace ExpSieve

private def bits (S : Finset ℕ) : ℕ := ∑ p ∈ S, Nat.log 2 p
private def wt (S : Finset ℕ) : ℚ := ∏ p ∈ S, 1/(p:ℚ)
private def total (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1+1/(p:ℚ))

private theorem bit_cost {P : Finset ℕ} {k : ℕ} (hp : OddPrimes P)
    (hs : ∀ p ∈ P, p ≤ 2^k) : bits P ≤ 2 * 2^k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have he := dyadic_product k P (fun p ph => ⟨(hp p ph).1,hs p ph⟩)
  rw [pow_mul]
  unfold bits
  rw [← prod_pow_eq_pow_sum]
  exact (prod_le_prod (fun p ph => Nat.pow_log_le_self 2 (hp p ph).1.ne_zero)).trans he

private theorem mean_cost {P : Finset ℕ} {k : ℕ} (hp : OddPrimes P)
    (hs : ∀ p ∈ P, p ≤ 2^k) :
    (∑ p ∈ P, (Nat.log 2 p:ℚ)/p) ≤ 4*k := by
  induction k generalizing P with
  | zero =>
    have h : P = ∅ := eq_empty_of_forall_notMem fun p ph =>
      (hp p ph).1.one_lt.not_ge (hs p ph)
    simp [h]
  | succ k ih =>
    let A := P.filter fun p => p ≤ 2^k
    let B := P.filter fun p => ¬p ≤ 2^k
    have ha := ih (P:=A) (fun p ph => hp p (mem_filter.mp ph).1)
      (fun _ ph => (mem_filter.mp ph).2)
    have hb : (∑ p ∈ B, (Nat.log 2 p:ℚ)/p) ≤ 4 := by
      calc
        _ ≤ ∑ p ∈ B, (Nat.log 2 p:ℚ)/2^k := by
          refine sum_le_sum fun p ph => div_le_div_of_nonneg_left (by positivity)
            (by positivity) ?_
          exact_mod_cast (lt_of_not_ge (mem_filter.mp ph).2).le
        _ ≤ _ := by
          simp_rw [div_eq_mul_inv]
          rw [← sum_mul,← Nat.cast_sum,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
          have h := bit_cost (P:=B) (k:=k+1) (fun p ph => hp p (mem_filter.mp ph).1)
            (fun p ph => hs p (mem_filter.mp ph).1)
          rw [pow_succ] at h
          exact_mod_cast (by omega : bits B ≤ 4 * 2^k)
    rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ 2^k),Nat.cast_succ]
    exact (add_le_add ha hb).trans_eq (by ring)

private theorem scaled_sum {P : Finset ℕ} :
    ∑ S ∈ P.powerset, (bits S:ℚ) * wt S ≤
      (∑ p ∈ P, (Nat.log 2 p:ℚ)/p) * total P := by
  induction P using Finset.induction_on with
  | empty => simp [bits]
  | @insert p P hn ih =>
    have ht : total P = ∑ S ∈ P.powerset, wt S := prod_one_add P
    have he : total (insert p P) = (1+1/(p:ℚ))*total P := prod_insert hn
    have hpos : 0 ≤ total P := by unfold total; positivity
    have hsum : ∑ S ∈ P.powerset, (bits (insert p S):ℚ) * wt (insert p S) =
        (Nat.log 2 p:ℚ)/p * total P + (1/(p:ℚ)) *
          ∑ S ∈ P.powerset, (bits S:ℚ)*wt S := by
      rw [ht,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro S hs
      have h : p ∉ S := fun h => hn (mem_powerset.mp hs h)
      rw [bits,sum_insert h,wt,prod_insert h,Nat.cast_add,bits,wt]
      ring
    rw [sum_powerset_insert hn,hsum,sum_insert hn,he]
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℚ) ≤ 1+1/p)
    have h2 : (0:ℚ) ≤ (Nat.log 2 p:ℚ)/p * (1/p) * total P := by positivity
    linarith only [h1,h2]

private theorem harmonic_upper {D : Finset ℕ} {k : ℕ} (hs : ∀ i ∈ D, 0 < i ∧ i ≤ 2^k) :
    (∑ i ∈ D, 1/(i:ℚ)) ≤ (k:ℚ)+1 := by
  induction k generalizing D with
  | zero =>
    have hsub : D ⊆ {1} := by
      intro i hi
      obtain ⟨h,h'⟩ := hs i hi
      rw [pow_zero] at h'
      exact mem_singleton.mpr (h'.antisymm h)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (by norm_num)
  | succ k ih =>
    let A := D.filter fun i => i ≤ 2^k
    let B := D.filter fun i => ¬i ≤ 2^k
    have ha := ih (D:=A) (fun i hi =>
      ⟨(hs i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
    have hsub : B ⊆ Ioc (2^k) (2^(k+1)) := fun i hi =>
      mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hi).2,(hs i (mem_filter.mp hi).1).2⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ioc,pow_succ] at hc
    have hb : (∑ i ∈ B, 1/(i:ℚ)) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ B, 1/(2:ℚ)^k := sum_le_sum fun i hi =>
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (lt_of_not_ge (mem_filter.mp hi).2).le)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
            div_le_iff₀ (by positivity),one_mul]
          exact_mod_cast (by omega : B.card ≤ 2^k)
    rw [← sum_filter_add_sum_filter_not D (fun i => i ≤ 2^k),Nat.cast_succ]
    exact add_le_add ha hb

private theorem subset_upper {P : Finset ℕ} {k : ℕ} (hp : OddPrimes P) :
    (∑ S ∈ P.powerset.filter (fun S => bits S ≤ k), wt S) ≤ 2*k+1 := by
  let X := P.powerset.filter fun S => bits S ≤ k
  let N := fun S : Finset ℕ => ∏ p ∈ S, p
  have hpr {S : Finset ℕ} (h : S ∈ X) (p : ℕ) (ph : p ∈ S) : Nat.Prime p :=
    (hp _ (mem_powerset.mp (mem_filter.mp h).1 ph)).1
  have hinj : Set.InjOn N X := by
    intro S hs T ht he
    have h := congrArg Nat.primeFactors he
    dsimp only [N] at h
    rwa [Nat.primeFactors_prod (hpr hs),Nat.primeFactors_prod (hpr ht)] at h
  have hsize : ∀ n ∈ X.image N, 0 < n ∧ n ≤ 2^(2*k) := by
    intro n hn
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hn
    refine ⟨prod_pos fun p ph => (hpr hs p ph).pos,?_⟩
    calc
      _ ≤ ∏ p ∈ S, 2^(2 * Nat.log 2 p) := by
        refine prod_le_prod fun p ph => (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans ?_
        have := Nat.log_pos (by decide : 1 < 2) (hpr hs p ph).two_le
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum,← mul_sum]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (mem_filter.mp hs).2)
  have hh := harmonic_upper hsize
  rw [sum_image hinj,Nat.cast_mul,Nat.cast_ofNat] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro S _
  rw [wt,prod_div_distrib,prod_const_one]
  simp only [N,Nat.cast_prod]


private theorem total_upper {P : Finset ℕ} {k : ℕ} (hk : 0 < k) (hp : OddPrimes P)
    (hs : ∀ p ∈ P, p ≤ 2^k) : total P ≤ 32*k + 2 := by
  let B := P.powerset.filter fun S => ¬bits S ≤ 8*k
  have hpos : 0 ≤ total P := by unfold total; positivity
  have hb : (∑ S ∈ B, wt S) ≤ total P / 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 8*k)
    calc
      _ = ∑ S ∈ B, (8*(k:ℚ))*wt S := by rw [mul_sum]
      _ ≤ ∑ S ∈ B, (bits S:ℚ)*wt S := by
        refine sum_le_sum fun S h => mul_le_mul_of_nonneg_right ?_ (by unfold wt; positivity)
        exact_mod_cast (lt_of_not_ge (mem_filter.mp h).2).le
      _ ≤ ∑ S ∈ P.powerset, (bits S:ℚ)*wt S :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by unfold wt; positivity)
      _ ≤ 4*k*total P :=
        scaled_sum.trans (mul_le_mul_of_nonneg_right (mean_cost hp hs) hpos)
      _ = _ := by ring
  have hsum := sum_filter_add_sum_filter_not P.powerset (fun S => bits S ≤ 8*k) wt
  have ht : total P = ∑ S ∈ P.powerset, wt S := prod_one_add P
  have hsmall := subset_upper (k:=8*k) hp
  rw [Nat.cast_mul,Nat.cast_ofNat] at hsmall
  dsimp only [B] at hb
  linarith only [hb,hsum,ht,hsmall]

private theorem telescope (n : ℕ) :
    (∏ i ∈ Icc 2 (n+1), (1-1/(i:ℚ))*(1+1/(i:ℚ))) =
      ((n:ℚ)+2)/(2*(n+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    push_cast
    field_simp
    ring

private theorem correction {P : Finset ℕ} {N : ℕ} (hp : OddPrimes P)
    (hs : ∀ p ∈ P, p ≤ N) : 1/2 ≤
      (∏ p ∈ P, (1 - 1/(p:ℚ))) * total P := by
  have hsub : P ⊆ Icc 2 (N+1) := fun p ph =>
    mem_Icc.mpr ⟨(hp p ph).1.two_le,(hs p ph).trans (Nat.le_succ _)⟩
  rw [total,← prod_mul_distrib]
  refine le_trans (b:=∏ i ∈ Icc 2 (N+1), (1-1/(i:ℚ))*(1+1/(i:ℚ))) ?_
    (prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_)
  · rw [telescope,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only
  · intro i hi
    apply mul_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    have hl := (mem_Icc.mp hi).1
    exact div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ i by omega))
  intro i _ _
  nlinarith only [sq_nonneg (1/(i:ℚ))]

theorem prime_factor_lower {P : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hp : OddPrimes P) (hs : ∀ p ∈ P, p ≤ 2^k) :
    1 ≤ (64*k+4) * ∏ p ∈ P, (1 - 1/(p:ℚ)) := by
  have hpos : 0 ≤ ∏ p ∈ P, (1 - 1/(p:ℚ)) := by
    refine prod_nonneg fun p ph => sub_nonneg.mpr ?_
    exact div_le_self (by norm_num) (by exact_mod_cast (hp p ph).1.one_lt.le)
  have h := (correction hp hs).trans
    (mul_le_mul_of_nonneg_left (total_upper hk hp hs) hpos)
  linarith only [h]

#print axioms Erdos11.ExpSieve.prime_factor_lower

end ExpSieve

end Erdos11
end
