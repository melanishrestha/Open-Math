module

public import Mathlib.Algebra.BigOperators.Field
public import PrimeBands
import all PrimeRows
import all WitnessCost

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11
namespace PrimeRows

variable {n m k s x L : ℕ} {P : Finset ℕ}

private theorem tail_log (hm : 0 < m) (hs : 0 < s) (hp : OddPrimes P)
    (ht : ∀ p ∈ P, m^3 < squareOrder p) (ho : Odd n)
    (hr : ∀ p ∈ P, ¬p ∣ n ∧ 8*m^3 < p) (hk : 2^k ≤ 8*m^3) :
    k*s*(∑ p ∈ P, (pairHits (m^3) p (pairTarget n p)).card) ≤
      k*26*m^2*s^2*(strongPrimes P n m s).card + 2574*m^6 := by
  let f := fun p => (pairHits (m^3) p (pairTarget n p)).card
  have hmax (p) (ph : p ∈ P) : f p ≤ m^3 :=
    pairHits_short_linear (hp p ph).1 (hp p ph).2 (ht p ph).le _
  have hb (p) (ph : p ∈ P) : 2^k ≤ p := hk.trans (hr p ph).2.le
  have h (u : ℕ) (hu : 0 < u) :
      k*s^2*(P.filter (fun p => 26*m^2*s*u < f p)).card*u^2 ≤ 33*m^4 := by
    let R := P.filter (fun p => 26*m^2*s*u < f p)
    have hR : OddPrimes R := fun p ph => hp p (mem_filter.mp ph).1
    rw [show k*s^2*R.card*u^2 = k*R.card*(s*u)^2 by ring]
    apply hit_tail hR (fun p ph => hb p (mem_filter.mp ph).1) (Nat.mul_pos hs hu)
    intro p ph
    obtain ⟨ph',hf⟩ := mem_filter.mp ph
    obtain ⟨hpr,hod⟩ := hR p ph
    obtain ⟨hn,hp'⟩ := hr p ph'
    by_contra! e
    rw [mul_assoc (26*m^2)] at hf
    exact hf.not_ge (pairHits_high_order_full hpr hod (pairTarget_unit ho hod hn) hm
      (Nat.mul_pos hs hu) (ht _ ph').le hp' e.1.le e.2.le)
  have hu := weak_square_sum (by positivity : 0 < 26*m^2*s) hmax h
  let E := P.filter fun p => ¬AboveThreshold p n m s
  have hE : OddPrimes E := fun p ph => hp p (mem_filter.mp ph).1
  have hl : k*E.card*s^2 ≤ 33*m^4 := by
    apply hit_tail hE (fun p ph => hb p (mem_filter.mp ph).1) hs
    intro p ph
    obtain ⟨hph,he⟩ := mem_filter.mp ph
    by_contra! hh
    exact he ⟨(hr _ hph).1,(hr _ hph).2,hh⟩
  have he : P.card = (strongPrimes P n m s).card + E.card := by
    unfold strongPrimes E
    exact (card_filter_add_card_filter_not ..).symm
  rw [he] at hu
  apply Nat.le_of_mul_le_mul_left _ hs
  change s*(k*s*(∑ p ∈ P, f p)) ≤ _
  linarith only [hu,Nat.mul_le_mul_left (26*m^2*s) hl]

theorem high_pair_log_cost (hx : 0 < x) (hs : 0 < s) (hk : 2^k ≤ 8*x^60)
    (hp : OddPrimes P) (ht : ∀ p ∈ P, 2*x^60 < squareOrder p)
    (ho : Odd n) (hu : n ≤ 2^(2*x^60)) :
    k*s*(∑ p ∈ P, (pairHits (x^60) p (pairTarget n p)).card) ≤
      k*26*x^40*s^2*(strongPrimes P n (x^20) s).card + 2574*x^120 +
      k*s*(1433*x^118) := by
  let U := P.filter fun p => ¬p ∣ n ∧ 8*x^60 < p
  let V := P.filter fun p => ¬(¬p ∣ n ∧ 8*x^60 < p)
  have hpU : OddPrimes U := fun p ph => hp p (mem_filter.mp ph).1
  have hpV : OddPrimes V := fun p ph => hp p (mem_filter.mp ph).1
  have hr (p) (ph : p ∈ V) : p ∣ n ∨ p ≤ 8*x^60 := by
    by_cases h : p ∣ n
    · exact Or.inl h
    exact Or.inr (le_of_not_gt (fun h' => (mem_filter.mp ph).2 ⟨h,h'⟩))
  have hn : 0 < n := by
    rw [Nat.odd_iff] at ho
    omega
  have h1 := rare_hits hx hpV (fun p ph => ht p (mem_filter.mp ph).1) hn hu hr
  have htU (p) (ph : p ∈ U) : (x^20)^3 < squareOrder p := by
    have := ht p (mem_filter.mp ph).1
    rw [← pow_mul,show 20*3 = 60 by decide]
    omega
  have h2 := tail_log (m:=x^20) (by positivity) hs hpU htU ho
    (fun p ph => by rw [← pow_mul]; exact (mem_filter.mp ph).2)
    (k:=k) (by rw [← pow_mul]; exact hk)
  have hc : strongPrimes U n (x^20) s ⊆ strongPrimes P n (x^20) s := by
    intro p ph
    obtain ⟨ph,h⟩ := mem_strongPrimes.mp ph
    exact mem_strongPrimes.mpr ⟨(mem_filter.mp ph).1,h⟩
  rw [← sum_filter_add_sum_filter_not P (fun p => ¬p ∣ n ∧ 8*x^60 < p),mul_add]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ h1)
  rw [← pow_mul,← pow_mul,← pow_mul] at h2
  exact h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card hc)) _)

theorem high_pair_many_log (hx : 2^56 ≤ x) (hk : 2^k ≤ 8*x^60)
    (hp : OddPrimes P) (ht : ∀ p ∈ P, 2*x^60 < squareOrder p)
    (ho : Odd n) (hu : n ≤ 2^(2*x^60))
    (hc : (x^60)^2 ≤ 2^21*k*(∑ p ∈ P, (pairHits (x^60) p (pairTarget n p)).card)) :
    x^80 ≤ 2^62*k*(strongPrimes P n (x^20) (2^35)).card := by
  have hx' : 0 < x := by omega
  have hk' : k ≤ 120*x := by
    have hx1 : x < 2^x := Nat.lt_two_pow_self
    have h1 : 2^k < 2^(3+x*60) := by
      rw [pow_add,pow_mul]
      exact hk.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hx1 (by decide)) (by decide))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    omega
  have hb := high_pair_log_cost hx' (by decide : 0 < 2^35) hk hp ht ho hu
  have h1 := Nat.mul_le_mul_left (2^14) hc
  have h2 : k*2^35*(1433*x^118) ≤ x^120 := by
    have he : k*2^35*1433 ≤ x*x :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk')).trans
        (by linarith only [Nat.mul_le_mul_left x hx,Nat.zero_le x])
    exact (show k*2^35*(1433*x^118) = k*2^35*1433*x^118 by ring).trans_le
      ((Nat.mul_le_mul_right _ he).trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8192*x^40)
  linarith only [h1,h2,hb,Nat.zero_le
    (k*x^40*(strongPrimes P n (x^20) (2^35)).card)]

#print axioms Erdos11.PrimeRows.high_pair_many_log
end PrimeRows
end Erdos11
end

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11
namespace PrimeRows

private theorem exponent_scale {t : ℕ} (ht : 20 ≤ t) : 32*(t+8)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t h ih => rw [pow_succ 2 t]; nlinarith

theorem log_square_saving_scale (a : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∃ b m : ℕ,
      2^22 * (L.log2)^(a+1) ≤ 2^b ∧ 6 ≤ m ∧ 3*m*(m+1) ≤ 2^m ∧
      2^(2^((m+3)*m+4)) ≤ L ∧ 6*b+(2*m+7)*m+34 ≤ 2^m := by
  filter_upwards [eventually_ge_atTop (2^(2^(2^(max 20 a))) : ℕ)] with L hl
  have hL : L ≠ 0 := ((Nat.two_pow_pos _).trans_le hl).ne'
  have h1 := (Nat.le_log2 hL).mpr hl
  have hL1 : L.log2 ≠ 0 := ((Nat.two_pow_pos _).trans_le h1).ne'
  have h2 := (Nat.le_log2 hL1).mpr h1
  have hL2 : L.log2.log2 ≠ 0 := ((Nat.two_pow_pos _).trans_le h2).ne'
  let t := L.log2.log2.log2
  have ht : max 20 a ≤ t := (Nat.le_log2 hL2).mpr h2
  have ht1 : 20 ≤ t := (le_max_left _ _).trans ht
  have ht2 : a ≤ t := (le_max_right _ _).trans ht
  let b := 22 + (L.log2.log2+1)*(a+1)
  let m := 2*t+8
  have hu : 32*(t+8)^2 ≤ 2^t := exponent_scale ht1
  have hv : 2^t ≤ 2^m := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  refine ⟨b,m,?_,by unfold m; omega,?_,?_,?_⟩
  · unfold b
    rw [pow_add 2 22,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
  · dsimp only [m] at *
    nlinarith only [hu,hv,ht1]
  · refine (Nat.le_log2 hL).mp ((Nat.le_log2 hL1).mp (le_trans ?_ (Nat.log2_self_le hL2)))
    change (m+3)*m+4 ≤ 2^t
    dsimp only [m]
    nlinarith only [hu,ht1]
  · have ha : a+1 ≤ 2^t := (Nat.succ_le_succ ht2).trans Nat.lt_two_pow_self
    have h3 : L.log2.log2 + 1 ≤ 2^(t+1) := Nat.lt_log2_self
    have h4 := Nat.mul_le_mul h3 ha
    rw [pow_succ] at h4
    have h5 : 2^m = 2^t*2^t*256 := by
      unfold m
      rw [two_mul,pow_add,pow_add]
      rfl
    rw [h5]
    unfold b m
    have h6 : 2^t ≤ 2^t*2^t := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    nlinarith only [hu,h4,h6,ht1]

theorem prime_square_saving (a : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n → ∀ S ⊆ pairIndices L,
      (∀ z ∈ S, ¬Screened n (L^2*L.log2^a) (pairShift z)) →
      2^22 * L.log2 * S.card ≤ L^2 := by
  filter_upwards [log_square_saving_scale a,eventually_ge_atTop 2] with L h hl n ho hn S hs hf
  obtain ⟨b,m,hb,hm,hc,hscale,hbudget⟩ := h
  have hpos : 1 ≤ L.log2 := (Nat.le_log2 (by omega : L ≠ 0)).mpr hl
  have h1 : 2^22 * L.log2 ≤ 2^b := (Nat.mul_le_mul_left _
    (Nat.le_self_pow (Nat.succ_ne_zero a) L.log2)).trans hb
  have h2 : L.log2^a ≤ 2^b := ((Nat.pow_le_pow_right hpos (Nat.le_succ a)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hb
  rw [mul_comm _ S.card]
  refine (Nat.mul_le_mul_left _ h1).trans (pair_indices_square_saving
    ho hn hm hc hscale hbudget hs ?_)
  intro z hz
  have h := hf z hz
  unfold Screened at h
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2))⟩

#print axioms Erdos11.PrimeRows.log_square_saving_scale
#print axioms Erdos11.PrimeRows.prime_square_saving
end PrimeRows
end Erdos11
end

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11
namespace PrimeRows

variable {n L x M : ℕ} {S : Finset (ℕ × ℕ)} {P : Finset ℕ}

def PrimeGap (L q : ℕ) : Prop := q.Prime ∧ L < 64*q ∧ 8*q ≤ 7*L

def PrimeIndex (L : ℕ) (z : ℕ × ℕ) : Prop :=
  ∃ i q, i < L/64 ∧ PrimeGap L q ∧ z = (i,i+q)

noncomputable def primeShifts (L : ℕ) : Finset ℕ :=
  ((pairIndices L).filter (PrimeIndex L)).image pairShift

def Heavy (L p : ℕ) : Prop :=
  2*L < squareOrder p ∧ 4*L < p ∧ L^4 ≤ (2^72*p)^3 ∧
    L^2 ≤ (2^72*orderOf (2 : ZMod p))^3

def ManyHeavy (n L M : ℕ) : Prop :=
  ∃ P : Finset ℕ, ShiftMatching n M (primeShifts L) P ∧
    L^4 ≤ (2^64*L.log2*P.card)^3 ∧ ∀ p ∈ P, ¬p ∣ n ∧ Heavy L p

theorem prime_index_mem {z : ℕ × ℕ} (hz : PrimeIndex L z) :
    z ∈ pairIndices L ∧ 64*z.2 < 57*L := by
  obtain ⟨i,q,hi,⟨hp,_,hq⟩,rfl⟩ := hz
  have := hp.pos
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (by dsimp; omega)⟩,by dsimp; omega⟩,by dsimp; omega⟩

private theorem power_scale (hL : (2^56)^60 ≤ L) :
    ∃ x : ℕ, 2^56 ≤ x ∧ x^60 ≤ L ∧ 57*L ≤ 64*x^60 := by
  let R (t : ℕ) := t^60 ≤ L
  let x := Nat.findGreatest R L
  have h0 : 2^56 ≤ L := (Nat.le_self_pow (by decide : 60 ≠ 0) _).trans hL
  have hx : 2^56 ≤ x := Nat.le_findGreatest (P:=R) h0 hL
  have h1 : x^60 ≤ L := Nat.findGreatest_spec (P:=R) h0 hL
  have hx' : 1024 ≤ x := by omega
  have h2 : x+1 ≤ L := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 2 ≤ 60)
    nlinarith only [hx',h1,h]
  have h3 : L < (x+1)^60 := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=R) (Nat.lt_succ_self x) h2)
  refine ⟨x,hx,h1,(Nat.mul_le_mul_left _ h3.le).trans ?_⟩
  have h4 : 57*1025^60 ≤ 64*1024^60 := by decide
  have h5 := Nat.pow_le_pow_left (by linarith only [hx'] : (x+1)*1024 ≤ x*1025) 60
  rw [mul_pow,mul_pow] at h5
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1024^60)
  rw [mul_assoc 57,mul_assoc 64]
  refine (Nat.mul_le_mul_left _ h5).trans ?_
  rw [mul_left_comm 57,mul_left_comm 64]
  exact Nat.mul_le_mul_left _ h4

private theorem above_heavy {p : ℕ} (h1 : 57*L ≤ 64*x^60)
    (ht : 2*L < squareOrder p) (hp : AboveThreshold p n (x^20) (2^35)) :
    ¬p ∣ n ∧ Heavy L p := by
  obtain ⟨hn,hp,hq,hr⟩ := hp
  rw [← pow_mul,show 20*3 = 60 by decide] at hp
  rw [← pow_mul,← pow_mul] at hq hr
  have h2 : L ≤ 2*x^60 := by omega
  refine ⟨hn,ht,by omega,?_,?_⟩
  · calc
      _ ≤ (2*x^60)^4 := Nat.pow_le_pow_left h2 _
      _ ≤ (4*x^80)^3 := by ring_nf; omega
      _ ≤ _ := Nat.pow_le_pow_left (by norm_num at hq ⊢; omega) _
  calc
    _ ≤ (2*x^60)^2 := Nat.pow_le_pow_left h2 _
    _ ≤ (4*x^40)^3 := by ring_nf; omega
    _ ≤ _ := Nat.pow_le_pow_left (by norm_num at hr ⊢; omega) _

theorem high_aggregate (hL : (2^56)^60 ≤ L) (ho : Odd n)
    (hu : n ≤ 2^(10*L/9)) (hf : ¬Two n)
    (hc : L^2 ≤ 2^21*L.log2*S.card)
    (hs : ∀ z ∈ S, PrimeIndex L z ∧ pairShift z < n ∧ Screened n M (pairShift z) ∧
      ∀ p : ℕ, p.Prime → p^2 ∣ n-pairShift z → Odd p → 2*L < squareOrder p) :
    ManyHeavy n L M := by
  obtain ⟨x,hx,h1,h2⟩ := power_scale hL
  have hs' (t) (th : t ∈ S.image pairShift) : 2 ∣ t ∧ t < n ∧ ¬Squarefree (n-t) := by
    obtain ⟨z,zh,rfl⟩ := mem_image.mp th
    have hl := (hs z zh).2.1
    refine ⟨dvd_add (dvd_pow_self _ (Nat.succ_ne_zero _)) (dvd_pow_self _ (Nat.succ_ne_zero _)),
      hl,fun h => hf ?_⟩
    exact ⟨n-pairShift z,z.1+1,z.2+1,h,by rw [add_assoc]; exact (Nat.sub_add_cancel hl.le).symm⟩
  obtain ⟨P,hp,he⟩ := shift_assignment ho M hs'
  have hP : ShiftMatching n M (primeShifts L) P ∧ ∀ p ∈ P, 2*L < squareOrder p := by
    obtain ⟨hpr,f,hi,h⟩ := hp
    refine ⟨⟨hpr,f,hi,fun p ph => ?_⟩,fun p ph => ?_⟩
    · obtain ⟨hh,hd,hb⟩ := h p ph
      obtain ⟨z,zh,hz⟩ := mem_image.mp hh
      have hzi := (hs z zh).1
      exact ⟨mem_image.mpr ⟨z,mem_filter.mpr ⟨(prime_index_mem hzi).1,hzi⟩,hz⟩,hd,hb⟩
    obtain ⟨hh,hd,_⟩ := h p ph
    obtain ⟨z,zh,hz⟩ := mem_image.mp hh
    rw [← hz] at hd
    exact (hs z zh).2.2.2 p (hpr p ph).1 hd (hpr p ph).2
  have hsub : S ⊆ P.biUnion (fun p => pairHits (x^60) p (pairTarget n p)) := by
    intro z zh
    obtain ⟨hzi,hl,hsc,_⟩ := hs z zh
    obtain ⟨p,ph,hd⟩ := he _ (mem_image_of_mem pairShift zh) hsc
    obtain ⟨hi,hj⟩ := prime_index_mem hzi
    have hij := (mem_filter.mp hi).2
    refine mem_biUnion.mpr ⟨p,ph,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩⟩
    have hodd : Odd (p^2) := (hp.1 p ph).2.pow
    apply Nat.ModEq.cancel_left_of_coprime hodd.coprime_two_right
    rw [pairTarget,Nat.mul_div_cancel' (ho.add_odd hodd).two_dvd,mul_add,← pow_succ',← pow_succ']
    exact Nat.modEq_add_modulus_iff.mpr ((Nat.modEq_iff_dvd' hl.le).mpr hd)
  have h3 : 2^L.log2 ≤ 8*x^60 := (Nat.log2_self_le
    (by have := Nat.two_pow_pos 56; have := Nat.le_self_pow (by decide : 60 ≠ 0) x; omega :
      L ≠ 0)).trans (by omega)
  have h4 := high_pair_many_log hx h3 hp.1
    (fun p ph => (Nat.mul_le_mul_left _ h1).trans_lt (hP.2 p ph)) ho
    (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    ((Nat.pow_le_pow_left h1 2).trans (hc.trans (Nat.mul_le_mul_left _
      ((card_le_card hsub).trans card_biUnion_le))))
  refine ⟨strongPrimes P n (x^20) (2^35),hP.1.mono
    (fun _ ph => (mem_strongPrimes.mp ph).1),?_,?_⟩
  · calc
      _ ≤ (2*x^60)^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (4*x^80)^3 := by ring_nf; omega
      _ ≤ _ := Nat.pow_le_pow_left (by linarith only [h4]) _
  intro p ph
  obtain ⟨ph,h⟩ := mem_strongPrimes.mp ph
  exact above_heavy h2 (hP.2 p ph) h

#print axioms Erdos11.PrimeRows.high_aggregate
end PrimeRows
end Erdos11
end

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11
namespace PrimeRows

variable {n L M q : ℕ} {Q : Finset ℕ} {U : ℕ → Finset ℕ}

def LowHit (n L M : ℕ) (z : ℕ × ℕ) : Prop :=
  pairShift z < n ∧ Screened n M (pairShift z) ∧
    ∃ p, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L ∧ ¬p ∣ n ∧
      p^2 ∣ n-pairShift z

def DenseLow (n L M q : ℕ) : Prop :=
  ∃ T ⊆ range (L/64), 34*(L/64+364) < 364*T.card ∧
    ∀ i ∈ T, LowHit n L M (i,i+q)

def DenseRows (n L M : ℕ) : Prop :=
  ∃ Q : Finset ℕ, L ≤ 8*L.log2*Q.card ∧ ∀ q ∈ Q, PrimeGap L q ∧ DenseLow n L M q

noncomputable def lowPositions (n L M : ℕ) : Finset (ℕ × ℕ) :=
  (pairIndices L).filter fun z => PrimeIndex L z ∧ LowHit n L M z

def indexedRows (Q : Finset ℕ) (U : ℕ → Finset ℕ) :=
  Q.biUnion fun q => (U q).image (fun i => (i,i+q))

theorem mem_indexedRows {z : ℕ × ℕ} :
    z ∈ indexedRows Q U ↔ ∃ q ∈ Q, ∃ i ∈ U q, (i,i+q) = z := by
  simp only [indexedRows,mem_biUnion,mem_image]

theorem card_indexedRows :
    (indexedRows Q U).card = ∑ q ∈ Q, (U q).card := by
  unfold indexedRows
  rw [card_biUnion]
  · refine sum_congr rfl fun q _ => card_image_of_injective _ ?_
    intro i j he
    exact (Prod.mk.inj he).1
  intro q _ r _ hne
  apply disjoint_left.mpr
  intro z zh wh
  obtain ⟨i,_,rfl⟩ := mem_image.mp zh
  obtain ⟨j,_,he⟩ := mem_image.mp wh
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  omega

theorem row_total {A : ℕ} (hq : L ≤ 8*L.log2*Q.card) (ht : ∀ q ∈ Q, L ≤ A*(U q).card) :
    L^2 ≤ (8*A)*L.log2*(indexedRows Q U).card := by
  have hu : Q.card*L ≤ A*(indexedRows Q U).card := by
    rw [card_indexedRows,Finset.mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum ht
  calc
    _ ≤ (8*L.log2*Q.card)*L := by rw [sq]; exact Nat.mul_le_mul_right _ hq
    _ = 8*L.log2*(Q.card*L) := mul_assoc ..
    _ ≤ _ := (Nat.mul_le_mul_left _ hu).trans_eq (by ring)

theorem DenseRows.positions (h : DenseRows n L M) :
    L^2 ≤ 8192*L.log2*(lowPositions n L M).card := by
  obtain ⟨Q,hQ,hq⟩ := h
  have ex (q) (qh : q ∈ Q) := (hq q qh).2
  unfold DenseLow at ex
  choose! U hu hc he using ex
  have hT (q) (qh : q ∈ Q) : L ≤ 1024*(U q).card := by have := hc q qh; omega
  have hi : indexedRows Q U ⊆ lowPositions n L M := by
    intro z zh
    obtain ⟨q,qh,i,ih,rfl⟩ := mem_indexedRows.mp zh
    have hz : PrimeIndex L (i,i+q) := ⟨i,q,mem_range.mp (hu q qh ih),(hq q qh).1,rfl⟩
    exact mem_filter.mpr ⟨(prime_index_mem hz).1,hz,he q qh i ih⟩
  exact (row_total hQ hT).trans (Nat.mul_le_mul_left _ (card_le_card hi))

#print axioms Erdos11.PrimeRows.DenseRows.positions
end PrimeRows
end Erdos11
end

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11
namespace PrimeRows

theorem prime_row_alternative (a : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, 2^(L+1) < n → n ≤ 2^(10*L/9) → Odd n → ¬Two n →
      let M := L^2*L.log2^a
      DenseRows n L M ∨ ManyHeavy n L M := by
  filter_upwards [prime_row_sieve,prime_square_saving a,eventually_ge_atTop ((2^56)^60 : ℕ)]
    with L hs hb hL n hn hu ho hf M
  obtain ⟨Q,hQ,hq⟩ := hs n hn hu
  let U := Q.filter (DenseLow n L M)
  let V := Q.filter (fun q => ¬DenseLow n L M q)
  have hg (q) (qh : q ∈ Q) : PrimeGap L q :=
    ⟨(hq q qh).1,(hq q qh).2.1,(hq q qh).2.2.1⟩
  by_cases hU : L ≤ 8*L.log2*U.card
  · left
    exact ⟨U,hU,fun q qh => ⟨hg q (mem_filter.mp qh).1,(mem_filter.mp qh).2⟩⟩
  right
  have hV : L ≤ 8*L.log2*V.card := by
    have h : U.card + V.card = Q.card := card_filter_add_card_filter_not ..
    rw [← h,mul_add] at hQ
    linarith only [hQ,hU]
  have ex (q) (qh : q ∈ V) := (hq q (mem_filter.mp qh).1).2.2.2
  choose! S hS hc he using ex
  let T (q : ℕ) := (S q).filter fun i => LowHit n L M (i,i+q)
  let R (q : ℕ) := S q \ T q
  have hR (q) (qh : q ∈ V) : L ≤ 16384*(R q).card := by
    have ht : 364*(T q).card ≤ 34*(L/64+364) := by
      apply le_of_not_gt
      exact fun h => (mem_filter.mp qh).2 ⟨T q,(filter_subset ..).trans (hS q qh),
        h,fun _ ih => (mem_filter.mp ih).2⟩
    have hr : (S q).card ≤ (R q).card + (T q).card := card_le_card_sdiff_add_card
    have := hc q qh
    have hlarge : 2^30 ≤ L := (by decide : 2^30 ≤ (2^56)^60).trans hL
    omega
  let A := indexedRows V R
  have ha : L^2 ≤ (8*16384)*L.log2*A.card := row_total hV hR
  have hA (z) (zh : z ∈ A) : PrimeIndex L z ∧ pairShift z < n ∧
      (Screened n M (pairShift z) →
      ∀ p : ℕ, p.Prime → p^2 ∣ n-pairShift z → Odd p → 2*L < squareOrder p) := by
    obtain ⟨q,qh,i,ih,rfl⟩ := mem_indexedRows.mp zh
    obtain ⟨ih,ht⟩ := mem_sdiff.mp ih
    obtain ⟨hl,he'⟩ := he q qh i ih
    refine ⟨⟨i,q,mem_range.mp (hS q qh ih),hg q (mem_filter.mp qh).1,rfl⟩,hl,?_⟩
    intro hs' p hp hd hod
    obtain ⟨hpn,hw⟩ := he' p hp hd hod
    exact lt_of_not_ge fun h => ht (mem_filter.mpr ⟨ih,hl,hs',p,
      (hw.resolve_left h.not_gt).1,(hw.resolve_left h.not_gt).2,h,hpn,hd⟩)
  let B := A.filter fun z => ¬ Screened n M (pairShift z)
  have hB : 2^22*L.log2*B.card ≤ L^2 := by
    refine hb n ho ((Nat.pow_le_pow_right (by decide) (Nat.le_succ L)).trans hn.le) B ?_
      (fun _ zh => (mem_filter.mp zh).2)
    exact fun z zh => (prime_index_mem (hA z (mem_filter.mp zh).1).1).1
  refine high_aggregate (S:=A \ B) hL ho hu hf ?_ ?_
  · have ht : A.card ≤ (A \ B).card + B.card := card_le_card_sdiff_add_card
    linarith only [ha,hB,Nat.mul_le_mul_left L.log2 ht,Nat.zero_le (L.log2*B.card)]
  intro z zh
  obtain ⟨zh,h⟩ := mem_sdiff.mp zh
  obtain ⟨hi,hl,hf'⟩ := hA z zh
  have hsc : Screened n M (pairShift z) := by
    by_contra hs'
    exact h (mem_filter.mpr ⟨zh,hs'⟩)
  exact ⟨hi,hl,hsc,hf' hsc⟩

theorem prime_gap_alternative (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let L := n.log2-2
      let M := L^2*L.log2^a
      DenseRows n L M ∨ ManyHeavy n L M := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (prime_row_alternative a)
  filter_upwards [eventually_ge_atTop (2^(J+64) : ℕ)] with n hn ho hf L M
  have hpos := (Nat.two_pow_pos _).trans_le hn
  have hlog := (Nat.le_log2 hpos.ne').mpr hn
  have hl : J ≤ L := by unfold L; omega
  have ha : 2^(L+1) < n := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
    (show L+1 < n.log2 by unfold L; omega)).trans_le (Nat.log2_self_le hpos.ne')
  have hb : n ≤ 2^(10*L/9) := Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  exact hJ L hl n ha hb ho hf

theorem prime_gap_high_of_few_low (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let L := n.log2-2
      let M := L^2*L.log2^a
      8192*L.log2*(lowPositions n L M).card < L^2 → ManyHeavy n L M := by
  filter_upwards [prime_gap_alternative a] with n h ho hf L M hl
  exact (h ho hf).resolve_left fun he => hl.not_ge he.positions

#print axioms Erdos11.PrimeRows.prime_row_alternative
#print axioms Erdos11.PrimeRows.prime_gap_alternative
#print axioms Erdos11.PrimeRows.prime_gap_high_of_few_low
end PrimeRows
end Erdos11
end

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11
namespace PrimeRows

variable {n L M q : ℕ}

private theorem low_row_bound {p : ℕ} (hw : Wieferich p) (hn : ¬p ∣ n) :
    364*(row (L/64) p n q).card ≤ L/64+364 := by
  obtain ⟨c,hc⟩ := row_unit (H:=L/64) (q:=q) hw.1 hw.2.1 hn
  have h := hitClass_interval (squareOrder_pos hw.1 hw.2.1) (L/64) c
  have h1 : (364:ℚ) ≤ squareOrder p := by exact_mod_cast wieferich_order_lower hw
  have h2 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h1)
    (Nat.cast_nonneg (α:=ℚ) (L/64))
  have h3 : ((row (L/64) p n q).card:ℚ) ≤ (hitClass (L/64) p c).card :=
    by exact_mod_cast card_le_card hc
  have h4 : 364*((row (L/64) p n q).card:ℚ) ≤ (↑(L/64:ℕ):ℚ)+364 := by
    linarith only [h,h2,h3]
  exact_mod_cast h4

theorem DenseLow.witnesses (h : DenseLow n L M q) :
    ∃ P : Finset ℕ, 35 ≤ P.card ∧
      ShiftMatching n M ((range (L/64)).image fun i => pairShift (i,i+q)) P ∧
      ∀ p ∈ P, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L ∧ ¬p ∣ n := by
  obtain ⟨T,hT,hc,hs⟩ := h
  have ex (i) (ih : i ∈ T) := (hs i ih).2.2
  choose! f hw hl ht hn hd using ex
  let P := T.image f
  have inv (p) (ph : p ∈ P) : ∃ i ∈ T, f i = p := mem_image.mp ph
  choose! g hg he using inv
  have hp (p) (ph : p ∈ P) :
      Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L ∧ ¬p ∣ n := by
    obtain ⟨i,ih,rfl⟩ := mem_image.mp ph
    exact ⟨hw i ih,hl i ih,ht i ih,hn i ih⟩
  refine ⟨P,?_,⟨fun p ph => ⟨(hp p ph).1.1,(hp p ph).1.2.1⟩,
    fun p => pairShift (g p,g p+q),?_,?_⟩,hp⟩
  · have hi : T ⊆ P.biUnion (fun p => row (L/64) p n q) := by
      intro i ih
      refine mem_biUnion.mpr ⟨f i,mem_image_of_mem f ih,mem_filter.mpr ⟨hT ih,?_⟩⟩
      rw [row_shift]
      exact (Nat.modEq_iff_dvd' (hs i ih).1.le).mpr (hd i ih)
    have hb : 364*T.card ≤ P.card*(L/64+364) := by
      refine (Nat.mul_le_mul_left _ ((card_le_card hi).trans card_biUnion_le)).trans ?_
      rw [Finset.mul_sum,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun p ph => low_row_bound (hp p ph).1 (hp p ph).2.2.2
    exact lt_of_not_ge fun h => hc.not_ge (hb.trans (Nat.mul_le_mul_right _ h))
  · intro p ph r rh heq
    dsimp only at heq
    rw [← row_shift,← row_shift] at heq
    have h1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 1+2^q) heq
    have h2 := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective h1
    exact (he p ph).symm.trans ((congrArg f (Nat.add_right_cancel h2)).trans (he r rh))
  intro p ph
  have hv := hd _ (hg p ph)
  rw [he p ph] at hv
  exact ⟨mem_image_of_mem _ (hT (hg p ph)),hv,(hs _ (hg p ph)).2.1⟩

theorem DenseRows.witnesses (h : DenseRows n L M) :
    ∃ Q : Finset ℕ, L ≤ 8*L.log2*Q.card ∧ ∀ q ∈ Q, PrimeGap L q ∧
      ∃ P : Finset ℕ, 35 ≤ P.card ∧
        ShiftMatching n M ((range (L/64)).image fun i => pairShift (i,i+q)) P ∧
        ∀ p ∈ P, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L ∧ ¬p ∣ n := by
  obtain ⟨Q,hQ,hq⟩ := h
  exact ⟨Q,hQ,fun q qh => ⟨(hq q qh).1,(hq q qh).2.witnesses⟩⟩

#print axioms Erdos11.PrimeRows.DenseLow.witnesses
#print axioms Erdos11.PrimeRows.DenseRows.witnesses
end PrimeRows
end Erdos11
end

@[expose] public section

open Finset
open scoped Classical
namespace Erdos11.PrimeRows

variable {p n L D j t M : ℕ} {Q P : Finset ℕ} {S : Finset (ℕ × ℕ)}

private theorem padded_square {U K J a b m : ℕ} (hm : 0 < m)
    (hu : m*U ≤ a*L) (hk : K ≤ b*J) (hc : a^2*b ≤ 12*m^2) :
    U^2 * K ≤ 12*L^2*J := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hm 2)
  calc
    _ = (m*U)^2*K := by ring
    _ ≤ (a*L)^2*(b*J) := Nat.mul_le_mul (Nat.pow_le_pow_left hu _) hk
    _ = (a^2*b)*(L^2*J) := by ring
    _ ≤ (12*m^2)*(L^2*J) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

private theorem padded_period (ht : 0 < t) (h1 : t ≤ 2*L) (h2 : L < t^2)
    (hj : t < 8^(j+1)) :
    ∃ U : ℕ, L ≤ U ∧ t ∣ U ∧ U^2 * L.log2 ≤ 12*L^2*(j+1) := by
  let U := (L/t+1)*t
  have hu : L ≤ U := (Nat.lt_mul_div_succ L ht).le.trans_eq (mul_comm _ _)
  have hv : U ≤ L+t := by
    unfold U
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hw : U ≤ 2*L := by
    by_cases htL : t ≤ L
    · omega
    simpa only [U,Nat.div_eq_of_lt (lt_of_not_ge htL),zero_add,one_mul] using h1
  have hl : L ≠ 0 := by omega
  have hlog {k} (h : L < 2^k) : L.log2 < k :=
    lt_of_not_ge fun hh => h.not_ge ((Nat.le_log2 hl).mp hh)
  rw [show (8:ℕ) = 2^3 by decide,← pow_mul] at hj
  refine ⟨U,hu,dvd_mul_left ..,?_⟩
  by_cases ha : L ≤ 2*t
  · have hh := hlog (k:=3*(j+1)+1) (by rw [pow_succ']; omega)
    exact padded_square (m:=1) (a:=2) (b:=3) (by decide) (by omega) (by omega) (by decide)
  by_cases hb : L ≤ 4*t
  · have hh := hlog (k:=2+3*(j+1)) (by rw [pow_add]; omega)
    exact padded_square (m:=2) (a:=3) (b:=4) (by decide) (by omega) (by omega) (by decide)
  have hh := hlog (h2.trans_le ((Nat.pow_le_pow_left hj.le 2).trans_eq (pow_mul _ _ _).symm))
  exact padded_square (m:=4) (a:=5) (b:=6) (by decide) (by omega) (by omega) (by decide)

private theorem position_small (hL : 36864 ≤ L) (hn : Odd n) (hw : Wieferich p)
    (hu : ¬p ∣ n) (ht : (squareOrder p)^2 ≤ L)
    (hs : ∀ z ∈ S, PrimeIndex L z ∧ pairShift z ≡ n [MOD p^2]) :
    S.card * L.log2 * 16^orderBand p ≤ 18*L^2*(orderBand p+1) := by
  let gap (z : ℕ × ℕ) := z.2-z.1
  let Q := S.image gap
  have hQ (q) (qh : q ∈ Q) : q.Prime ∧ L < 64*q ∧ q ≤ L := by
    obtain ⟨z,zh,rfl⟩ := mem_image.mp qh
    obtain ⟨i,q,_,⟨h1,h2,h3⟩,rfl⟩ := (hs z zh).1
    simpa only [gap,Nat.add_sub_cancel_left] using
      (show q.Prime ∧ L < 64*q ∧ q ≤ L from ⟨h1,h2,by omega⟩)
  have hh : S.card ≤ (Q.sigma (row (L/64) p n)).card := by
    apply card_le_card_of_injOn (fun z => ⟨gap z,z.1⟩)
    · intro z zh
      refine mem_sigma.mpr ⟨mem_image_of_mem gap zh,?_⟩
      obtain ⟨⟨i,q,hi,_,rfl⟩,he⟩ := hs z zh
      simpa only [gap,Nat.add_sub_cancel_left,row,mem_filter,mem_range,row_shift] using And.intro hi he
    intro a ah b bh he
    obtain ⟨i,q,_,_,rfl⟩ := (hs a ah).1
    obtain ⟨k,v,_,_,rfl⟩ := (hs b bh).1
    have h1 : i = k := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    have h2 : q = v := by simpa only [gap,Nat.add_sub_cancel_left] using congrArg Sigma.fst he
    rw [h1,h2]
  rw [card_sigma] at hh
  have ha := prime_rows_mass hL hn hw.1 hw.2.1 ht hQ
  have hb := primitiveMass_band hn hw hu
  have h : (S.card:ℚ) * L.log2 * 16^orderBand p ≤ 18*(L:ℚ)^2*((orderBand p:ℚ)+1) := by
    calc
      _ ≤ (2*(L:ℚ)^2*primitiveMass n p)*16^orderBand p :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
          (Nat.cast_nonneg _)).trans ha) (by positivity)
      _ = 2*(L:ℚ)^2*(primitiveMass n p*16^orderBand p) := by ring
      _ ≤ 2*(L:ℚ)^2*(9*((orderBand p:ℚ)+1)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  exact_mod_cast h

private theorem ordered_count (hn : Odd n) (ho : Odd p) {U : ℕ} (hu : L ≤ U)
    (hs : ∀ z ∈ S, PrimeIndex L z ∧ pairShift z ≡ n [MOD p^2]) :
    2*S.card ≤ (pairHits U p (pairTarget n p)).card := by
  have hlo (z) (zh : z ∈ S) : z.1 < z.2 := (mem_filter.mp (prime_index_mem (hs z zh).1).1).2
  have hsub : S ⊆ pairHits U p (pairTarget n p) := by
    intro z zh
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp (prime_index_mem (hs z zh).1).1).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨range_mono hu hi,range_mono hu hj⟩,?_⟩
    have h2 : Odd (p^2) := ho.pow
    apply Nat.ModEq.cancel_left_of_coprime h2.coprime_two_right
    rw [pairTarget,Nat.mul_div_cancel' (hn.add_odd h2).two_dvd,mul_add,← pow_succ',← pow_succ']
    exact Nat.modEq_add_modulus_iff.mpr (hs z zh).2
  have hsub' : S.image Prod.swap ⊆ pairHits U p (pairTarget n p) := by
    intro z zh
    obtain ⟨u,uh,rfl⟩ := mem_image.mp zh
    obtain ⟨hv,he⟩ := mem_filter.mp (hsub uh)
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,by rw [add_comm]; exact he⟩
  have hd : Disjoint S (S.image Prod.swap) := by
    apply disjoint_left.mpr
    intro z zh hs'
    obtain ⟨u,uh,rfl⟩ := mem_image.mp hs'
    exact (hlo u uh).not_gt (hlo _ zh)
  have h := card_le_card (union_subset hsub hsub')
  rwa [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,← two_mul] at h

theorem prime_position_band (hL : 36864 ≤ L) (hn : Odd n) (hw : Wieferich p)
    (hu : ¬p ∣ n) (htL : squareOrder p ≤ 2*L)
    (hs : ∀ z ∈ S, PrimeIndex L z ∧ pairShift z ≡ n [MOD p^2]) :
    S.card * L.log2 * 16^orderBand p ≤ 18*L^2*(orderBand p+1) := by
  by_cases hh : (squareOrder p)^2 ≤ L
  · exact position_small hL hn hw hu hh hs
  have ht := squareOrder_pos hw.1 hw.2.1
  obtain ⟨h1,h2⟩ := orderBand_bounds ht
  obtain ⟨U,hU,hd,hc⟩ := padded_period ht htL (lt_of_not_ge hh) h2
  let x := 2^orderBand p
  have hx : 0 < x := Nat.two_pow_pos _
  have hxt : x^3 ≤ squareOrder p := by
    rw [show x = 2^orderBand p by rfl,pow_right_comm]
    exact h1
  have hr : ¬ pairTarget n p ≡ 0 [MOD p^2] := fun h =>
    pairTarget_unit hn hw.2.1 hu ((dvd_pow_self p (by decide : 2 ≠ 0)).trans
      (Nat.modEq_zero_iff_dvd.mp h))
  have h := pairHits_stepanov hw hr hd hx hxt
  have hpow : x^4 = 16^orderBand p := by unfold x; rw [pow_right_comm]; rfl
  have hb : 2*S.card*16^orderBand p ≤ 3*U^2 := by
    rw [← hpow]
    apply Nat.le_of_mul_le_mul_right _ hx
    calc
      _ = 2*S.card*(x^2*x^3) := by ring
      _ ≤ (pairHits U p (pairTarget n p)).card*(x^2*squareOrder p) :=
        Nat.mul_le_mul (ordered_count hn hw.2.1 hU hs) (Nat.mul_le_mul_left _ hxt)
      _ ≤ (3*x-1)*U^2 := h
      _ ≤ 3*x*U^2 := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2*S.card*16^orderBand p*L.log2 := by ring
    _ ≤ 3*U^2*L.log2 := Nat.mul_le_mul_right _ hb
    _ = 3*(U^2*L.log2) := by ring
    _ ≤ 3*(12*L^2*(orderBand p+1)) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

#print axioms Erdos11.PrimeRows.prime_position_band

def ManyLow (n L M D : ℕ) : Prop :=
  ∃ j : ℕ, ∃ V : Finset ℕ, ShiftMatching n M (primeShifts L) V ∧
    16^j < 18*D*(j+1)^2*(j+2)*V.card ∧ ∀ p ∈ V,
      Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L ∧ ¬p ∣ n ∧
        8^j ≤ squareOrder p ∧ squareOrder p < 8^(j+1)

theorem low_aggregate (hL : 36864 ≤ L) (hn : Odd n)
    (hc : L^2 ≤ D*L.log2*S.card)
    (hs : ∀ z ∈ S, PrimeIndex L z ∧ LowHit n L M z) : ManyLow n L M D := by
  have hs' (s) (sh : s ∈ S.image pairShift) :
      ∃ p : ℕ, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L ∧ ¬p ∣ n ∧ p^2 ∣ n-s := by
    obtain ⟨z,zh,rfl⟩ := mem_image.mp sh
    exact (hs z zh).2.2.2
  choose! f hw hl ht hu hd using hs'
  let b (z) := f (pairShift z)
  let P := S.image b
  have inv (p) (ph : p ∈ P) : ∃ z ∈ S, b z = p := mem_image.mp ph
  choose! g hg he using inv
  have hp (p) (ph : p ∈ P) : Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*L ∧ ¬p ∣ n ∧
      p^2 ∣ n-pairShift (g p) := by
    have hh := mem_image_of_mem pairShift (hg p ph)
    have h1 : f (pairShift (g p)) = p := he p ph
    have h2 := And.intro (hw _ hh) (And.intro (hl _ hh)
      (And.intro (ht _ hh) (And.intro (hu _ hh) (hd _ hh))))
    rwa [h1] at h2
  have hm : ShiftMatching n M (primeShifts L) P := by
    refine ⟨fun p ph => ⟨(hp _ ph).1.1,(hp _ ph).1.2.1⟩,
      fun p => pairShift (g p),?_,fun p ph => ?_⟩
    · intro p ph q qh h
      exact (he p ph).symm.trans ((congrArg f h).trans (he q qh))
    obtain ⟨hz,_,hsc,_⟩ := hs _ (hg _ ph)
    exact ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨(prime_index_mem hz).1,hz⟩,rfl⟩,
      (hp _ ph).2.2.2.2,hsc⟩
  let A (p) := S.filter fun z => b z = p
  have ha (p) (ph : p ∈ P) : (A p).card * L.log2 * 16^orderBand p ≤
      18*L^2*(orderBand p+1) := by
    obtain ⟨hw',_,ht',hu',_⟩ := hp p ph
    refine prime_position_band hL hn hw' hu' ht' ?_
    intro z zh
    obtain ⟨zh,he⟩ := mem_filter.mp zh
    obtain ⟨hz,hlt,_⟩ := hs _ zh
    rw [← he]
    exact ⟨hz,(Nat.modEq_iff_dvd' hlt.le).mpr (hd _ (mem_image_of_mem pairShift zh))⟩
  let w (p) := ((A p).card:ℚ)*L.log2/(2*(L:ℚ)^2)
  have h0 : 0 < L := by omega
  have hb (p) (ph : p ∈ P) : w p * 16^orderBand p ≤ 9*((orderBand p:ℚ)+1) := by
    have h : ((A p).card:ℚ) * L.log2 * 16^orderBand p ≤
        18*(L:ℚ)^2*((orderBand p:ℚ)+1) := by exact_mod_cast ha p ph
    unfold w
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  have hsum : (∑ p ∈ P, (A p).card) = S.card := by
    have h := sum_card_fiberwise_eq_card_filter S P b
    rwa [filter_true_of_mem (fun _ zh => mem_image_of_mem b zh)] at h
  have hmass : 1 ≤ ((2*D:ℕ):ℚ)*(∑ p ∈ P, w p) := by
    unfold w
    rw [← sum_div,← sum_mul,← Nat.cast_sum,hsum,← mul_div_assoc,
      le_div_iff₀ (by positivity),one_mul]
    have h : (L:ℚ)^2 ≤ D*(L.log2:ℚ)*S.card := by exact_mod_cast hc
    push_cast
    linarith only [h]
  obtain ⟨j,V,hv,hb',hcard⟩ := weighted_band_concentration w
    (fun p ph => squareOrder_pos (hp p ph).1.1 (hp p ph).1.2.1) hb hmass
  refine ⟨j,V,hm.mono hv,hcard.trans_le (le_of_eq (by ring)),?_⟩
  intro p ph
  obtain ⟨hw',hl',ht',hu',_⟩ := hp p (hv ph)
  exact ⟨hw',hl',ht',hu',hb' p ph⟩

theorem DenseRows.manyLow (h : DenseRows n L M) (hL : 36864 ≤ L) (hn : Odd n) :
    ManyLow n L M 8192 :=
  low_aggregate hL hn h.positions (fun _ zh => (mem_filter.mp zh).2)

open Filter

theorem prime_gap_concentration (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let L := n.log2-2
      let M := L^2*L.log2^a
      (DenseRows n L M ∧ ManyLow n L M 8192) ∨ ManyHeavy n L M := by
  filter_upwards [prime_gap_alternative a, eventually_ge_atTop (2^36866 : ℕ)]
    with n h hn ho hf L M
  refine (h ho hf).imp_left fun hd => ⟨hd,hd.manyLow ?_ ho⟩
  have hpos := (Nat.two_pow_pos _).trans_le hn
  have hlog := (Nat.le_log2 hpos.ne').mpr hn
  unfold L
  omega

#print axioms Erdos11.PrimeRows.low_aggregate
#print axioms Erdos11.PrimeRows.prime_gap_concentration

end Erdos11.PrimeRows
end
#print axioms Erdos11.PrimeRows.high_pair_log_cost
#print axioms Erdos11.PrimeRows.prime_index_mem
#print axioms Erdos11.PrimeRows.mem_indexedRows
#print axioms Erdos11.PrimeRows.card_indexedRows
#print axioms Erdos11.PrimeRows.row_total
#print axioms Erdos11.PrimeRows.DenseRows.manyLow
