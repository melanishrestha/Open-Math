module

public import Sift
public import LiftSlope

@[expose] public section
open Finset Filter
namespace Erdos11

private theorem hit_prime_product {P : Finset ℕ} {T : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ T) : (∏ p ∈ P, p) ≤ 2^(4*T) := by
  by_cases ht : T = 0
  · have he : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
      (hp p h).1.pos.not_ge ((hp p h).2.trans_eq ht)
    simp [he,ht]
  have h := dyadic_product (T.log2+1) P (fun p h =>
    ⟨(hp p h).1, (hp p h).2.trans Nat.lt_log2_self.le⟩)
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul] at h
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [pow_succ]
  have := Nat.log2_self_le ht
  omega

private theorem hit_card {P : Finset ℕ} {k n u v : ℕ}
    (hp : OddPrimes P) (hb : ∀ p ∈ P, 2^k ≤ p)
    (hn : 0 < n) (hu : n ≤ 2^u) (h : ∀ p ∈ P, p ∣ n ∨ p ≤ v) :
    k * P.card ≤ u + 4*v := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ P, (2:ℕ)^k := by rw [pow_mul, prod_const]
    _ ≤ ∏ p ∈ P, p := prod_le_prod hb
    _ ≤ 2^(u + 4*v) := by
      rw [← prod_filter_mul_prod_filter_not P (fun p => p ∣ n), pow_add]
      apply Nat.mul_le_mul
      · refine le_trans (Nat.le_of_dvd hn ?_) hu
        exact prod_primes_dvd _ (fun p h => (hp p (mem_filter.mp h).1).1.prime)
          (fun _ h => (mem_filter.mp h).2)
      apply hit_prime_product
      intro p ph
      obtain ⟨ph',hd⟩ := mem_filter.mp ph
      exact ⟨(hp p ph').1,(h p ph').resolve_left hd⟩

private theorem hit_order_product (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2^(d^2) ∧
      ∀ p : ℕ, p.Prime → Odd p → orderOf (2 : ZMod p) ≤ d → p ∣ N := by
  refine ⟨∏ i ∈ Icc 1 d, (2^i - 1), ?_, ?_, ?_⟩
  · refine prod_pos (fun i h => Nat.sub_pos_of_lt ?_)
    exact Nat.one_lt_pow (Nat.ne_of_gt (mem_Icc.mp h).1) (by decide)
  · calc
      _ ≤ ∏ _i ∈ Icc 1 d, (2:ℕ)^d := prod_le_prod (fun i h =>
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp h).2))
      _ = _ := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, pow_two]
  intro p hp ho hd
  have hpos := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  exact ((order_dvd_mersenne p _).mp (dvd_refl _)).trans
    (dvd_prod_of_mem (fun i => 2^i - 1) (mem_Icc.mpr ⟨hpos,hd⟩))

theorem prime_order_cost {P : Finset ℕ} {k D U : ℕ}
    (hp : OddPrimes P) (hb : ∀ p ∈ P, 2^k ≤ p)
    (hc : ∀ p ∈ P, orderOf (2 : ZMod p) ≤ D ∨ p ≤ U) :
    k*P.card ≤ D^2 + 4*U := by
  obtain ⟨N,hN,hu,hd⟩ := hit_order_product D
  exact hit_card hp hb hN hu (fun p ph =>
    (hc p ph).imp_left (hd p (hp p ph).1 (hp p ph).2))

#print axioms Erdos11.prime_order_cost

private theorem weak_square_sum {P : Finset ℕ} {k B C M : ℕ} {f : ℕ → ℕ}
    (hB : 1 ≤ B) (hmax : ∀ p ∈ P, f p ≤ M)
    (h : ∀ s : ℕ, 0 < s → k * (P.filter fun p => B*s < f p).card * s^2 ≤ C) :
    k * (∑ p ∈ P, f p) ≤ k * P.card * B + 2*C*B := by
  let E (s : ℕ) := ∑ p ∈ P, (f p - B*s)
  have tail (r s : ℕ) (hs : 0 < s) (hr : M ≤ r+s) : k * E s * s ≤ 2*C*B := by
    induction r generalizing s with
    | zero =>
      have he : E s = 0 := by
        refine sum_eq_zero (fun p hp => Nat.sub_eq_zero_of_le ?_)
        rw [zero_add] at hr
        exact ((hmax p hp).trans hr).trans (Nat.le_mul_of_pos_left _ hB)
      simp [he]
    | succ r ih =>
      have hrec := ih (2*s) (by omega) (by omega)
      let Q := P.filter (fun p => B*s < f p)
      have hq : Q.card * (B*s) = ∑ p ∈ P, if B*s < f p then B*s else 0 := by
        rw [← sum_filter, sum_const, smul_eq_mul]
      have he : E s ≤ Q.card * (B*s) + E (2*s) := by
        unfold E
        rw [hq, ← sum_add_distrib]
        apply sum_le_sum
        intro p _
        rw [show B*(2*s) = B*s + B*s by ring]
        split <;> omega
      calc
        _ ≤ k * (Q.card * (B*s) + E (2*s)) * s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
        _ = k * Q.card * s^2 * B + k * E (2*s) * s := by ring
        _ ≤ C*B + k * E (2*s) * s := Nat.add_le_add_right (Nat.mul_le_mul_right _ (h s hs)) _
        _ ≤ 2*C*B := by linarith only [hrec]
  have he := tail M 1 (by decide) (by omega)
  rw [mul_one] at he
  have hl : ∑ p ∈ P, f p ≤ P.card * B + E 1 := by
    unfold E
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by rw [mul_one]; omega
  refine (Nat.mul_le_mul_left k hl).trans ?_
  rw [mul_add, ← mul_assoc]
  exact Nat.add_le_add_left he _

private theorem hit_tail {P : Finset ℕ} {m k s : ℕ}
    (hp : OddPrimes P) (hb : ∀ p ∈ P, 2^k ≤ p) (hs : 0 < s)
    (h : ∀ p ∈ P, p*s^2 ≤ 8*m^4 ∨ orderOf (2 : ZMod p)*s^2 ≤ m^2) :
    k * P.card * s^2 ≤ 33*m^4 := by
  have hsp : 0 < s^2 := by positivity
  have hc : k * P.card ≤ (m^2/s^2)^2 + 4*(8*m^4/s^2) := by
    refine prime_order_cost hp hb (fun p ph => ?_)
    rcases h p ph with hl|hr
    · exact .inr ((Nat.le_div_iff_mul_le hsp).mpr hl)
    exact .inl ((Nat.le_div_iff_mul_le hsp).mpr hr)
  calc
    _ ≤ ((m^2/s^2)^2 + 4*(8*m^4/s^2))*s^2 := Nat.mul_le_mul_right _ hc
    _ = (m^2/s^2)*(m^2/s^2*s^2) + 4*(8*m^4/s^2*s^2) := by ring
    _ ≤ m^2*m^2 + 4*(8*m^4) := Nat.add_le_add
      (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_mul_le_self _ _))
      (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ = _ := by ring

theorem hit_cost {m k n A : ℕ} (hm : 0 < m) (hk : 2^k ≤ m) (hn : 0 < n)
    (hu : n ≤ 2^(64*m^3)) (hA : 1 ≤ A) (P : Finset ℕ) (hp : OddPrimes P)
    (ht : ∀ p ∈ P, m^3 < squareOrder p) (f : ℕ → ℕ) (hmax : ∀ p ∈ P, f p ≤ m^3)
    (hr : ∀ p ∈ P, ∀ s : ℕ, 0 < s → A*m^2*s < f p →
      p ∣ n ∨ p ≤ 8*m^3 ∨ p*s^2 ≤ 8*m^4 ∨ orderOf (2 : ZMod p)*s^2 ≤ m^2) :
    k * (∑ p ∈ P, f p) ≤
      k * (P.filter fun p => ¬p ∣ n ∧ 8*m^3 < p).card * A * m^2 + 162*A*m^6 := by
  have hb (p : ℕ) (ph : p ∈ P) : 2^k ≤ p := by
    refine hk.trans (le_of_not_gt ?_)
    intro h
    obtain ⟨hpr,ho⟩ := hp p ph
    apply (ht p ph).not_ge
    calc
      _ ≤ p*(p-1) := Nat.le_of_dvd (Nat.mul_pos hpr.pos (Nat.sub_pos_of_lt hpr.one_lt))
        (squareOrder_dvd hpr ho)
      _ ≤ m*m := Nat.mul_le_mul h.le ((Nat.sub_le _ _).trans h.le)
      _ = m^2 := (pow_two _).symm
      _ ≤ m^3 := Nat.pow_le_pow_right hm (by decide)
  let Q := P.filter (fun p => ¬p ∣ n ∧ 8*m^3 < p)
  let R := P.filter (fun p => ¬(¬p ∣ n ∧ 8*m^3 < p))
  have hc : k * R.card ≤ 64*m^3 + 4*(8*m^3) := by
    refine hit_card (fun p h => hp p (mem_filter.mp h).1)
      (fun p h => hb p (mem_filter.mp h).1) hn hu (fun p h => ?_)
    by_cases hd : p ∣ n
    · exact .inl hd
    exact .inr (le_of_not_gt fun hh => (mem_filter.mp h).2 ⟨hd,hh⟩)
  have hR : k * (∑ p ∈ R, f p) ≤ 96*m^6 := by
    calc
      _ ≤ k * (∑ _p ∈ R, m^3) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun p h => hmax p (mem_filter.mp h).1)
      _ = k * R.card * m^3 := by rw [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ (64*m^3 + 4*(8*m^3))*m^3 := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have hQ : k * (∑ p ∈ Q, f p) ≤ k * Q.card * (A*m^2) + 2*(33*m^4)*(A*m^2) := by
    refine weak_square_sum (Nat.mul_pos hA (Nat.pow_pos hm))
      (fun p h => hmax p (mem_filter.mp h).1) ?_
    intro s hs
    apply hit_tail (k := k) (m := m) _ _ hs
    · intro p ph
      obtain ⟨hq,hf⟩ := mem_filter.mp ph
      obtain ⟨h,hn',hl⟩ := mem_filter.mp hq
      exact ((hr p h s hs hf).resolve_left hn').resolve_left hl.not_ge
    · exact fun p h => hp p (mem_filter.mp (mem_filter.mp h).1).1
    exact fun p h => hb p (mem_filter.mp (mem_filter.mp h).1).1
  rw [← sum_filter_add_sum_filter_not P (fun p => ¬p ∣ n ∧ 8*m^3 < p), mul_add]
  refine (Nat.add_le_add hQ hR).trans ?_
  change k * Q.card * (A*m^2) + 2*(33*m^4)*(A*m^2) + 96*m^6 ≤ k * Q.card * A * m^2 + _
  have hh := Nat.mul_le_mul_right (96*m^6) hA
  linarith only [hh]

noncomputable def largeBlockers (P : Finset ℕ) (n m u v : ℕ) : Finset ℕ :=
  P.filter fun p => ¬ p ∣ n ∧ 8*m^3 < p ∧ u*m^4 < p ∧ v*m^2 < orderOf (2 : ZMod p)

private theorem largeBlockers_loss {m k n u v : ℕ} (hm : 0 < m) (hk : 2^k ≤ m)
    {P : Finset ℕ} (hp : OddPrimes P) :
    k * (P.filter fun p => ¬p ∣ n ∧ 8*m^3 < p).card ≤
      k * (largeBlockers P n m u v).card + (v^2 + 4*u)*m^4 := by
  let Q := P.filter fun p => ¬p ∣ n ∧ 8*m^3 < p
  let R := largeBlockers P n m u v
  have hR : R ⊆ Q := by
    intro p h
    obtain ⟨hp,h1,h2,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hp,h1,h2⟩
  have hh : k * (Q \ R).card ≤ (v*m^2)^2 + 4*(u*m^4) := by
    apply prime_order_cost (fun p h => hp p (mem_filter.mp (Finset.mem_sdiff.mp h).1).1) _
    · intro p ph
      obtain ⟨hq,hne⟩ := Finset.mem_sdiff.mp ph
      obtain ⟨h,h1,h2⟩ := mem_filter.mp hq
      by_cases h3 : u*m^4 < p
      · exact .inl (le_of_not_gt fun h4 =>
          hne (mem_filter.mpr ⟨h,h1,h2,h3,h4⟩))
      exact .inr (le_of_not_gt h3)

    · intro p ph
      have h := (mem_filter.mp (Finset.mem_sdiff.mp ph).1).2.2
      have hh : m ≤ m^3 := by simpa using (Nat.pow_le_pow_right hm (by decide : 1 ≤ 3))
      omega
  change k * Q.card ≤ k * R.card + _
  rw [show Q.card = (Q \ R).card + R.card from (card_sdiff_add_card_eq_card hR).symm,
    mul_add,add_comm]
  exact Nat.add_le_add_left (hh.trans_eq (by ring)) _

theorem pairHits_high_order_full {p m r s : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : ¬ p ∣ r) (hm : 0 < m) (hs : 0 < s)
    (ht : m^3 ≤ squareOrder p) (hp' : 8*m^3 < p) (hsp : 8*m^4 ≤ p*s^2)
    (hsd : m^2 ≤ orderOf (2 : ZMod p)*s^2) :
    (pairHits (m^3) p r).card ≤ 26*m^2*s := by
  by_cases h : 2*m^3 < squareOrder p
  · exact pairHits_high_order hp ho hr hm hs h hp' hsp hsd
  have hw : Wieferich p := by
    by_contra hn
    have h1 := Nat.le_of_dvd (squareOrder_pos hp ho) (ordinary_order_dvd hp ho hn)
    have h2 := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
    have := (Nat.le_mul_of_pos_right p h2).trans h1
    omega
  have sub : pairHits (m^3) p r ⊆ pairHits (squareOrder p) p r :=
    filter_subset_filter _ (product_subset_product (range_mono ht) (range_mono ht))
  have h0 : ¬r ≡ 0 [MOD p^2] := fun e =>
    hr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (Nat.modEq_zero_iff_dvd.mp e))
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ ≤ (pairHits (squareOrder p) p r).card^3 := Nat.pow_le_pow_left (card_le_card sub) _
    _ ≤ 1000*(squareOrder p)^2 := wieferich_pairHits_cube hw h0
    _ ≤ 1000*(2*m^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_gt h) _)
    _ = 4000*m^6 := by ring
    _ ≤ 26^3*m^6 := Nat.mul_le_mul_right _ (by decide)
    _ = (26*m^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hs) _

#print axioms Erdos11.pairHits_high_order_full

theorem pair_blocker_estimate {P : Finset ℕ} {n m k b B u v : ℕ}
    (hm : 0 < m) (hk : 2^k ≤ m) (ho : Odd n)
    (hu : n ≤ 2^(64*m^3)) (hB : m^3 ≤ B) (hp : PairBlockers n (m^3) b B P) :
    k*(∑ p ∈ P, (pairHits (m^3) p (pairTarget n p)).card) ≤
      k*(largeBlockers P n m u v).card*26*m^2 + (162+v^2+4*u)*26*m^6 := by
  let f := fun p => (pairHits (m^3) p (pairTarget n p)).card
  have ht (p : ℕ) (ph : p ∈ P) := hB.trans_lt (hp.order p ph)
  have hn : 0 < n := by have := Nat.odd_iff.mp ho;omega
  have hmax (p : ℕ) (ph : p ∈ P) : f p ≤ m^3 :=
    pairHits_short_linear (hp.1 p ph).1 (hp.1 p ph).2 (ht p ph).le _
  have hh : k * (∑ p ∈ P, f p) ≤
      k * (P.filter fun p => ¬p ∣ n ∧ 8*m^3 < p).card * 26 * m^2 + 162*26*m^6 := by
    apply hit_cost hm hk hn hu (by decide) P hp.1 ht f hmax
    intro p ph s hs ha
    by_contra! h
    obtain ⟨hp',hodd⟩ := hp.1 p ph
    exact ha.not_ge (pairHits_high_order_full hp' hodd (pairTarget_unit ho hodd h.1) hm hs
      (ht p ph).le h.2.1 h.2.2.1.le h.2.2.2.le)

  refine hh.trans ?_
  have h := largeBlockers_loss (n:=n) (u:=u) (v:=v) hm hk hp.1
  linarith only [Nat.mul_le_mul_right (26*m^2) h]

#print axioms Erdos11.pair_blocker_estimate

def PairWitnesses (n m b B u v : ℕ) (P : Finset ℕ) : Prop :=
  PairBlockers n (m^3) b B P ∧
    ∀ p ∈ P, ¬ p ∣ n ∧ 8*m^3 < p ∧ u*m^4 < p ∧ v*m^2 < orderOf (2 : ZMod p)

theorem PairBlockers.select {m n b B : ℕ} {P : Finset ℕ}
    (hp : PairBlockers n (m^3) b B P) (u v : ℕ) :
    PairWitnesses n m b B u v (largeBlockers P n m u v) :=
  ⟨hp.mono (filter_subset ..),fun _ h => (mem_filter.mp h).2⟩

theorem many_pair_witnesses_sift {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ B u v : ℕ, m^3 ≤ B →
      (↑((162+v^2+4*u)*26:ℕ):ℚ) ≤ ε/2 * m.log2 →
      ∀ n : ℕ, Odd n → 2^(m^3) ≤ n → n ≤ 2^(64*m^3) → ¬Two n →
        ∃ P, PairWitnesses n m b B u v P ∧
          ((siftPairs n (m^3) B).card:ℚ) ≤ 26*P.card*(m:ℚ)^2 + ε*(m:ℚ)^6 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (pair_window_blockers (by positivity : 0 < ε/2) b)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop N] with m hm hm'
  have hm0 : 0 < m := by omega
  have hk : 0 < m.log2 := (Nat.le_log2 hm0.ne').mpr hm
  intro B u v hB hD n ho hn hu hno
  obtain ⟨P,hp,hcard⟩ := hN (m^3) (hm'.trans (Nat.le_self_pow (by decide) _)) B n ho hn hno
  let W := largeBlockers P n m u v
  let D := (162+v^2+4*u)*26
  let T := ∑ p ∈ P, (pairHits (m^3) p (pairTarget n p)).card
  have hc : (m.log2:ℚ)*T ≤ m.log2*W.card*26*(m:ℚ)^2 + (D:ℚ)*(m:ℚ)^6 := by
    exact_mod_cast pair_blocker_estimate (u:=u) (v:=v) hm0 (Nat.log2_self_le hm0.ne') ho hu hB hp
  change (D:ℚ) ≤ _ at hD
  change _ ≤ (T:ℚ) + _ at hcard
  rw [Nat.cast_pow,Nat.cast_pow] at hcard
  have h₁ := mul_le_mul_of_nonneg_right hD (by positivity : (0:ℚ) ≤ (m:ℚ)^6)
  have h₂ := mul_le_mul_of_nonneg_left hcard (by positivity : (0:ℚ) ≤ m.log2)
  refine ⟨W,hp.select u v,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < m.log2)
  linarith only [h₁,h₂,hc]

theorem UniformGap.pair {d ε : ℚ} (g : UniformGap d) (hd : 0 < d) (he : 0 < ε)
    (b C : ℕ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ u v : ℕ,
      (↑((162+v^2+4*u)*26:ℕ):ℚ) ≤ ε/4 * m.log2 →
      ∀ n : ℕ, Odd n → 2^(m^3) ≤ n → n ≤ 2^(64*m^3) → ¬Two n →
        ∃ P, PairWitnesses n m b (C*m^3) u v P ∧ (m:ℚ)^4*(d-ε) ≤ 26*P.card := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨l,hl⟩ := eventually_atTop.mp (g.windows hd he' C)
  filter_upwards [many_pair_witnesses_sift he' b,eventually_ge_atTop l,
    eventually_ge_atTop 1] with m hm hm' hm0
  intro u v hD n ho hn hu hno
  rw [show ε/4 = ε/2/2 by ring] at hD
  obtain ⟨P,hp,hc⟩ := hm _ u v (Nat.le_mul_of_pos_left _ hC) hD n ho hn hu hno
  have hw := (hl (m^3) (hm'.trans (Nat.le_self_pow (by decide) _))).pair_count n
  rw [Nat.cast_pow,Nat.cast_pow] at hw
  refine ⟨P,hp,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (m:ℚ)^2)
  linarith only [hw,hc]

theorem pair_failure_budget {ε : ℚ} (he : 0 < ε) (b C : ℕ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ u v : ℕ,
      (↑((162+v^2+4*u)*26:ℕ):ℚ) ≤ ε/4 * m.log2 →
      ∀ n : ℕ, Odd n → 2^(m^3) ≤ n → n ≤ 2^(64*m^3) → ¬Two n →
        ∃ P, PairWitnesses n m b (C*m^3) u v P ∧
          (667/1000-ε)*(m:ℚ)^6 ≤ ((activeWieferichPairs n (m^3) b (C*m^3)).card:ℚ)
            + 26*P.card*(m:ℚ)^2 := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨l,hl⟩ := eventually_atTop.mp (sift_active_lower he' b C)
  filter_upwards [many_pair_witnesses_sift he' b,eventually_ge_atTop l] with m hm hm'
  intro u v hD n ho hn hu hno
  rw [show ε/4 = ε/2/2 by ring] at hD
  obtain ⟨P,hp,hc⟩ := hm _ u v (Nat.le_mul_of_pos_left _ hC) hD n ho hn hu hno
  have hw := hl (m^3) (hm'.trans (Nat.le_self_pow (by decide) _)) n ho hn
  rw [Nat.cast_pow,Nat.cast_pow] at hw
  exact ⟨P,hp,by linarith only [hw,hc]⟩

#print axioms Erdos11.PairBlockers.select
#print axioms Erdos11.many_pair_witnesses_sift
#print axioms Erdos11.UniformGap.pair
#print axioms Erdos11.pair_failure_budget
#print axioms Erdos11.hit_cost

private theorem row_divisors_le {p : ℕ} (hw : Wieferich p) (n L : ℕ) (S : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ S, z.1 < L ∧ z.2 < L ∧ pairShift z ≡ n [MOD p^2]) :
    (S.card:ℚ) ≤ L*((L:ℚ) * (1/(squareOrder p:ℚ))+1) := by
  have hc := sum_card_fiberwise_eq_card_filter S (range L) Prod.snd
  rw [filter_true_of_mem (by intro z hz; exact mem_range.mpr (hs z hz).2.1)] at hc
  rw [← hc,Nat.cast_sum]
  refine le_trans (b:=∑ _j ∈ range L, ((L:ℚ)*(1/(squareOrder p:ℚ))+1)) ?_ (by rw [sum_const,card_range,nsmul_eq_mul])
  refine sum_le_sum fun j _ => ?_
  obtain ⟨r,hr⟩ := row_class hw.1 hw.2.1 n (2^(j+1))
  refine le_trans (b:=((hitClass L p r).card:ℚ)) ?_
    (hitClass_interval (squareOrder_pos hw.1 hw.2.1) L r)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨hi,_,ha⟩ := hs z hm
    change z.2 = j at he
    subst j
    exact mem_filter.mpr ⟨mem_range.mpr hi,hr z.1 ha⟩
  intro z hz w hw' he
  exact Prod.ext he ((mem_filter.mp hz).2.trans (mem_filter.mp hw').2.symm)

def LowWitnesses (n L b B : ℕ) (W : Finset ℕ) : Prop :=
  ∃ z : ℕ → ℕ × ℕ, Set.InjOn (fun p => pairShift (z p)) W ∧
    ∀ p ∈ W, Wieferich p ∧ squareOrder p ≤ B ∧ z p ∈ activeWieferichPairs n L b B ∧
      p^2 ∣ n-pairShift (z p)

theorem active_weight (n L b B : ℕ) :
    ∃ W, LowWitnesses n L b B W ∧
      (∀ z ∈ activeWieferichPairs n L b B, ∃ p ∈ W, p^2 ∣ n-pairShift z) ∧
      ((activeWieferichPairs n L b B).card:ℚ) ≤
        (L:ℚ)^2 * (∑ p ∈ W, 1/(squareOrder p:ℚ)) + L*(W.card:ℚ) := by
  classical
  let S := activeWieferichPairs n L b B
  have hex (a : ℕ) (ha : a ∈ S.image pairShift) :
      ∃ p, Wieferich p ∧ squareOrder p ≤ B ∧ p^2 ∣ n-a := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact (mem_activeWieferichPairs.mp hz).2.2.2.1
  choose! f hw ht hd using hex
  let g := fun z => f (pairShift z)
  let W := S.image g
  have inv (p : ℕ) (ph : p ∈ W) : ∃ z ∈ S, g z = p := mem_image.mp ph
  choose! z hz heq using inv
  have hw' (p : ℕ) (ph : p ∈ W) : Wieferich p := by
    obtain ⟨w,hm,rfl⟩ := mem_image.mp ph
    exact hw _ (mem_image_of_mem pairShift hm)
  refine ⟨W,⟨z,?_,?_⟩,?_,?_⟩
  · intro p ph q qh he
    exact (heq p ph).symm.trans ((congrArg f he).trans (heq q qh))
  · intro p ph
    have ha := mem_image_of_mem pairShift (hz p ph)
    have hu : squareOrder (g (z p)) ≤ B := ht _ ha
    have hdv : g (z p)^2 ∣ n-pairShift (z p) := hd _ ha
    rw [heq p ph] at hu hdv
    exact ⟨hw' p ph,hu,hz p ph,hdv⟩
  · exact fun w h => ⟨g w,mem_image_of_mem g h,hd _ (mem_image_of_mem pairShift h)⟩
  have hc := sum_card_fiberwise_eq_card_filter S W g
  rw [filter_true_of_mem (by intro w hm; exact mem_image_of_mem g hm)] at hc
  change (S.card:ℚ) ≤ _
  rw [← hc,Nat.cast_sum]
  refine le_trans (b:=∑ p ∈ W, (L:ℚ)*((L:ℚ)*(1/(squareOrder p:ℚ))+1)) ?_ ?_
  · refine sum_le_sum fun p ph => row_divisors_le (hw' p ph) n L _ ?_
    intro w hm
    obtain ⟨hh,he⟩ := mem_filter.mp hm
    obtain ⟨hi,hj,hlt,_⟩ := mem_activeWieferichPairs.mp hh
    refine ⟨hi,hj,(Nat.modEq_iff_dvd' hlt.le).mpr ?_⟩
    rw [← he]
    exact hd _ (mem_image_of_mem pairShift hh)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms Erdos11.active_weight

theorem active_many {n L b B : ℕ} (hl : 65536 ≤ L)
    (ha : (L:ℚ)^2 ≤ 8*((activeWieferichPairs n L b B).card:ℚ)) :
    ∃ W, LowWitnesses n L b B W ∧ 45 ≤ W.card ∧ ∀ p ∈ W, 100000 < p := by
  obtain ⟨P,⟨z,hz,hp⟩,_,hc⟩ := active_weight n L b B
  let W := (P.erase 1093).erase 3511
  have hs : W ⊆ P := (erase_subset ..).trans (erase_subset ..)
  have hw (p : ℕ) (ph : p ∈ W) : Wieferich p ∧ 100000 < p := by
    obtain ⟨h2,h'⟩ := mem_erase.mp ph
    obtain ⟨h1,hm⟩ := mem_erase.mp h'
    have h := (hp _ hm).1
    exact ⟨h,wieferich_gt h h1 h2⟩
  refine ⟨W,⟨z,hz.mono hs,fun p ph => hp p (hs ph)⟩,?_,fun p ph => (hw p ph).2⟩
  by_contra! h
  have h1 := weight_erase P 1093
  have h2 := weight_erase (P.erase 1093) 3511
  have h3 := count_weight W (fun p ph => (hw p ph).1)
  rw [known_square_orders.1] at h1
  rw [known_square_orders.2] at h2
  change _ ≤ (∑ p ∈ W, 1/(squareOrder p:ℚ)) + _ at h2
  have hwq : (W.card:ℚ) ≤ 44 := by exact_mod_cast (by omega : W.card ≤ 44)
  have hwt : (∑ p ∈ P, 1/(squareOrder p:ℚ)) ≤ 1/364 + 1/1755 + 44/364 := by
    norm_num at h1 h2 h3 ⊢
    linarith only [h1,h2,h3,hwq]
  have hcnt : (P.card:ℚ) ≤ 46 := by
    have h4 : P.card - 1 ≤ (P.erase 1093).card := pred_card_le_card_erase
    have h5 : (P.erase 1093).card - 1 ≤ W.card := pred_card_le_card_erase
    exact_mod_cast (by omega : P.card ≤ 46)
  have hq : (65536:ℚ) ≤ L := by exact_mod_cast hl
  have hu := mul_le_mul_of_nonneg_left hwt (sq_nonneg (L:ℚ))
  have hv := mul_le_mul_of_nonneg_left hcnt (by positivity : (0:ℚ) ≤ L)
  have hr := mul_le_mul_of_nonneg_left hq (by positivity : (0:ℚ) ≤ L)
  linarith only [ha,hc,hu,hv,hr,hq]

theorem pair_failure_alternative (b C : ℕ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ u v : ℕ, 312000*(162+v^2+4*u) ≤ m.log2 →
      ∀ n : ℕ, Odd n → 2^(m^3) ≤ n → n ≤ 2^(64*m^3) → ¬Two n →
        (∃ W, LowWitnesses n (m^3) b (C*m^3) W ∧ 45 ≤ W.card ∧ ∀ p ∈ W, 100000 < p) ∨
        ∃ P, PairWitnesses n m b (C*m^3) u v P ∧ m^4 ≤ 48*P.card := by
  filter_upwards [pair_failure_budget (by norm_num : (0:ℚ)<1/3000) b C hC,
    eventually_ge_atTop 65536] with m h hm
  intro u v huv n ho hn hu hno
  have h' : (↑((162+v^2+4*u)*26:ℕ):ℚ) ≤ (1/3000:ℚ)/4 * m.log2 := by
    have ha : (312000:ℚ)*↑(162+v^2+4*u:ℕ) ≤ m.log2 := by exact_mod_cast huv
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [ha]
  obtain ⟨P,hp,hc⟩ := h u v h' n ho hn hu hno
  by_cases hq : (m:ℚ)^6 ≤ 8*((activeWieferichPairs n (m^3) b (C*m^3)).card:ℚ)
  · left
    exact active_many (hm.trans (Nat.le_self_pow (by decide) _)) (by
      rw [Nat.cast_pow,← pow_mul]
      exact hq)
  right
  refine ⟨P,hp,?_⟩
  have hm0 : 0 < m := by omega
  suffices h : (m:ℚ)^4 ≤ 48*P.card by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (m:ℚ)^2)
  linarith only [hc,lt_of_not_ge hq]

#print axioms Erdos11.active_many
#print axioms Erdos11.pair_failure_alternative

theorem cube_bracket {n a : ℕ} (ha : 256 ≤ a)
    (hn : 2^(a^3) ≤ n) : ∃ m : ℕ, a ≤ m ∧ m^3 ≤ n.log2 ∧ n.log2 < (m+1)^3 ∧
      n.log2+1 ≤ 2*m^3 ∧ n.log2.log2 ≤ 3*m.log2+3 ∧ 48*(m+1)^4 ≤ 49*m^4 := by
  let T := n.log2
  let Q := fun j : ℕ => j^3 ≤ T
  let m := Nat.findGreatest Q T
  have hpos : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hq : Q a := (Nat.le_log2 hpos.ne').mpr hn
  have ht : a ≤ T := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hq
  have hm : a ≤ m := Nat.le_findGreatest ht hq
  have hm' : m^3 ≤ T := Nat.findGreatest_spec (P:=Q) ht hq
  have hnext : T < (m+1)^3 := by
    by_contra! h
    have h' : m+1 ≤ T := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h
    exact (Nat.lt_irrefl m) (Nat.le_findGreatest h' h)
  have hs : 256*(m+1) ≤ 257*m := by omega
  have h₂ : T+1 ≤ 2*m^3 := by
    have h := Nat.pow_le_pow_left hs 3
    rw [mul_pow,mul_pow] at h
    omega
  have h₄ : 48*(m+1)^4 ≤ 49*m^4 := by
    have h := Nat.pow_le_pow_left hs 4
    rw [mul_pow,mul_pow] at h
    omega
  refine ⟨m,hm,hm',hnext,h₂,?_,h₄⟩
  have hp : 0 < T := by omega
  have hlt : 2^T.log2 < 2^(3*m.log2+4) := by
    calc
      _ ≤ T := Nat.log2_self_le hp.ne'
      _ < 2*m^3 := h₂
      _ ≤ 2*(2^(m.log2+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_succ', show (m.log2 + 1)*3+1 = 3*m.log2+4 by ring]
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)

def SquareMatching (n T A : ℕ) (P : Finset ℕ) : Prop :=
  OddPrimes P ∧ ∃ z : ℕ → ℕ × ℕ, Set.InjOn (fun p => pairShift (z p)) P ∧
    ∀ p ∈ P, z p ∈ range T ×ˢ range T ∧ p^2 ∣ n-pairShift (z p) ∧
      ∀ d : ℕ, d^2 ∣ n-pairShift (z p) → A*T^2*d^2 < n-pairShift (z p)

private theorem match_scale {m T : ℕ} (ht : T ≤ 2*m^3) (A : ℕ) : A*T^2 ≤ (m^3)^2 * 2^(A+2) := by
    calc
      _ ≤ A*(2*m^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = (m^3)^2*(A*2^2) := by ring
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

theorem LowWitnesses.matching {W : Finset ℕ} {m n A T : ℕ} (hl : m^3 ≤ T) (ht : T ≤ 2*m^3)
    (hw : LowWitnesses n (m^3) (A+2) (2*(A+1)*m^3) W) :
    SquareMatching n T A W ∧
      ∀ p ∈ W, Wieferich p ∧ squareOrder p ≤ 2*(A+1)*T := by
  obtain ⟨z,hz,hw⟩ := hw
  have hscale := match_scale ht A
  refine ⟨⟨fun p ph => ⟨(hw p ph).1.1,(hw p ph).1.2.1⟩,z,hz,?_⟩,?_⟩
  · intro p ph
    obtain ⟨_,_,hs,hdv⟩ := hw p ph
    obtain ⟨hi,hj,_,_,hr⟩ := mem_activeWieferichPairs.mp hs
    exact ⟨mem_product.mpr ⟨mem_range.mpr (hi.trans_le hl),mem_range.mpr (hj.trans_le hl)⟩,
      hdv,fun d hh => lt_of_le_of_lt (Nat.mul_le_mul_right _ hscale) (hr d hh)⟩
  exact fun p ph => ⟨(hw p ph).1,(hw p ph).2.1.trans (Nat.mul_le_mul_left _ hl)⟩

theorem PairWitnesses.matching {P : Finset ℕ} {m n A T u v : ℕ} (hl : m^3 ≤ T) (ht : T ≤ 2*m^3)
    (hp : PairWitnesses n m (A+2) (2*(A+1)*m^3) (3*u) (2*v) P) :
    SquareMatching n T A P ∧ ∀ p ∈ P, ¬p ∣ n ∧ A*T < squareOrder p ∧
      u^3*T^4 < p^3 ∧ v^3*T^2 < orderOf (2 : ZMod p)^3 := by
  have hscale := match_scale ht A
  obtain ⟨⟨hprime,z,hz,hw⟩,hcut⟩ := hp
  refine ⟨⟨hprime,z,hz,?_⟩,?_⟩
  · intro p ph
    obtain ⟨_,hs,hdv,hr⟩ := hw p ph
    exact ⟨product_subset_product (range_mono hl) (range_mono hl) (mem_filter.mp hs).1,
      hdv,fun d hh => lt_of_le_of_lt (Nat.mul_le_mul_right _ hscale) (hr d hh)⟩
  intro p ph
  have hB := (hw p ph).1
  obtain ⟨hnp,_,hpu,hpv⟩ := hcut p ph
  refine ⟨hnp,?_,?_,?_⟩
  · exact lt_of_le_of_lt ((Nat.mul_le_mul_left A ht).trans
      (by rw [← mul_assoc]; apply Nat.mul_le_mul_right; omega)) hB
  · calc
      _ ≤ u^3*(2*m^3)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = 16*(u^3*m^12) := by ring
      _ ≤ 27*(u^3*m^12) := Nat.mul_le_mul_right _ (by decide)
      _ = (3*u*m^4)^3 := by ring
      _ < _ := Nat.pow_lt_pow_left hpu (by decide)
  · calc
      _ ≤ v^3*(2*m^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = 4*(v^3*m^6) := by ring
      _ ≤ 8*(v^3*m^6) := Nat.mul_le_mul_right _ (by decide)
      _ = (2*v*m^2)^3 := by ring
      _ < _ := Nat.pow_lt_pow_left hpv (by decide)

#print axioms Erdos11.cube_bracket
#print axioms Erdos11.LowWitnesses.matching
#print axioms Erdos11.PairWitnesses.matching

theorem pair_failure_all_odd (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let T := n.log2
      (∃ W, SquareMatching n T A W ∧ 45 ≤ W.card ∧
        ∀ p ∈ W, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*(A+1)*T) ∨
      ∀ u v : ℕ, 4000000*(162+v^2+4*u) ≤ T.log2 →
        ∃ P, SquareMatching n T A P ∧ T^4 ≤ (49*P.card)^3 ∧ ∀ p ∈ P,
          ¬p ∣ n ∧ A*T < squareOrder p ∧ u^3*T^4 < p^3 ∧
          v^3*T^2 < orderOf (2 : ZMod p)^3 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (pair_failure_alternative (A+2) (2*(A+1)) (by omega))
  filter_upwards [eventually_ge_atTop (2^((max 256 a)^3))] with n hn
  intro ho hno
  let T := n.log2
  obtain ⟨m,hm,hl,hu,ht,hlog,hk⟩ := cube_bracket (le_max_left ..) hn
  have hpos := (Nat.two_pow_pos _).trans_le hn
  have hlow : 2^(m^3) ≤ n := (Nat.le_log2 hpos.ne').mp hl
  have hhigh : n ≤ 2^(64*m^3) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases hall : ∃ W, LowWitnesses n (m^3) (A+2) (2*(A+1)*m^3) W ∧
      45 ≤ W.card ∧ ∀ p ∈ W, 100000 < p
  · obtain ⟨W,hw,hcard,hgt⟩ := hall
    obtain ⟨hs,hp⟩ := hw.matching hl (T:=T) (by omega)
    exact .inl ⟨W,hs,hcard,fun p ph => ⟨(hp p ph).1,hgt p ph,(hp p ph).2⟩⟩
  right
  intro u v huv
  have hd : 312000*(162+(2*v)^2+4*(3*u)) ≤ m.log2 := by
    rw [mul_pow]
    omega
  obtain ⟨P,hp,hc⟩ := (ha m ((le_max_right ..).trans hm) (3*u) (2*v) hd n ho hlow hhigh hno).resolve_left hall
  obtain ⟨hs,hprime⟩ := hp.matching hl (T:=T) (by omega)
  refine ⟨P,hs,?_,hprime⟩
  calc
    _ ≤ ((m+1)^3)^4 := Nat.pow_le_pow_left hu.le _
    _ = ((m+1)^4)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega : (m+1)^4 ≤ 49*P.card) _

#print axioms Erdos11.pair_failure_all_odd

end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11

variable {P : Finset ℕ} {n s x m : ℕ}

private theorem prime_two (hp : OddPrimes P) (p) (h : p ∈ P) : 2^1 ≤ p := (hp p h).1.two_le

private theorem rare_hits {a : ℕ}
    (hx : 0 < x) (hp : OddPrimes P) (ht : ∀ p ∈ P, 2*x^60 < squareOrder p)
    (hn : 0 < n) (hu : n ≤ 2^(a*x^60)) (hr : ∀ p ∈ P, p ∣ n ∨ p ≤ 8*x^60) :
    (∑ p ∈ P, (pairHits (x^60) p (pairTarget n p)).card) ≤ (42*a+1349)*x^118 := by
  let f := fun p => (pairHits (x^60) p (pairTarget n p)).card
  let R (p : ℕ) := orderOf (2:ZMod p) ≤ x^29 ∨ p ≤ x^58
  let U := P.filter R
  let V := P.filter (fun p => ¬R p)
  have hU : OddPrimes U := fun p ph => hp p (mem_filter.mp ph).1
  have hc : P.card ≤ a*x^60 + 4*(8*x^60) := by
    simpa using hit_card hp (prime_two hp) hn hu hr
  have hl : U.card ≤ 5*x^58 := by
    have h := prime_order_cost (D:=x^29) (U:=x^58) hU (prime_two hU) (fun p ph =>
      (mem_filter.mp ph).2)
    rw [one_mul,← pow_mul] at h
    have : x^(29*2) ≤ x^58 := Nat.pow_le_pow_right hx (by decide)
    omega
  have h1 : ∑ p ∈ U, f p ≤ 5*x^118 := by
    calc
      _ ≤ ∑ _p ∈ U, x^60 := by
        refine sum_le_sum fun p ph => pairHits_short_linear (hU p ph).1 (hU p ph).2 ?_ _
        have := ht p (mem_filter.mp ph).1
        omega
      _ = U.card*x^60 := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := (Nat.mul_le_mul_right _ hl).trans_eq (by ring)
  have h2 : ∑ p ∈ V, f p ≤ (42*a+1344)*x^118 := by
    calc
      _ ≤ ∑ _p ∈ V, 42*x^58 := by
        refine sum_le_sum fun p ph => ?_
        obtain ⟨ph,h⟩ := mem_filter.mp ph
        exact pairHits_power_saving hx (hp p ph).1 (hp p ph).2 (ht p ph)
          (le_of_not_ge (fun h' => h (.inr h'))) (le_of_not_ge (fun h' => h (.inl h'))) _
      _ = V.card*(42*x^58) := by rw [sum_const,smul_eq_mul]
      _ ≤ (a*x^60 + 4*(8*x^60))*(42*x^58) :=
        Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans hc)
      _ = (42*a+1344)*x^118 := by ring
  rw [← sum_filter_add_sum_filter_not P R]
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

def AboveThreshold (p n m s : ℕ) : Prop :=
  ¬p ∣ n ∧ 8*m^3 < p ∧ 8*m^4 < p*s^2 ∧ m^2 < orderOf (2 : ZMod p)*s^2

noncomputable def strongPrimes (P : Finset ℕ) (n m s : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => AboveThreshold p n m s)

theorem mem_strongPrimes {p : ℕ} :
    p ∈ strongPrimes P n m s ↔ p ∈ P ∧ AboveThreshold p n m s := by
  classical
  rw [strongPrimes,mem_filter]

#print axioms Erdos11.mem_strongPrimes

private theorem unit_tail_hits (hm : 0 < m) (hs : 0 < s) (hp : OddPrimes P)
    (ht : ∀ p ∈ P, m^3 < squareOrder p) (ho : Odd n)
    (hr : ∀ p ∈ P, ¬p ∣ n ∧ 8*m^3 < p) :
    s*(∑ p ∈ P, (pairHits (m^3) p (pairTarget n p)).card) ≤
      26*m^2*s^2*(strongPrimes P n m s).card + 2574*m^6 := by
  classical
  let f := fun p => (pairHits (m^3) p (pairTarget n p)).card
  have hmax (p) (ph : p ∈ P) : f p ≤ m^3 :=
    pairHits_short_linear (hp p ph).1 (hp p ph).2 (ht p ph).le _
  have h (u : ℕ) (hu : 0 < u) :
      s^2*(P.filter (fun p => 26*m^2*s*u < f p)).card*u^2 ≤ 33*m^4 := by
    let R := P.filter (fun p => 26*m^2*s*u < f p)
    have hR : OddPrimes R := fun p ph => hp p (mem_filter.mp ph).1
    rw [show s^2*R.card*u^2 = 1*R.card*(s*u)^2 by ring]
    apply hit_tail hR (prime_two hR) (Nat.mul_pos hs hu)
    intro p ph
    obtain ⟨ph',hf⟩ := mem_filter.mp ph
    obtain ⟨hpr,hod⟩ := hR p ph
    obtain ⟨hn,hp'⟩ := hr p ph'
    by_contra! e
    rw [mul_assoc (26*m^2)] at hf
    exact hf.not_ge (pairHits_high_order_full hpr hod (pairTarget_unit ho hod hn) hm
      (Nat.mul_pos hs hu) (ht _ ph').le hp' e.1.le e.2.le)
  have hu := weak_square_sum (by exact Nat.succ_le_of_lt (by positivity : 0 < 26*m^2*s) : 1 ≤ 26*m^2*s) hmax h
  let E := P.filter fun p => ¬AboveThreshold p n m s
  have hE : OddPrimes E := fun p ph => hp p (mem_filter.mp ph).1
  have hl : 1*E.card*s^2 ≤ 33*m^4 := by
    apply hit_tail hE (prime_two hE) hs
    intro p ph
    obtain ⟨hph,he⟩ := mem_filter.mp ph
    by_contra! hh
    exact he ⟨(hr _ hph).1,(hr _ hph).2,hh⟩
  have he : P.card = (strongPrimes P n m s).card + E.card := by
    unfold strongPrimes E
    exact (card_filter_add_card_filter_not ..).symm
  rw [he] at hu
  apply Nat.le_of_mul_le_mul_left _ hs
  change s*(s*(∑ p ∈ P, f p)) ≤ _
  linarith only [hu,Nat.mul_le_mul_left (26*m^2*s) hl]

theorem high_pair_cost {a : ℕ} (hx : 0 < x) (hs : 0 < s)
    (hp : OddPrimes P) (ht : ∀ p ∈ P, 2*x^60 < squareOrder p)
    (ho : Odd n) (hu : n ≤ 2^(a*x^60)) :
    s*(∑ p ∈ P, (pairHits (x^60) p (pairTarget n p)).card) ≤
      26*x^40*s^2*(strongPrimes P n (x^20) s).card + 2574*x^120 + s*((42*a+1349)*x^118) := by
  classical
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
  have h2 := unit_tail_hits (m:=x^20) (by positivity) hs hpU htU ho
    (fun p ph => by rw [← pow_mul]; exact (mem_filter.mp ph).2)
  have hc : strongPrimes U n (x^20) s ⊆ strongPrimes P n (x^20) s := by
    intro p ph
    obtain ⟨ph,h⟩ := mem_strongPrimes.mp ph
    exact mem_strongPrimes.mpr ⟨(mem_filter.mp ph).1,h⟩
  rw [← sum_filter_add_sum_filter_not P (fun p => ¬p ∣ n ∧ 8*x^60 < p),mul_add]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ h1)
  rw [← pow_mul,← pow_mul,← pow_mul] at h2
  exact h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card hc)) _)

#print axioms Erdos11.high_pair_cost

theorem high_pair_many {g : ℕ} (hg : 0 < g) (hx : 1024*g ≤ x)
    (hp : OddPrimes P) (ht : ∀ p ∈ P, 2*x^60 < squareOrder p)
    (ho : Odd n) (hu : n ≤ 2^(8*x^60))
    (hc : (x^60)^2 ≤ 2*g^2*(∑ p ∈ P, (pairHits (x^60) p (pairTarget n p)).card)) :
    x^80 ≤ 2^21*g^4*(strongPrimes P n (x^20) (16384*g^2)).card := by
  have hx' : 0 < x := by omega
  have hb := high_pair_cost hx' (by positivity : 0 < 16384*g^2) hp ht ho hu
  have h1 := Nat.mul_le_mul_left 8192 hc
  have h2 : 16384*g^2*((42*8+1349)*x^118) ≤ 32*x^120 := by
    linarith only [Nat.mul_le_mul_right (32*x^118) (Nat.pow_le_pow_left hx 2),
      Nat.zero_le (g^2*x^118)]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 5586*x^40)
  linarith only [h1,h2,hb,Nat.zero_le
    (x^40*g^4*(strongPrimes P n (x^20) (16384*g^2)).card)]

#print axioms Erdos11.high_pair_many

end Erdos11
end
