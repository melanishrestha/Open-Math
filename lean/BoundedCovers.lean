module

public import Diagonals
public import Sift
public import ExponentSieve

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11

private theorem relative_hits {D L p : ℕ} (hp : 0 < squareOrder p) (hd : 0 < D)
    (hD : D ∣ L) (ht : squareOrder p ∣ L) (r : ℕ) (M : Finset ℕ) :
    ((hitClass L p r).filter (fun i => i%D ∈ M)).card ≤
      M.card * (L / D.lcm (squareOrder p)) := by
  let B := D.lcm (squareOrder p)
  have hb : 0 < B := Nat.lcm_pos hd hp
  have hdv : B ∣ L := Nat.lcm_dvd hD ht
  rw [← card_range (L / D.lcm (squareOrder p)),← card_product]
  refine card_le_card_of_injOn (fun i => (i%D,i/B)) ?_ ?_
  · intro i hi
    have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    exact mem_product.mpr ⟨(mem_filter.mp hi).2,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [Nat.div_mul_cancel hdv]))⟩
  intro i hi j hj he
  obtain ⟨he1,he2⟩ := Prod.mk.inj he
  have h1 := (mem_filter.mp (mem_filter.mp hi).1).2
  have h2 := (mem_filter.mp (mem_filter.mp hj).1).2
  have hmod : i%B = j%B := Nat.mod_lcm (show i ≡ j [MOD D] from he1) (h1.trans h2.symm)
  have h := Nat.mod_add_div i B
  rw [hmod,he2] at h
  exact h.symm.trans (Nat.mod_add_div j B)

theorem gap_relative {P A : Finset ℕ} (hs : A ⊆ P) (hp : OddPrimes P) (c : ℕ → ℕ) :
    gap A c ≤ gap P c + gap A c *
      ∑ p ∈ P \ A, (coverPeriod A : ℚ) / ↑((coverPeriod A).lcm (squareOrder p)) := by
  let L := coverPeriod P
  let D := coverPeriod A
  let M := missed A c
  let R := missed P c
  let F := fun p => (hitClass L p (c p)).filter (fun i => i%D ∈ M)
  have ha : OddPrimes A := fun p ph => hp p (hs ph)
  have hd : 0 < D := coverPeriod_positive ha
  have hl : 0 < L := coverPeriod_positive hp
  have hdv : D ∣ L := lcm_dvd (fun p h => dvd_lcm (f := squareOrder) (hs h))
  have hbound : M.card * (L/D) ≤ R.card + ∑ p ∈ P \ A, (F p).card := by
    let S := R ∪ (P \ A).biUnion F
    have hS (i : ℕ) (hi : i < L) : i ∈ S ∨ ∃ p ∈ A, i ≡ c p [MOD squareOrder p] := by
      by_cases ht : ∃ p ∈ A, i ≡ c p [MOD squareOrder p]
      · exact .inr ht
      left
      apply mem_union.mpr
      by_cases hh : i ∈ R
      · exact .inl hh
      right
      have hM : i%D ∈ M := by
        refine missed_criterion.mpr ⟨Nat.mod_lt _ hd,fun p ph h => ?_⟩
        have hm : i ≡ i%D [MOD D] := by simp [Nat.ModEq]
        exact ht ⟨p,ph,(hm.of_dvd (dvd_lcm (f:=squareOrder) ph)).trans h⟩
      have hw : ∃ p ∈ P, i ≡ c p [MOD squareOrder p] := by
        by_contra! h
        exact hh (missed_criterion.mpr ⟨hi,h⟩)
      obtain ⟨p,ph,hm⟩ := hw
      exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨ph,fun h => ht ⟨p,h,hm⟩⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,hm⟩,hM⟩⟩
    have h := count_lift_range ha c hS
    rw [show A \ A = ∅ by simp, sum_empty, add_zero] at h
    exact h.trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  have hd' : (0:ℚ) < D := by exact_mod_cast hd
  have hl' : (0:ℚ) < L := by exact_mod_cast hl
  have hmul : (D:ℚ) * (↑(L/D):ℚ) = L := by exact_mod_cast Nat.mul_div_cancel' hdv
  change (M.card:ℚ)/D ≤ R.card/(L:ℚ) + ((M.card:ℚ)/D) * ∑ p ∈ P \ A, (D:ℚ) / ↑(D.lcm (squareOrder p))
  apply le_of_mul_le_mul_left _ hl'
  rw [mul_add,mul_div_cancel₀ _ hl'.ne',← mul_assoc,mul_sum]
  calc
    _ = (↑(M.card*(L/D):ℕ):ℚ) := by
      rw [Nat.cast_mul,← hmul]
      field_simp
    _ ≤ (↑(R.card + ∑ p ∈ P \ A, (F p).card : ℕ):ℚ) := Nat.cast_le.mpr hbound
    _ ≤ _ := by
      rw [Nat.cast_add,Nat.cast_sum]
      apply add_le_add_right
      refine sum_le_sum fun p ph => ?_
      have hp' := hp p (mem_sdiff.mp ph).1
      have ht := squareOrder_pos hp'.1 hp'.2
      have ht' : squareOrder p ∣ L := dvd_lcm (f:=squareOrder) (mem_sdiff.mp ph).1
      have hh := relative_hits ht hd hdv ht' (c p) M
      refine (Nat.cast_le.mpr hh).trans ?_
      have hb : (0:ℚ) < D.lcm (squareOrder p) := by exact_mod_cast Nat.lcm_pos hd ht
      rw [Nat.cast_mul,Nat.cast_div (Nat.lcm_dvd hdv ht') (by positivity)]
      exact le_of_eq (by field_simp)

#print axioms Erdos11.gap_relative

theorem gap_ordinary_relative {P A : Finset ℕ} (hs : A ⊆ P) (hp : OddPrimes P)
    (h : ∀ p ∈ P \ A, ¬ Wieferich p ∧
      ∀ q ∈ A, q < p ∨ squareOrder q < p) (c : ℕ → ℕ) :
    gap A c ≤ gap P c + gap A c * ∑ p ∈ P \ A, 1/(p:ℚ) := by
  refine (gap_relative hs hp c).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by unfold gap; positivity)) _)
  intro p ph
  obtain ⟨hp',ho⟩ := hp p (mem_sdiff.mp ph).1
  obtain ⟨hn,ht⟩ := h p ph
  have hd : 0 < coverPeriod A := coverPeriod_positive (fun q qh => hp _ (hs qh))
  have hc : p.Coprime (coverPeriod A) := by
    apply Nat.Coprime.of_dvd_right (lcm_dvd (f:=squareOrder) (s:=A)
      (fun q qh => dvd_prod_of_mem squareOrder qh))
    apply Nat.coprime_prod_right_iff.mpr
    intro q qh
    obtain ⟨hq,hoq⟩ := hp q (hs qh)
    rcases ht q qh with hlt | hlt
    · refine Nat.Coprime.of_dvd_right (squareOrder_dvd hq hoq)
        (Nat.Coprime.mul_right ?_ ?_)
      · exact Nat.coprime_of_lt_prime hq.ne_zero hlt hp'
      · exact Nat.coprime_of_lt_prime (Nat.sub_pos_of_lt hq.one_lt).ne' (by omega) hp'
    exact Nat.coprime_of_lt_prime (squareOrder_pos hq hoq).ne' hlt hp'
  have hl := Nat.lcm_pos hd (squareOrder_pos hp' ho)
  have hv : p ∣ squareOrder p :=
    (dvd_mul_right p _).trans (ordinary_order_dvd hp' ho hn)
  have hmul : coverPeriod A * p ≤ (coverPeriod A).lcm (squareOrder p) :=
    Nat.le_of_dvd hl (hc.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left ..)
      (hv.trans (Nat.dvd_lcm_right ..)))
  rw [div_le_div_iff₀ (by exact_mod_cast hl) (by exact_mod_cast hp'.pos),one_mul]
  exact_mod_cast hmul

#print axioms Erdos11.gap_ordinary_relative

private theorem prime_order_pos' {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    0 < orderOf (2 : ZMod p) :=
  Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)

theorem prime_order_fiber {P : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hp : OddPrimes P) (he : ∀ p ∈ P, orderOf (2 : ZMod p) = d) :
    P.card ≤ d := by
  have hdv : (∏ p ∈ P, p) ∣ 2^d-1 := by
    refine prod_primes_dvd _ (fun p h => (hp p h).1.prime) ?_
    exact fun p ph => (order_dvd_mersenne _ _).mp (dvd_of_eq (he p ph))
  have hn : 0 < (2:ℕ)^d-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' (by decide))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ P, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ P, p := prod_le_prod (fun p ph => (hp p ph).1.two_le)
    _ ≤ 2^d - 1 := Nat.le_of_dvd hn hdv
    _ ≤ _ := Nat.sub_le _ _

private theorem order_fiber_cost {u d : ℕ} {P : Finset ℕ} (hu : 0 < u) (hd : 0 < d)
    (hp : OddPrimes P) (hw : ∀ p ∈ P, ¬Wieferich p)
    (hl : ∀ p ∈ P, u^2 ≤ p) (he : ∀ p ∈ P, orderOf (2 : ZMod p) = d) :
    (∑ p ∈ P, 1/(squareOrder p:ℚ)) ≤ 1/(u:ℚ)^2 := by
  calc
    _ ≤ ∑ _p ∈ P, 1/((u:ℚ)^2*d) := by
      refine sum_le_sum fun p ph => ?_
      have ho := hp p ph
      have ht := Nat.le_of_dvd (squareOrder_pos ho.1 ho.2) (ordinary_order_dvd ho.1 ho.2 (hw p ph))
      rw [he p ph] at ht
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (Nat.mul_le_mul_right d (hl p ph)).trans ht)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast prime_order_fiber hd hp he) (by positivity)

theorem ordinary_interval {u : ℕ} {P : Finset ℕ} (hu : 0 < u) (hp : OddPrimes P)
    (hw : ∀ p ∈ P, ¬Wieferich p) (hb : ∀ p ∈ P, u^2 ≤ p ∧ p < 4*u^2) :
    (∑ p ∈ P, 1/(squareOrder p:ℚ)) ≤ 5/(u:ℚ) := by
  classical
  let f := fun p => orderOf (2 : ZMod p)
  let A := P.filter fun p => f p ≤ u
  let B := P.filter fun p => ¬ f p ≤ u
  have hA : (∑ p ∈ A, 1/(squareOrder p:ℚ)) ≤ 1/(u:ℚ) := by
    have ha (p : ℕ) (ph : p ∈ A) := (mem_filter.mp ph).1
    rw [← sum_fiberwise_of_maps_to (s:=A) (t:=Icc 1 u) (g:=f) (by
      intro p ph
      have h := hp p (ha p ph)
      exact mem_Icc.mpr ⟨prime_order_pos' h.1 h.2,(mem_filter.mp ph).2⟩)]
    refine le_trans (b:=∑ _d ∈ Icc 1 u, 1/(u:ℚ)^2) (sum_le_sum ?_) ?_
    · intro d dh
      exact order_fiber_cost hu (mem_Icc.mp dh).1
        (fun p ph => hp p (ha p (mem_filter.mp ph).1)) (fun p ph => hw p (ha p (mem_filter.mp ph).1))
        (fun p ph => (hb p (ha p (mem_filter.mp ph).1)).1) (fun _ ph => (mem_filter.mp ph).2)
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact le_of_eq (by field_simp)
  have hB : (∑ p ∈ B, 1/(squareOrder p:ℚ)) ≤ 4/(u:ℚ) := by
    have hsub : B ⊆ range (4*u^2) := fun p ph => mem_range.mpr (hb p (mem_filter.mp ph).1).2
    have hc := card_le_card hsub
    rw [card_range] at hc
    calc
      _ ≤ ∑ _p ∈ B, 1/((u:ℚ)^2*u) := by
        refine sum_le_sum fun p ph => ?_
        obtain ⟨ph,he⟩ := mem_filter.mp ph
        have h := hp p ph
        have ht := Nat.le_of_dvd (squareOrder_pos h.1 h.2) (ordinary_order_dvd h.1 h.2 (hw p ph))
        have hl := (Nat.mul_le_mul (hb p ph).1 (lt_of_not_ge he).le).trans ht
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hc) (by positivity)) ?_
        push_cast
        exact le_of_eq (by field_simp)
  rw [← sum_filter_add_sum_filter_not P (fun p => f p ≤ u)]
  exact (add_le_add hA hB).trans_eq (by ring)

#print axioms Erdos11.prime_order_fiber
#print axioms Erdos11.ordinary_interval
private theorem ordinary_tail_aux (l k : ℕ) {P : Finset ℕ} (hp : OddPrimes P)
    (hw : ∀ p ∈ P, ¬Wieferich p) (hb : ∀ p ∈ P, 4^k ≤ p ∧ p < 4^(k+l)) :
    (∑ p ∈ P, 1/(squareOrder p:ℚ)) ≤ 10/(2:ℚ)^k := by
  induction l generalizing k P with
  | zero =>
    have h : P = ∅ := eq_empty_of_forall_notMem fun p ph => (hb p ph).2.not_ge (hb p ph).1
    rw [h,sum_empty]
    positivity
  | succ l ih =>
    let Q := fun p => p < 4^(k+1)
    have h1 := ordinary_interval (u:=2^k) (P:=P.filter Q) (by positivity)
      (fun p ph => hp p (mem_filter.mp ph).1) (fun p ph => hw p (mem_filter.mp ph).1)
      (by
        intro p ph
        obtain ⟨ph,h⟩ := mem_filter.mp ph
        rw [show (2^k)^2 = (4:ℕ)^k by rw [← pow_mul,mul_comm,pow_mul]; rfl]
        exact ⟨(hb p ph).1,by rwa [← pow_succ']⟩)
    have h2 := ih (k+1) (P:=P.filter (fun p => ¬Q p))
      (fun p ph => hp p (mem_filter.mp ph).1) (fun p ph => hw p (mem_filter.mp ph).1)
      (fun p ph => ⟨le_of_not_gt (mem_filter.mp ph).2,by
        rw [show k+1+l=k+l.succ by omega]
        exact (hb p (mem_filter.mp ph).1).2⟩)
    rw [← sum_filter_add_sum_filter_not P Q]
    refine (add_le_add h1 h2).trans_eq ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring

theorem ordinary_tail (k : ℕ) {P : Finset ℕ} (hp : OddPrimes P)
    (hw : ∀ p ∈ P, ¬Wieferich p) (hb : ∀ p ∈ P, 4^k ≤ p) :
    (∑ p ∈ P, 1/(squareOrder p:ℚ)) ≤ 10/(2:ℚ)^k := by
  refine ordinary_tail_aux (P.sup id) k hp hw (fun p ph => ⟨hb p ph,?_⟩)
  have ht : p ≤ k+P.sup id := (le_sup (f:=id) ph).trans (Nat.le_add_left _ _)
  exact ht.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))

#print axioms Erdos11.ordinary_tail

noncomputable def ordinaryPrefix (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  P.filter fun p => p < 4^k ∨ Wieferich p

theorem coverPeriod_bound {P : Finset ℕ} {k : ℕ} (hp : OddPrimes P)
    (hw : ∀ p ∈ P, p < 4^k ∨ squareOrder p < 4^k) :
    coverPeriod P ≤ 2^(2*k*4^k) := by
  have hd : coverPeriod P ∣ (4^k).factorial := by
    refine lcm_dvd (fun p ph => ?_)
    have ht := hw p ph
    obtain ⟨h,ho⟩ := hp _ ph
    rcases ht with ha | hb
    · refine (squareOrder_dvd h ho).trans (dvd_trans ?_ (Nat.factorial_dvd_factorial ha.le))
      have hn := Nat.sub_pos_of_lt h.one_lt
      have he : p.factorial = p*(p-1).factorial := by
        conv => lhs; rw [← Nat.sub_add_cancel h.pos, Nat.factorial_succ,Nat.sub_add_cancel h.pos]
      rw [he]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hn le_rfl)
    exact Nat.dvd_factorial (squareOrder_pos h ho) hb.le
  refine (Nat.le_of_dvd (Nat.factorial_pos _) hd).trans ((Nat.factorial_le_pow _).trans_eq ?_)
  rw [pow_mul (2:ℕ) (2*k),pow_mul]
  rfl

#print axioms Erdos11.coverPeriod_bound

theorem ordinary_remainder {P : Finset ℕ} (hp : OddPrimes P) (k : ℕ) (c : ℕ → ℕ) :
    gap (ordinaryPrefix P k) c ≤ gap P c + 10/(2:ℚ)^k := by
  refine (gap_drop_le (A:=ordinaryPrefix P k) (filter_subset ..) hp c).trans
    (add_le_add_right (ordinary_tail k (fun p ph => hp p (mem_sdiff.mp ph).1) ?_ ?_) _)
  · intro p ph hw
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ph
    exact hn (mem_filter.mpr ⟨hm,.inr hw⟩)
  intro p ph
  obtain ⟨hm,hn⟩ := mem_sdiff.mp ph
  exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hm,.inl h⟩))

#print axioms Erdos11.ordinary_remainder

theorem positive_subgap {P A : Finset ℕ} (hs : A ⊆ P) (hp : OddPrimes P)
    {c : ℕ → ℕ} (h : 0 < gap P c) : 0 < gap A c := by
  refine (gap_pos_iff_not_cover (fun p ph => hp p (hs ph)) c).mpr (fun hc => ?_)
  apply (gap_pos_iff_not_cover hp c).mp h
  intro i
  obtain ⟨p,ph,he⟩ := hc i
  exact ⟨p,hs ph,he⟩

#print axioms Erdos11.positive_subgap

def WieferichCap (P : Finset ℕ) (K : ℕ) : Prop :=
  ∀ W ⊆ P, (∀ p ∈ W, Wieferich p) → W.card ≤ K

theorem WieferichCap.mono {P A : Finset ℕ} {K : ℕ} (h : WieferichCap P K)
    (hs : A ⊆ P) : WieferichCap A K :=
  fun W hw => h W (hw.trans hs)

#print axioms Erdos11.WieferichCap.mono

theorem gap_product {P : Finset ℕ} {c : ℕ → ℕ} (hp : OddPrimes P) (hc : 0 < gap P c) :
    (∏ p ∈ P.filter (fun p => ¬ Wieferich p), (1 - 1/(p:ℚ))) ≤
      gap P c * (2:ℚ)^(P.filter Wieferich).card := by
  let U := P.filter fun p => ¬Wieferich p
  have hu : U ⊆ P := filter_subset ..
  have hs : ExpSieve.Structured U squareOrder := by
    intro p ph
    obtain ⟨h,hn⟩ := mem_filter.mp ph
    obtain ⟨hpr,ho⟩ := hp p h
    exact ⟨hpr,(dvd_mul_right _ _).trans (ordinary_order_dvd hpr ho hn),
      squareOrder_dvd hpr ho⟩
  have he : P \ U = P.filter Wieferich := by
    ext i
    simp only [U,Finset.mem_sdiff,mem_filter]
    tauto
  have hfree : ExpSieve.survivors (coverPeriod P) P squareOrder c = missed P c := by
    ext i
    rw [ExpSieve.survivors,mem_filter,mem_range,missed_criterion]
  obtain ⟨a,ha⟩ := not_forall.mp ((gap_pos_iff_not_cover hp c).mp hc)
  have h := ExpSieve.count (c:=c) (a:=a) (coverPeriod_positive hp) hu hs
    (fun _ hh => dvd_lcm (f:=squareOrder) hh)
    (fun p ph h => ha ⟨p,ph,h⟩)
  rw [he,hfree] at h
  rw [gap,div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast coverPeriod_positive hp),mul_comm]
  exact h

#print axioms Erdos11.gap_product

private theorem cap_product {P : Finset ℕ} {K k : ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : 0 < gap P c) (hk : 0 < k) :
    1 ≤ (128*k+4) * ((gap P c + 10/(2:ℚ)^k) * (2:ℚ)^K) := by
  let A := ordinaryPrefix P k
  let B := A.filter fun p => ¬Wieferich p
  have hsub : A ⊆ P := filter_subset ..
  have ha : OddPrimes A := fun p ph => hp p (hsub ph)
  have hpos := positive_subgap hsub hp hc
  have hf : 1 ≤ (64*((2*k:ℕ):ℚ)+4) * ∏ p ∈ B, (1 - 1/(p:ℚ)) := by
    apply ExpSieve.prime_factor_lower (by omega) (fun p ph => ha p (mem_filter.mp ph).1)
    intro p ph
    obtain ⟨hm,hw⟩ := mem_filter.mp ph
    have ht := ((mem_filter.mp hm).2.resolve_right hw).le
    rw [pow_mul]
    exact ht
  rw [Nat.cast_mul,Nat.cast_ofNat,show (64:ℚ)*(2*k)+4=128*k+4 by ring] at hf
  have hW : (A.filter Wieferich).card ≤ K := hw _ ((filter_subset ..).trans hsub)
    (fun _ h => (mem_filter.mp h).2)
  refine hf.trans (mul_le_mul_of_nonneg_left ((gap_product ha hpos).trans ?_) (by positivity))
  exact mul_le_mul (ordinary_remainder hp k c)
    (pow_le_pow_right₀ (by norm_num) hW) (by positivity) (by positivity)

def strongGap (K : ℕ) : ℚ := 1/(4096*((K:ℚ)+1)*2^K)

theorem strongGap_pos (K : ℕ) : 0 < strongGap K := by unfold strongGap; positivity

theorem gap_of_cap_exp {P : Finset ℕ} {K : ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : 0 < gap P c) :
    strongGap K ≤ gap P c := by
  let k := 2*K+16
  let D := ((K:ℚ)+1)*2^K
  have h := cap_product (k:=k) hp hw hc (by unfold k; omega)
  have hscale : 128*(k:ℚ)+4 ≤ 2052*((K:ℚ)+1) := by
    unfold k
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℚ) K]
  have hb := h.trans (mul_le_mul_of_nonneg_right hscale (by positivity))
  have hd : D*65536 ≤ (2:ℚ)^k := by
    unfold D k
    rw [pow_add, two_mul, pow_add, show (2:ℚ)^16=65536 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show K+1 ≤ 2^K from Nat.lt_two_pow_self)) (by positivity))
      (by norm_num)
  have he : D*(10/(2:ℚ)^k) ≤ 10/65536 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hd]
  rw [strongGap,div_le_iff₀ (by positivity)]
  unfold D at he
  linarith only [hb,he]

#print axioms Erdos11.gap_of_cap_exp
#print axioms Erdos11.strongGap_pos

def gapExponent (K : ℕ) : ℕ := K + (K+1).log2 + 16

theorem gap_of_cap {P : Finset ℕ} {K : ℕ} (hp : OddPrimes P) (h : WieferichCap P K)
    {c : ℕ → ℕ} (hc : 0 < gap P c) : 8/(2:ℚ)^gapExponent K ≤ gap P c := by
  refine le_trans ?_ (gap_of_cap_exp hp h hc)
  have hl : (K:ℚ)+1 ≤ 2^((K+1).log2+1) := by
    exact_mod_cast (Nat.lt_log2_self (n:=K+1)).le
  rw [pow_succ] at hl
  rw [strongGap,gapExponent,div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_add]
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : (0:ℚ) ≤ 2^K)]

#print axioms Erdos11.gap_of_cap

theorem WieferichCap.tail {P : Finset ℕ} {K j : ℕ} (h : WieferichCap P K)
    (hp : OddPrimes P) (hs : ∀ p ∈ P, 4^j ≤ p ∧ 4^j ≤ squareOrder p) :
    (∑ p ∈ P, 1/(squareOrder p:ℚ)) ≤ (10+K)/(2:ℚ)^j := by
  rw [← sum_filter_add_sum_filter_not P Wieferich,add_comm (10:ℚ),add_div]
  apply add_le_add
  · have hcard := h (P.filter Wieferich) (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
    calc
      _ ≤ ∑ _p ∈ P.filter Wieferich, 1/(2:ℚ)^j := by
        refine sum_le_sum fun p ph => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j).trans (hs p (mem_filter.mp ph).1).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  exact ordinary_tail j (fun p ph => hp p (mem_filter.mp ph).1)
    (fun p ph => (mem_filter.mp ph).2) (fun p ph => (hs p (mem_filter.mp ph).1).1)

def LocalWindow (P : Finset ℕ) (L : ℕ) (d : ℚ) : Prop :=
  ∀ Q ⊆ P, ∀ c, ¬ExponentCover Q c → ∀ S : Finset ℕ,
    (∀ i < L, i ∈ S ∨ ∃ p ∈ Q, i ≡ c p [MOD squareOrder p]) → (L:ℚ)*d ≤ S.card

def capGap (K : ℕ) : ℚ := 1/2^gapExponent K

theorem capGap_pos (K : ℕ) : 0 < capGap K := by unfold capGap; positivity

def capDepth (K C : ℕ) : ℕ := gapExponent K + (C+1)*(10+K)

private theorem depth_loss (K C : ℕ) :
    ((C:ℚ)+1) * ((10+K)/(2:ℚ)^(capDepth K C)) ≤ capGap K := by
  rw [← mul_div_assoc,capDepth,pow_add,capGap,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ ((2:ℚ)^gapExponent K)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)

def capLength (K C : ℕ) : ℕ :=
  let j := capDepth K C
  2 * 2^(2*j*4^j)

theorem WieferichCap.windows {P : Finset ℕ} {K C L : ℕ} (hp : OddPrimes P)
    (hc : WieferichCap P K) (hC : ∀ p ∈ P, squareOrder p ≤ C*L)
    (hL : capLength K C ≤ L) : LocalWindow P L (capGap K) := by
  intro Q hQ c hno S hS
  let j := capDepth K C
  let A := Q.filter fun p => p < 4^j ∨ squareOrder p < 4^j
  have ha : OddPrimes A := fun p ph => hp p (hQ (mem_filter.mp ph).1)
  have hq : OddPrimes Q := fun p ph => hp p (hQ ph)
  have hs : A ⊆ Q := filter_subset ..
  have hD := coverPeriod_bound (k:=j) ha (fun p ph => (mem_filter.mp ph).2)
  have ht : 2*coverPeriod A ≤ L := (Nat.mul_le_mul_left _ hD).trans hL
  have hpos := positive_subgap hs hq ((gap_pos_iff_not_cover hq c).mpr hno)
  have hgap := gap_of_cap ha (hc.mono (hs.trans hQ)) hpos
  have hd := capGap_pos K
  have h := sieve_remainder (by positivity) ha hq hgap (fun p ph => hC p (hQ ph)) hS
  have htail : (∑ p ∈ Q \ A, 1/(squareOrder p:ℚ)) ≤ (10+K)/(2:ℚ)^j := by
    refine (hc.mono (sdiff_subset.trans hQ)).tail (fun p ph => hq p (mem_sdiff.mp ph).1) ?_
    intro p ph
    obtain ⟨ph,hn⟩ := mem_sdiff.mp ph
    exact ⟨le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ph,.inl h⟩)),
      le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ph,.inr h⟩))⟩
  have he := (mul_le_mul_of_nonneg_left htail
    (by positivity : (0:ℚ) ≤ (C:ℚ)+1)).trans (depth_loss K C)
  have hv := mul_le_mul_of_nonneg_left he (by positivity : (0:ℚ) ≤ L)
  have hq' : 2*(coverPeriod A:ℚ) ≤ L := by exact_mod_cast ht
  have hv' := mul_le_mul_of_nonneg_right hq' hd.le
  rw [show (8:ℚ)/2^gapExponent K = 8*capGap K by unfold capGap; ring] at h
  linarith only [h,hv,hv',mul_nonneg (Nat.cast_nonneg L) hd.le]

#print axioms Erdos11.WieferichCap.tail
#print axioms Erdos11.capGap_pos
#print axioms Erdos11.WieferichCap.windows

end Erdos11
end

@[expose] public section
open Finset Filter
namespace Erdos11

def orderBound (K : ℕ) : ℕ := 4096*(K+1)*2^K

theorem cap_order {P : Finset ℕ} {r : ℕ → ℕ} {K k p : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r)
    (ph : p ∈ P) : squareOrder p ≤ orderBound K := by
  obtain ⟨Q,hs,c,_,hg,hg'⟩ := indispensable_gap hp ph hc.1 (hc.2 p ph)
  have hsub : Q ⊆ P := hs.trans (erase_subset ..)
  have h := (gap_of_cap_exp (c:=c) (fun q hq => hp q (hsub hq)) (hw.mono hsub) hg).trans hg'
  have ht : (0:ℚ) < squareOrder p := by exact_mod_cast squareOrder_pos (hp p ph).1 (hp p ph).2
  rw [strongGap,div_le_div_iff₀ (by positivity) ht,one_mul,one_mul] at h
  unfold orderBound
  exact_mod_cast h

#print axioms Erdos11.cap_order

def periodBound (B : ℕ) : ℕ := (Icc 1 B).lcm id

def modulusBound (B : ℕ) : ℕ := (Icc 1 B).lcm fun t => 2^t-1

theorem periodBound_pos (B : ℕ) : 0 < periodBound B :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ h => Nat.ne_of_gt (mem_Icc.mp h).1)

theorem modulusBound_pos (B : ℕ) : 0 < modulusBound B := by
  apply Nat.pos_of_ne_zero
  refine lcm_ne_zero_iff.mpr (fun t h => ?_)
  have : 1 < (2:ℕ)^t := Nat.one_lt_pow (Nat.ne_of_gt (mem_Icc.mp h).1) (by decide)
  omega

theorem square_dvd_bound {p B : ℕ} (hp : p.Prime) (ho : Odd p) (ht : squareOrder p ≤ B) :
    p^2 ∣ modulusBound B :=
  ((order_dvd_mersenne (p^2) _).mp (dvd_refl (squareOrder p))).trans
    (dvd_lcm (f:=fun t => 2^t-1) (mem_Icc.mpr ⟨squareOrder_pos hp ho,ht⟩))

theorem modulus_dvd_period (B : ℕ) : modulusBound B ∣ 2^periodBound B - 1 := by
  apply Finset.lcm_dvd
  intro t ht
  apply (order_dvd_mersenne _ _).mp
  exact ((order_dvd_mersenne _ t).mpr (dvd_refl _)).trans
    (show t ∣ periodBound B from dvd_lcm (f:=id) ht)

#print axioms Erdos11.periodBound_pos
#print axioms Erdos11.modulusBound_pos
#print axioms Erdos11.square_dvd_bound
#print axioms Erdos11.modulus_dvd_period

local instance (p : ℕ) : Decidable (Wieferich p) := by unfold Wieferich; infer_instance

def coverTable (k K B : ℕ) : Prop :=
  ∃ P ∈ (modulusBound B).primeFactors.powerset,
    (∀ p ∈ P, Odd p ∧ p^2 ∣ modulusBound B) ∧ (P.filter Wieferich).card ≤ K ∧
    ∃ a ∈ range (modulusBound B), ∀ e : Fin k → Fin (periodBound B),
      ∃ p ∈ P, powerSum (fun i => (e i).val) ≡ a [MOD p^2]

instance (k K B : ℕ) : Decidable (coverTable k K B) := by unfold coverTable; infer_instance

theorem coverTable.sound {k K B : ℕ} (h : coverTable k K B) :
    ∃ P, OddPrimes P ∧ WieferichCap P K ∧ ∃ a : ℕ, a < modulusBound B ∧ tupleCover k P (fun _ => a) := by
  obtain ⟨P,hs,ho,hw,a,ha,hg⟩ := h
  have hp : OddPrimes P := fun p ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_powerset.mp hs ph),(ho p ph).1⟩
  refine ⟨P,hp,fun W hs' hh =>
    (card_le_card (fun p ph => mem_filter.mpr ⟨hs' ph,hh p ph⟩)).trans hw,
    a,mem_range.mp ha,?_⟩
  intro e
  let f : Fin k → Fin (periodBound B) :=
    fun i => ⟨e i % periodBound B, Nat.mod_lt _ (periodBound_pos B)⟩
  obtain ⟨p,ph,he⟩ := hg f
  refine ⟨p,ph,Nat.ModEq.trans ?_ he⟩
  have hd : squareOrder p ∣ periodBound B :=
    (order_dvd_mersenne _ _).mpr (((ho p ph).2).trans (modulus_dvd_period B))
  rw [← ZMod.natCast_eq_natCast_iff, powerSum, powerSum, Nat.cast_sum, Nat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [ZMod.natCast_eq_natCast_iff,pow_two_modEq_iff (hp p ph).1 (hp p ph).2]
  exact Nat.ModEq.of_dvd hd (Nat.mod_modEq _ _).symm

#print axioms Erdos11.coverTable.sound

theorem coverTable.complete {k K B : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover k P r)
    (ht : ∀ p ∈ P, squareOrder p ≤ B) : coverTable k K B := by
  have hd (p : ℕ) (ph : p ∈ P) : p^2 ∣ modulusBound B :=
    square_dvd_bound (hp p ph).1 (hp p ph).2 (ht p ph)
  obtain ⟨n,_,_,hn⟩ := odd_crt_interval hp r 0
  refine ⟨P,mem_powerset.mpr (fun p ph => Nat.mem_primeFactors.mpr ⟨(hp p ph).1,
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hd p ph),(modulusBound_pos B).ne'⟩),
    fun p ph => ⟨(hp p ph).2,hd p ph⟩,hw _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2),
    n % modulusBound B,mem_range.mpr (Nat.mod_lt _ (modulusBound_pos B)),?_⟩
  intro e
  obtain ⟨p,ph,hh⟩ := hc (fun i => (e i).val)
  exact ⟨p,ph,(hh.trans (hn p ph).symm).trans ((Nat.mod_modEq _ _).of_dvd (hd p ph)).symm⟩

#print axioms Erdos11.coverTable.complete

theorem coverTable_iff (k K : ℕ) :
    coverTable (k+1) K (orderBound K) ↔
      ∃ P, OddPrimes P ∧ WieferichCap P K ∧ ∃ r, tupleCover (k+1) P r := by
  constructor
  · intro h
    obtain ⟨P,hp,hw,a,_,hc⟩ := h.sound
    exact ⟨P,hp,hw,fun _ => a,hc⟩
  rintro ⟨P,hp,hw,r,hc⟩
  obtain ⟨Q,hs,hq⟩ := minimal_subcover hc
  have hQ : OddPrimes Q := fun p h => hp p (hs h)
  exact coverTable.complete hQ (hw.mono hs) hq.1
    (fun _ h => cap_order hQ (hw.mono hs) hq h)

#print axioms Erdos11.coverTable_iff

theorem tuple_one_iff {P : Finset ℕ} {r : ℕ → ℕ} :
    tupleCover 1 P r ↔ SquareCover (fun j : ℕ => 2^j) P r := by
  constructor
  · intro h j
    simpa only [powerSum, Fin.sum_univ_one] using h (fun _ => j)
  intro h e
  simpa only [powerSum, Fin.sum_univ_one] using h (e 0)

theorem tuple_two_iff {P : Finset ℕ} {r : ℕ → ℕ} :
    tupleCover 2 P r ↔ SquareCover (fun z : ℕ × ℕ => 2^z.1+2^z.2) P r := by
  constructor
  · intro h z
    simpa [powerSum, Fin.sum_univ_two] using h (fun i => if i = 0 then z.1 else z.2)
  intro h e
  simpa only [powerSum, Fin.sum_univ_two] using h (e 0,e 1)

#print axioms Erdos11.tuple_one_iff
#print axioms Erdos11.tuple_two_iff

theorem cap_lower {P : Finset ℕ} {K k : ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover (k+1) P r) :
    (if k = 0 then 249 else 1658) ≤ K ∧ 66366*4^k < 100000*K := by
  constructor
  · split
    · subst k
      obtain ⟨c,he⟩ := (square_cover_iff_exponent_cover hp).mp ⟨r,tuple_one_iff.mp hc⟩
      obtain ⟨W,hs,hl,hW⟩ := cover_fiber_count hp he
      exact hl.trans (hw W hs (fun p ph => (hW p ph).1))
    · have h2 := tuple_cover_mono hp hc (show 1 ≤ k by omega)
      obtain ⟨W,hs,hl,hW⟩ := pair_cover_diagonals hp (tuple_two_iff.mp h2)
      exact hl.trans (hw W hs hW)
  obtain ⟨W,hs,hW,hl⟩ := exponential_coverage_cost hp hc
  exact hl.trans_le (Nat.mul_le_mul_left _ (hw W hs (fun p ph => (hW p ph).1)))

#print axioms Erdos11.cap_lower

def coverCheck (k K : ℕ) : Bool :=
  if (if k = 0 then 249 else 1658) ≤ K ∧ 66366*4^k < 100000*K
    then decide (coverTable (k+1) K (orderBound K))
    else false

theorem coverCheck_eq_true (k K : ℕ) :
    coverCheck k K = true ↔ ∃ P, OddPrimes P ∧ WieferichCap P K ∧ ∃ r, tupleCover (k+1) P r := by
  by_cases h : (if k = 0 then 249 else 1658) ≤ K ∧ 66366*4^k < 100000*K
  · rw [coverCheck,ite_eq_left h,decide_eq_true_iff,coverTable_iff]
  rw [coverCheck,ite_eq_right h]
  exact iff_of_false (by decide) (by rintro ⟨_,hp,hw,_,hc⟩; exact h (cap_lower hp hw hc))

#print axioms Erdos11.coverCheck_eq_true

end Erdos11
end
