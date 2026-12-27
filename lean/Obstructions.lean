module

public import CoverPeriods
public import WitnessCost

@[expose] public section
open Finset Filter
open scoped Classical
namespace Erdos11

def SingleLow (n L b B : ℕ) (W : Finset ℕ) : Prop :=
  ∃ i : ℕ → ℕ, Set.InjOn i W ∧
    ∀ p ∈ W, Wieferich p ∧ squareOrder p ≤ B ∧ i p < L ∧ p^2 ∣ n-2^(i p+1) ∧
      ∀ d : ℕ, d^2 ∣ n-2^(i p+1) → L*2^b*d^2 < n-2^(i p+1)

theorem SingleLow.mono {n L b B : ℕ} {P Q : Finset ℕ}
    (hp : SingleLow n L b B P) (hs : Q ⊆ P) : SingleLow n L b B Q := by
  obtain ⟨i,hi,h⟩ := hp
  exact ⟨i,hi.mono hs,fun _ ph => h _ (hs ph)⟩

theorem SingleBlockers.mono {n L b B : ℕ} {P Q : Finset ℕ}
    (hp : SingleBlockers n L b B P) (hs : Q ⊆ P) : SingleBlockers n L b B Q := by
  obtain ⟨hh,i,hi,h⟩ := hp
  exact ⟨fun _ h => hh _ (hs h),i,hi.mono hs,fun _ ph => h _ (hs ph)⟩

#print axioms Erdos11.SingleLow.mono
#print axioms Erdos11.SingleBlockers.mono

theorem single_active_weight (n L b B : ℕ) :
    ∃ W, SingleLow n L b B W ∧
      (∀ i ∈ regularSingles n L b (lowWieferich n 0 L B), ∃ p ∈ W, p^2 ∣ n-2^(i+1)) ∧
      ((regularSingles n L b (lowWieferich n 0 L B)).card:ℚ) ≤
        L * (∑ p ∈ W, 1/(squareOrder p:ℚ)) + W.card := by
  let S := regularSingles n L b (lowWieferich n 0 L B)
  have hl (i : ℕ) (hi : i ∈ S) : i < L :=
    mem_range.mp (mem_filter.mp (mem_regularSingles.mp hi).1).1
  have hex (i : ℕ) (hi : i ∈ S) :
      ∃ p, Wieferich p ∧ squareOrder p ≤ B ∧ 2^(i+1)+0 ≡ n [MOD p^2] :=
    (mem_filter.mp (mem_regularSingles.mp hi).1).2
  choose! f hw ht hh using hex
  let W := S.image f
  have inv (p : ℕ) (ph : p ∈ W) : ∃ i ∈ S, f i = p := mem_image.mp ph
  choose! g hg heq using inv
  have hw' (p : ℕ) (ph : p ∈ W) : Wieferich p := by
    rw [← heq p ph]
    exact hw _ (hg p ph)
  have hd (i : ℕ) (hi : i ∈ S) : f i ^ 2 ∣ n-2^(i+1) := by
    have := (mem_regularSingles.mp hi).2 1 (by simp)
    exact (Nat.modEq_iff_dvd' (by omega : 2^(i+1) ≤ n)).mp (hh i hi)
  refine ⟨W,⟨g,?_,?_⟩,?_,?_⟩
  · intro p ph q qh he
    exact (heq p ph).symm.trans ((congrArg f he).trans (heq q qh))
  · intro p ph
    have hu := ht _ (hg p ph)
    have hv := hd _ (hg p ph)
    rw [heq p ph] at hu hv
    exact ⟨hw' p ph,hu,hl _ (hg p ph),hv,(mem_regularSingles.mp (hg p ph)).2⟩
  · exact fun i h => ⟨f i,mem_image_of_mem f h,hd i h⟩
  have hc := sum_card_fiberwise_eq_card_filter S W f
  rw [filter_true_of_mem (by intro i hi; exact mem_image_of_mem f hi)] at hc
  change (S.card:ℚ) ≤ _
  rw [← hc,Nat.cast_sum]
  refine le_trans (b:=∑ p ∈ W, ((L:ℚ)*(1/(squareOrder p:ℚ))+1)) ?_ ?_
  · refine sum_le_sum fun p ph => ?_
    obtain ⟨hp,ho,_⟩ := hw' p ph
    obtain ⟨r,hr⟩ := row_class hp ho n 0
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hitClass_interval (squareOrder_pos hp ho) L r)
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (hl i hm),hr i (he ▸ hh i hm)⟩
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]

#print axioms Erdos11.single_active_weight

theorem single_failure_budget {ε : ℚ} (he : 0 < ε) (b C : ℕ) (hC : 0 < C) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n → ¬One n →
      ∃ W P, SingleLow n L b (C*L) W ∧ SingleBlockers n L b (C*L) P ∧
        (∀ i ∈ regularSingles n L b (lowWieferich n 0 L (C*L)), ∃ p ∈ W, p^2 ∣ n-2^(i+1)) ∧
        L*(667/1000-3*ε) ≤ L*(∑ p ∈ W, 1/(squareOrder p:ℚ)) + W.card + P.card := by
  filter_upwards [ordinary_prefix_survivors he C,regular_single_loss he b,one_sift_blockers he b]
    with L ho hr hs
  intro n hn hl hno
  obtain ⟨P,hP,ht⟩ := hs (C*L) n (Nat.le_mul_of_pos_left L hC) hn hl hno
  obtain ⟨W,hW,hg,hw⟩ := single_active_weight n L b (C*L)
  have ha := hr n hn hl (lowWieferich n 0 L (C*L)) (filter_subset ..)
  exact ⟨W,P,hW,hP,hg,by linarith only [hw,ht,ha,ho n 0]⟩

#print axioms Erdos11.single_failure_budget

theorem single_trim {P : Finset ℕ} {L : ℕ} (hp : OddPrimes P)
    (hL : 2 ≤ L.log2) (ht : ∀ p ∈ P, L < squareOrder p) (a : ℕ) :
    ∃ Q ⊆ P, a*P.card ≤ a*Q.card + 15*L ∧
      ∀ p ∈ Q, L.log2/a*L < p ∧ L.log2/a*L < orderOf (2 : ZMod p)^2 := by
  let H := L.log2/a*L
  let Q := P.filter fun p => H < p ∧ H < orderOf (2 : ZMod p)^2
  have hq : Q ⊆ P := filter_subset ..
  let k := L.log2/2
  have hk : 0 < k := by unfold k; omega
  have h2 : 2^(k*2) ≤ L := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (show k*2 ≤ L.log2 by unfold k; omega)).trans ?_
    exact Nat.log2_self_le (by intro h; rw [h] at hL; exact (by decide : ¬2 ≤ Nat.log2 0) hL)
  have hl (p : ℕ) (ph : p ∈ P) : 2^k ≤ p := by
    obtain ⟨hpr,ho⟩ := hp p ph
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,pow_two p]
    have hd := Nat.le_of_dvd (Nat.mul_pos hpr.pos (Nat.sub_pos_of_lt hpr.one_lt))
      (squareOrder_dvd hpr ho)
    exact h2.trans ((ht p ph).le.trans (hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))))
  refine ⟨Q,hq,?_,fun _ h => (mem_filter.mp h).2⟩
  have hc : k*(P \ Q).card ≤ (Nat.sqrt H)^2 + 4*H := by
    refine prime_order_cost (fun p h => hp p (Finset.mem_sdiff.mp h).1)
      (fun p h => hl p (Finset.mem_sdiff.mp h).1) ?_
    intro p h
    obtain ⟨ph,hn⟩ := Finset.mem_sdiff.mp h
    by_cases hb : H < p
    · exact .inl (Nat.le_sqrt'.mpr (le_of_not_gt fun hu => hn (mem_filter.mpr ⟨ph,hb,hu⟩)))
    exact .inr (le_of_not_gt hb)
  have h' : k*(P \ Q).card ≤ 5*H := by have := Nat.sqrt_le' H; omega
  have h'' : a*(L.log2/a) ≤ 3*k := (Nat.mul_div_le ..).trans (by unfold k; omega)
  have hx : a*(P \ Q).card ≤ 15*L := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = a*(k*(P \ Q).card) := by ring
      _ ≤ a*(5*H) := Nat.mul_le_mul_left _ h'
      _ = a*(L.log2/a)*(5*L) := by dsimp [H]; ring
      _ ≤ 3*k*(5*L) := Nat.mul_le_mul_right _ h''
      _ = _ := by ring
  nth_rw 1 [← card_sdiff_add_card_eq_card hq]
  rw [mul_add]
  omega

#print axioms Erdos11.single_trim

theorem single_fiber {W : Finset ℕ} (hw : ∀ p ∈ W, Wieferich p) :
    ∃ Z ⊆ W, (∀ p ∈ Z, 100000 < p) ∧ W.card ≤ Z.card + 2 ∧
      (∑ p ∈ W, 1/(squareOrder p:ℚ)) ≤ ((Z.card:ℚ)+351/33)/390 + 1/364 + 1/1755 := by
  let Z := (W.erase 1093).erase 3511
  have hs : Z ⊆ W := (erase_subset ..).trans (erase_subset ..)
  have hz (p : ℕ) (ph : p ∈ Z) : Wieferich p ∧ 100000 < p := by
    have h := hw p (hs ph)
    exact ⟨h,wieferich_gt h (mem_erase.mp (mem_erase.mp ph).2).1 (mem_erase.mp ph).1⟩
  refine ⟨Z,hs,fun p ph => (hz p ph).2,?_,?_⟩
  · have h1 : W.card - 1 ≤ (W.erase 1093).card := pred_card_le_card_erase
    have h2 : (W.erase 1093).card - 1 ≤ Z.card := pred_card_le_card_erase
    omega
  have h1 := weight_erase W 1093
  have h2 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h1
  rw [known_square_orders.2] at h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  exact (h1.trans (add_le_add_left (h2.trans (add_le_add_left (large_fiber_weight Z hz) _)) _)).trans
    (le_of_eq (by ring))

#print axioms Erdos11.single_fiber

theorem one_failure_all_odd (b C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬One n →
      let L := n.log2
      (∃ W, SingleLow n L b (C*L) W ∧ 249 ≤ W.card ∧ ∀ p ∈ W, 100000 < p) ∨
      (∃ Q, SingleBlockers n L b (C*L) Q ∧ L ≤ 1951*Q.card ∧
        ∀ p ∈ Q, L.log2/100000000*L < p ∧ L.log2/100000000*L < orderOf (2 : ZMod p)^2) := by
  let ε : ℚ := 1/100000000
  obtain ⟨N,hN⟩ := eventually_atTop.1 (single_failure_budget (show 0 < ε by norm_num [ε]) b C hC)
  filter_upwards [eventually_ge_atTop (2^(max N 25000000000))] with n hn
  intro ho hno
  dsimp only
  let L := n.log2
  have hn' : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^(max N 25000000000)) hn).ne'
  have hmax := (Nat.le_log2 hn').mpr hn
  have hl : 25000000000 ≤ L := (le_max_right ..).trans hmax
  have hlog : 2 ≤ L.log2 := (Nat.le_log2 (by omega : L ≠ 0)).mpr (by omega)
  obtain ⟨W,P,hw,hp,_,hc⟩ := hN L ((le_max_left ..).trans hmax) n ho (Nat.log2_self_le hn') hno
  have hw' (p : ℕ) (ph : p ∈ W) : Wieferich p := by
    obtain ⟨_,_,h⟩ := hw
    exact (h p ph).1
  obtain ⟨Z,hsub,hz,hcard,hm⟩ := single_fiber hw'
  by_cases ha : 249 ≤ Z.card
  · exact .inl ⟨Z,hw.mono hsub,ha,hz⟩
  have ht (p : ℕ) (ph : p ∈ P) : L < squareOrder p := by
    obtain ⟨_,_,_,h⟩ := hp
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left L hC) (h p ph).1
  obtain ⟨Q,hq,htq,hg⟩ := single_trim hp.1 hlog ht 100000000
  right
  refine ⟨Q,hp.mono hq,?_,hg⟩
  have hb : (Z.card:ℚ) ≤ 248 := by exact_mod_cast (by omega : Z.card ≤ 248)
  have hm' : (∑ p ∈ W, 1/(squareOrder p:ℚ)) ≤ (248+351/33)/390 + 1/364 + 1/1755 :=
    by linarith only [hb,hm]
  have hl' : 25000000000 ≤ (L:ℚ) := by exact_mod_cast hl
  have hz' : (W.card:ℚ) ≤ 250 := by exact_mod_cast (by omega : W.card ≤ 250)
  have ht' : 100000000*(P.card:ℚ) ≤ 100000000*Q.card + 15*(L:ℚ) := by exact_mod_cast htq
  have := mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℚ) ≤ L)
  unfold ε at hc
  have hi : (L:ℚ) ≤ 1951*Q.card := by linarith only [this,hl',ht',hz',hc]
  exact_mod_cast hi

#print axioms Erdos11.one_failure_all_odd

def SingleResidue (n K : ℕ) : Prop := Odd n ∧ Obstructed 0 K n

theorem SingleResidue.progression {n K : ℕ} (h : SingleResidue n K) :
    coverCheck 0 K = true ∧
      ∀ m : ℕ, m ≡ n [MOD 2*modulusEnvelope K] → Odd m ∧ ¬One m := by
  refine ⟨h.2.check,?_⟩
  intro m hm
  exact ⟨Nat.odd_iff.mpr ((hm.of_dvd (dvd_mul_right 2 _)).trans
    (show n ≡ 1 [MOD 2] from Nat.odd_iff.mp h.1)),
    (h.2.of_modEq (hm.of_dvd (dvd_mul_left _ _))).one⟩

#print axioms Erdos11.SingleResidue.progression

theorem single_residue {n K : ℕ} {P : Finset ℕ} {c : ℕ → ℕ}
    (hn : Odd n) (hp : OddPrimes P) (hk : WieferichCap P K) (hc : ExponentCover P c)
    (he : ∀ p ∈ P, 2^(c p+1) ≡ n [MOD p^2]) : SingleResidue n K := by
  refine ⟨hn,P,hp,hk,shifted_tuple (k:=1) hp ?_⟩
  intro e
  obtain ⟨p,ph,hj⟩ := hc (e 0)
  refine ⟨p,ph,?_⟩
  simpa only [powerSum,Fin.sum_univ_one] using
    (((pow_two_modEq_iff (hp p ph).1 (hp p ph).2 _ _).mpr (hj.add_right 1)).trans (he p ph))

#print axioms Erdos11.single_residue

theorem single_sift_cap {ε : ℚ} (he : 0 < ε) (K b C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n → ¬SingleResidue n K →
      (∃ W, SingleLow n L b (C*L) W ∧ K < W.card) ∨
      (L:ℚ)*(capGap K-ε) ≤ (sift n 0 L (C*L)).card := by
  filter_upwards [regular_single_loss he b,eventually_ge_atTop (capLength K C)] with L hL hlen
  intro n ho hn hr
  let B := C*L
  obtain ⟨W,hW,hcover,_⟩ := single_active_weight n L b B
  by_cases hbig : K < W.card
  · exact .inl ⟨W,hW,hbig⟩
  right
  obtain ⟨_,_,hw⟩ := hW
  let P := (range (2^B)).filter fun p =>
    p.Prime ∧ Odd p ∧ squareOrder p ≤ B ∧ (¬Wieferich p ∨ p ∈ W) ∧
      ∃ j : ℕ, 2^(j+1) ≡ n [MOD p^2]
  have hp : OddPrimes P := fun _ ph =>
    ⟨(mem_filter.mp ph).2.1,(mem_filter.mp ph).2.2.1⟩
  have hb (p : ℕ) (ph : p ∈ P) : squareOrder p ≤ B := (mem_filter.mp ph).2.2.2.1
  have hcap : WieferichCap P K := by
    intro Q hQ hq
    apply le_trans _ (le_of_not_gt hbig)
    exact card_le_card fun p ph =>
      (mem_filter.mp (hQ ph)).2.2.2.2.1.resolve_left (not_not.mpr (hq p ph))
  have hex (p : ℕ) (ph : p ∈ P) : ∃ j : ℕ, 2^(j+1) ≡ n [MOD p^2] :=
    (mem_filter.mp ph).2.2.2.2.2
  choose! c hc using hex
  have hno : ¬ExponentCover P c := fun h => hr (single_residue ho hp hcap h hc)
  let A := lowWieferich n 0 L B
  let R := regularSingles n L b A
  let S := sift n 0 L B
  have hit (i p : ℕ) (hpr : p.Prime) (hod : Odd p) (ht : squareOrder p ≤ B)
      (hv : ¬Wieferich p ∨ p ∈ W) (hm : 2^(i+1) ≡ n [MOD p^2]) :
      ∃ q ∈ P, i ≡ c q [MOD squareOrder q] := by
    have ph : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (order_range hpr hod ht),
      hpr,hod,ht,hv,i,hm⟩
    exact ⟨p,ph,Nat.ModEq.add_right_cancel' 1
      ((pow_two_modEq_iff hpr hod _ _).mp (hm.trans (hc p ph).symm))⟩
  have hs : (L:ℚ)*capGap K ≤ (S ∪ (A \ R)).card := by
    apply WieferichCap.windows hp hcap hb hlen P Subset.rfl c hno
    intro i hi
    by_cases h : i ∈ S
    · exact .inl (mem_union_left _ h)
    change i ∉ sift n 0 L B at h
    rw [mem_sift,and_iff_right hi] at h
    push Not at h
    obtain ⟨p,hp,ho,ht,hm⟩ := h
    by_cases hv : Wieferich p
    · by_cases hi' : i ∈ R
      · obtain ⟨q,qh,hd⟩ := hcover i hi'
        obtain ⟨⟨hpr,hod,_⟩,htq,_⟩ := hw q qh
        have hu := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi).trans hn
        exact .inr (hit i q hpr hod htq (.inr qh) ((Nat.modEq_iff_dvd' hu).mpr hd))
      exact .inl (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr hi,p,hv,ht,hm⟩,hi'⟩))
    exact .inr (hit i p hp ho ht (.inl hv) hm)
  have hsub : R ⊆ A := filter_subset ..
  have hcard : ((A \ R).card:ℚ) + R.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hU : ((S ∪ (A \ R)).card:ℚ) ≤ S.card + ((A \ R).card:ℚ) := by
    exact_mod_cast card_union_le S (A \ R)
  have hreg := hL n ho hn A (filter_subset ..)
  change (L:ℚ)*(capGap K-ε) ≤ (S.card:ℚ)
  linarith only [hs,hcard,hU,hreg]

#print axioms Erdos11.single_sift_cap

theorem one_failure_cap (K b C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬One n →
      let L := n.log2
      let M := 2^gapExponent (K+2)
      SingleResidue n (K+2) ∨
      (∃ W, SingleLow n L b (C*L) W ∧ K < W.card ∧ ∀ p ∈ W, 100000 < p) ∨
      (∃ Q, SingleBlockers n L b (C*L) Q ∧ L ≤ 2*M*Q.card ∧
        ∀ p ∈ Q, L.log2/(60*M)*L < p ∧ L.log2/(60*M)*L < orderOf (2 : ZMod p)^2) := by
  let d := capGap (K+2)
  have hd : 0 < d := capGap_pos _
  have he : 0 < d/8 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((single_sift_cap he (K+2) b C).and (one_sift_blockers he b))
  filter_upwards [eventually_ge_atTop (2^(max N 4))] with n hn
  intro ho hno
  by_cases hr : SingleResidue n (K+2)
  · exact .inl hr
  right
  let L := n.log2
  let M : ℕ := 2^gapExponent (K+2)
  have hpos := ((Nat.two_pow_pos _).trans_le hn).ne'
  have hl := (Nat.le_log2 hpos).mpr hn
  have h4 : 4 ≤ L := (le_max_right ..).trans hl
  obtain ⟨hs,hp⟩ := hN L ((le_max_left ..).trans hl)
  rcases hs n ho (Nat.log2_self_le hpos) hr with ⟨W,hw,hc⟩ | hs
  · have hw' (p : ℕ) (ph : p ∈ W) : Wieferich p := by
      obtain ⟨_,_,h⟩ := hw
      exact (h p ph).1
    obtain ⟨Z,hs,hz,hc',_⟩ := single_fiber hw'
    exact .inl ⟨Z,hw.mono hs,by omega,hz⟩
  obtain ⟨P,hP,hc⟩ := hp (C*L) n (Nat.le_mul_of_pos_left _ hC) ho (Nat.log2_self_le hpos) hno
  have ht (p : ℕ) (ph : p ∈ P) : L < squareOrder p := by
    obtain ⟨_,_,_,h⟩ := hP
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hC) (h p ph).1
  have hlog : 2 ≤ L.log2 := (Nat.le_log2 (by omega : L ≠ 0)).mpr h4
  obtain ⟨Q,hQ,htrim,hq⟩ := single_trim hP.1 hlog ht (60*M)
  refine .inr ⟨Q,hP.mono hQ,?_,hq⟩
  have hM : (0:ℚ) < M := by unfold M; positivity
  have hMd : (M:ℚ)*d = 1 := by
    simp only [M,d,capGap,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have hq' : 60*(M:ℚ)*P.card ≤ 60*M*Q.card + 15*(L:ℚ) := by exact_mod_cast htrim
  have hp' : (L:ℚ)*(d*3/4) ≤ P.card := by linarith only [hs,hc]
  have hbound : (L:ℚ) ≤ 2*M*(Q.card:ℚ) := by
    linarith only [mul_le_mul_of_nonneg_left hp' hM.le,hq',congrArg (fun t : ℚ => L*t) hMd]
  exact_mod_cast hbound

#print axioms Erdos11.one_failure_cap

section
variable {P : Finset ℕ} {L n b B : ℕ} {d : ℚ}

noncomputable def screenLine (P : Finset ℕ) (n L j : ℕ) : Finset ℕ := by
  classical
  exact (range L).filter fun i => ∀ p ∈ P, ¬pairShift (i,j) ≡ n [MOD p^2]

theorem screenLine_card (hp : OddPrimes P) (hw : LocalWindow P L d)
    {i j : ℕ} (hi : ∀ p ∈ P, ¬pairShift (i,j) ≡ n [MOD p^2]) :
    (L:ℚ)*d ≤ (screenLine P n L j).card := by
  classical
  let Q := P.filter fun p => ∃ t : ℕ, pairShift (t,j) ≡ n [MOD p^2]
  have ex : ∀ p ∈ Q, ∃ t : ℕ, pairShift (t,j) ≡ n [MOD p^2] :=
    fun _ h => (mem_filter.mp h).2
  choose! c hc using ex
  have exact_class (p : ℕ) (ph : p ∈ Q) (k : ℕ) :
      k ≡ c p [MOD squareOrder p] ↔ pairShift (k,j) ≡ n [MOD p^2] := by
    obtain ⟨hpr,ho⟩ := hp p (mem_filter.mp ph).1
    constructor
    · intro h
      exact (((pow_two_modEq_iff hpr ho _ _).mpr (h.add_right 1)).add_right _).trans (hc p ph)
    intro h
    exact Nat.ModEq.add_right_cancel' 1 ((pow_two_modEq_iff hpr ho _ _).mp
      (Nat.ModEq.add_right_cancel' (2^(j+1)) (h.trans (hc p ph).symm)))
  apply hw Q (filter_subset ..) c
  · intro h
    obtain ⟨p,ph,he⟩ := h i
    exact hi p (mem_filter.mp ph).1 ((exact_class p ph i).mp he)
  intro k hk
  by_cases h : ∀ p ∈ P, ¬ pairShift (k,j) ≡ n [MOD p^2]
  · exact .inl (mem_filter.mpr ⟨mem_range.mpr hk,h⟩)
  push Not at h
  obtain ⟨p,ph,he⟩ := h
  have hq : p ∈ Q := mem_filter.mpr ⟨ph,k,he⟩
  exact .inr ⟨p,hq,(exact_class p hq k).mpr he⟩

noncomputable def screenGrid (P : Finset ℕ) (n L : ℕ) :=
  (range L ×ˢ range L).filter fun z => z.1 ∈ screenLine P n L z.2

theorem screenGrid_card (hp : OddPrimes P) (hw : LocalWindow P L d) (hd : 0 ≤ d)
    (ho : Odd n) (he : ¬SquareCover (fun x : ℕ × ℕ => 2^x.1+2^x.2) P (pairTarget n)) :
    (L:ℚ)^2*d^2 ≤ (screenGrid P n L).card := by
  classical
  unfold SquareCover at he
  push Not at he
  obtain ⟨⟨i,j⟩,h⟩ := he
  have h0 (p : ℕ) (ph : p ∈ P) : ¬pairShift (j,i) ≡ n [MOD p^2] := by
    intro hc
    apply h p ph
    apply Nat.ModEq.cancel_left_of_coprime (hp p ph).2.pow.coprime_two_right
    rw [pairTarget,Nat.mul_div_cancel' (ho.add_odd (hp p ph).2.pow).two_dvd,
      mul_add,← pow_succ',← pow_succ', add_comm (2^(i+1))]
    exact Nat.modEq_add_modulus_iff.mpr hc
  let S := screenLine P n L i
  have hS : (L:ℚ)*d ≤ S.card := screenLine_card hp hw h0
  have hrow (k : ℕ) (hk : k ∈ S) : (L:ℚ)*d ≤ (screenLine P n L k).card := by
    apply screenLine_card (i:=i) hp hw
    intro p ph
    have h' := (mem_filter.mp hk).2 p ph
    simpa only [pairShift,add_comm (2^(i+1))] using h'
  calc
    _ = ((L:ℚ)*d)*((L:ℚ)*d) := by ring
    _ ≤ S.card*((L:ℚ)*d) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = ∑ _ ∈ S, ((L:ℚ)*d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, ((screenLine P n L k).card:ℚ) := sum_le_sum hrow
    _ ≤ ∑ k ∈ range L, ((screenLine P n L k).card:ℚ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (row_count (screenLine P n L) (fun _ _ hx => mem_range.mp (mem_filter.mp hx).1))

theorem regular_grid_sift
    (h : ∀ p : ℕ, p.Prime → Odd p → squareOrder p ≤ B → ¬Wieferich p → p ∈ P)
    (hw : ∀ z ∈ activeWieferichPairs n L b B, ∃ p ∈ P, p^2 ∣ n-pairShift z) :
    regularPairs n L b (screenGrid P n L) ⊆ siftPairs n L B := by
  classical
  intro z hz
  obtain ⟨hz,hreg⟩ := mem_regularPairs.mp hz
  obtain ⟨hm,hl⟩ := mem_filter.mp hz
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  have hx : pairShift z < n := by have := hreg 1 (by simp); omega
  refine mem_filter.mpr ⟨hm,mem_sift.mpr ⟨mem_range.mp hi,?_⟩⟩
  intro p hp ho ht he
  by_cases hv : Wieferich p
  · have hd := (Nat.modEq_iff_dvd' hx.le).mp he
    obtain ⟨q,qh,hdq⟩ := hw z (mem_activeWieferichPairs.mpr
      ⟨mem_range.mp hi,mem_range.mp hj,hx,⟨p,hv,ht,hd⟩,hreg⟩)
    exact (mem_filter.mp hl).2 q qh ((Nat.modEq_iff_dvd' hx.le).mpr hdq)
  exact (mem_filter.mp hl).2 p (h p hp ho ht hv) he

end

#print axioms Erdos11.screenLine_card
#print axioms Erdos11.screenGrid_card
#print axioms Erdos11.regular_grid_sift

theorem log2_allowance {e : ℚ} (he : 0 < e) (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, (D:ℚ) ≤ e * m.log2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((D:ℚ)/e)
  filter_upwards [eventually_ge_atTop (2^k)] with m hm
  have hl := (Nat.le_log2 ((Nat.two_pow_pos k).trans_le hm).ne').mpr hm
  rw [mul_comm]
  exact ((div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast hl))).le

#print axioms Erdos11.log2_allowance

theorem sift_off_progressions (K : ℕ) {ε : ℚ} (he : 0 < ε) (b C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n → ¬Obstructed 1 K n →
      (∃ W, LowWitnesses n L b (C*L) W ∧ K < W.card) ∨
        (L:ℚ)^2*((capGap K)^2-ε) ≤ (siftPairs n L (C*L)).card := by
  classical
  filter_upwards [regular_pair_loss he b,eventually_ge_atTop (capLength K C)] with L hL hL'
  intro n ho hn hg
  let B := C*L
  obtain ⟨W,hW,hcover,_⟩ := active_weight n L b B
  by_cases hbig : K < W.card
  · exact Or.inl ⟨W,hW,hbig⟩
  right
  obtain ⟨_,_,hW⟩ := hW
  let O := (range (2^B)).filter fun p => p.Prime ∧ Odd p ∧ squareOrder p ≤ B ∧ ¬Wieferich p
  let P := O ∪ W
  have hp : OddPrimes P := by
    intro p ph
    rcases mem_union.mp ph with h|h
    · exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
    exact ⟨(hW p h).1.1,(hW p h).1.2.1⟩
  have hb (p : ℕ) (ph : p ∈ P) : squareOrder p ≤ B := by
    rcases mem_union.mp ph with h|h
    · exact (mem_filter.mp h).2.2.2.1
    exact (hW p h).2.1
  have hcap (Q) (hQ : Q ⊆ P) (hqw : ∀ p ∈ Q, Wieferich p) : Q.card ≤ K := by
    apply le_trans _ (show W.card ≤ K by omega)
    apply card_le_card
    intro p ph
    exact (mem_union.mp (hQ ph)).resolve_left fun h => (mem_filter.mp h).2.2.2.2 (hqw p ph)
  have hno : ¬SquareCover (fun z : ℕ × ℕ => 2^z.1+2^z.2) P (pairTarget n) := by
    exact fun hc => hg (shifted_pair_obstructed ho hp hcap hc)
  have hl := screenGrid_card hp (WieferichCap.windows hp hcap hb hL') (capGap_pos K).le ho hno
  have hsub : regularPairs n L b (screenGrid P n L) ⊆ siftPairs n L B := by
    apply regular_grid_sift
    · intro p hp ho ht hn
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (order_range hp ho ht),hp,ho,ht,hn⟩)
    intro z hz
    obtain ⟨p,ph,hd⟩ := hcover z hz
    exact ⟨p,mem_union_right _ ph,hd⟩
  have ht := hL n ho hn (screenGrid P n L) (filter_subset ..)
  rw [Nat.cast_pow] at ht
  have hh : ((regularPairs n L b (screenGrid P n L)).card:ℚ) ≤ (siftPairs n L B).card :=
    Nat.cast_le.mpr (card_le_card hsub)
  change (L:ℚ)^2*(capGap K ^ 2-ε) ≤ ((siftPairs n L B).card:ℚ)
  linarith only [hl,ht,hh]

#print axioms Erdos11.sift_off_progressions

theorem pair_off_progressions (K : ℕ) (b C u v : ℕ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, Odd n → 2^(m^3) ≤ n → n ≤ 2^(64*m^3) → ¬Two n → ¬Obstructed 1 K n →
      (∃ W, LowWitnesses n (m^3) b (C*m^3) W ∧ K < W.card) ∨
      ∃ P, PairWitnesses n m b (C*m^3) u v P ∧
        (capGap K)^2/52 * (m:ℚ)^4 ≤ P.card := by
  have hpos := capGap_pos K
  let e := (capGap K)^2 / 4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨l,hl⟩ := eventually_atTop.mp (sift_off_progressions K he b C)
  filter_upwards [many_pair_witnesses_sift he b,eventually_ge_atTop l,eventually_ge_atTop 1,
    log2_allowance (by positivity : 0 < e/2) ((162+v^2+4*u)*26)] with m hm hm' hm0 hD
  intro n ho hn hu hno hg
  refine (hl (m^3) (hm'.trans (Nat.le_self_pow (by decide) _)) n ho hn hg).imp_right (fun hs => ?_)
  obtain ⟨P,hp,hc⟩ := hm _ u v (Nat.le_mul_of_pos_left _ hC) hD n ho hn hu hno
  refine ⟨P,hp,?_⟩
  rw [Nat.cast_pow] at hs
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (m:ℚ)^2)
  unfold e at hs hc
  linarith only [hs,hc]

#print axioms Erdos11.pair_off_progressions

theorem pair_failure_residues (K : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let T := n.log2
      Obstructed 1 K n ∨
      (∃ W, SquareMatching n T A W ∧ K < W.card ∧
        ∀ p ∈ W, Wieferich p ∧ squareOrder p ≤ 2*(A+1)*T) ∨
      ∃ P, SquareMatching n T A P ∧ c*(T:ℚ)^4 ≤ (P.card:ℚ)^3 ∧ ∀ p ∈ P,
        ¬p ∣ n ∧ A*T < squareOrder p ∧ A^3*T^4 < p^3 ∧
        A^3*T^2 < orderOf (2 : ZMod p)^3 := by
  let d := (capGap K)^2/52
  have hd : 0 < d := by have := capGap_pos K; unfold d; positivity
  refine ⟨d^3/16,by positivity,?_⟩
  intro A
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (pair_off_progressions K (A+2) (2*(A+1)) (3*A) (2*A) (by omega))
  filter_upwards [eventually_ge_atTop (2^((max 256 a)^3))] with n hn
  intro ho hno
  by_cases hg : Obstructed 1 K n
  · exact .inl hg
  right
  let T := n.log2
  obtain ⟨m,hm,hl,_,ht,_⟩ := cube_bracket (le_max_left ..) hn
  have hpos := (Nat.two_pow_pos _).trans_le hn
  have hlow : 2^(m^3) ≤ n := (Nat.le_log2 hpos.ne').mp hl
  have hhigh : n ≤ 2^(64*m^3) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht' : T ≤ 2*m^3 := by omega
  rcases ha m ((le_max_right ..).trans hm) n ho hlow hhigh hno hg with ⟨W,hw,hwc⟩|⟨P,hp,hc⟩
  · obtain ⟨hs,h⟩ := hw.matching hl ht'
    exact .inl ⟨W,hs,hwc,h⟩
  obtain ⟨hs,h⟩ := hp.matching hl ht'
  right
  refine ⟨P,hs,?_,h⟩
  calc
    _ ≤ d^3/16*(2*(m:ℚ)^3)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht') _) (by positivity)
    _ = (d*(m:ℚ)^4)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hc _

#print axioms Erdos11.pair_failure_residues

private theorem noPairClass {K n : ℕ} (hK : K < 1821) : ¬Obstructed 1 K n :=
  fun h => hK.not_ge h.lower.1

theorem sift_or_many {K : ℕ} (hK : K < 1821) {ε : ℚ} (he : 0 < ε) (b C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n →
      (∃ W, LowWitnesses n L b (C*L) W ∧ K < W.card) ∨
        (L:ℚ)^2*((capGap K)^2-ε) ≤ (siftPairs n L (C*L)).card := by
  filter_upwards [sift_off_progressions K he b C] with L h
  exact fun n ho hn => h n ho hn (noPairClass hK)

#print axioms Erdos11.sift_or_many

theorem pair_failure_cap {K : ℕ} (hK : K < 1821) (b C u v : ℕ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, Odd n → 2^(m^3) ≤ n → n ≤ 2^(64*m^3) → ¬Two n →
      (∃ W, LowWitnesses n (m^3) b (C*m^3) W ∧ K < W.card) ∨
      ∃ P, PairWitnesses n m b (C*m^3) u v P ∧
        (capGap K)^2/52 * (m:ℚ)^4 ≤ P.card := by
  filter_upwards [pair_off_progressions K b C u v hC] with m h
  exact fun n ho hn hu hf => h n ho hn hu hf (noPairClass hK)

#print axioms Erdos11.pair_failure_cap

theorem pair_many_all {K : ℕ} (hK : K < 1821) :
    ∃ c : ℚ, 0 < c ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let T := n.log2
      (∃ W, SquareMatching n T A W ∧ K < W.card ∧
        ∀ p ∈ W, Wieferich p ∧ squareOrder p ≤ 2*(A+1)*T) ∨
      ∃ P, SquareMatching n T A P ∧ c*(T:ℚ)^4 ≤ (P.card:ℚ)^3 ∧ ∀ p ∈ P,
        ¬p ∣ n ∧ A*T < squareOrder p ∧ A^3*T^4 < p^3 ∧
        A^3*T^2 < orderOf (2 : ZMod p)^3 := by
  obtain ⟨c,hc,ha⟩ := pair_failure_residues K
  refine ⟨c,hc,fun A => ?_⟩
  filter_upwards [ha A] with n h
  exact fun ho hf => (h ho hf).resolve_left (noPairClass hK)

#print axioms Erdos11.pair_many_all

end Erdos11
end
