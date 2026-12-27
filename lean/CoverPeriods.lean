module

public import BoundedCovers

@[expose] public section
open Finset
namespace Erdos11

private theorem period_factor_source {P : Finset ℕ} {q j : ℕ} (hp : OddPrimes P)
    (hq : Nat.Prime q) (hj : j < (coverPeriod P).factorization q) :
    ∃ p ∈ P, q^(j+1) ∣ squareOrder p := by
  induction P using Finset.induction_on with
  | empty =>
    rw [coverPeriod,lcm_empty,Nat.factorization_one,Finsupp.zero_apply] at hj
    exact (Nat.not_lt_zero _ hj).elim
  | @insert p P _ ih =>
    have h := hp p (mem_insert_self ..)
    have ht := (squareOrder_pos h.1 h.2).ne'
    have ha : OddPrimes P := fun _ h => hp _ (mem_insert_of_mem h)
    have hD : P.lcm squareOrder ≠ 0 := (coverPeriod_positive ha).ne'
    change j < ((insert p P).lcm squareOrder).factorization q at hj
    rw [lcm_insert,lcm_eq_nat_lcm,Nat.factorization_lcm ht hD,Finsupp.sup_apply,lt_sup_iff] at hj
    rcases hj with hj|hj
    · exact ⟨p,mem_insert_self ..,(hq.pow_dvd_iff_le_factorization ht).mpr hj⟩
    obtain ⟨r,hr,hd⟩ := ih ha hj
    exact ⟨r,mem_insert_of_mem hr,hd⟩

theorem tuple_period_saturation {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r) :
    (∑ q ∈ (coverPeriod P).primeFactors, (coverPeriod P).factorization q * (q-1)) < P.card := by
  let D := coverPeriod P
  let sites (q : ℕ) := (range (D.factorization q)).image fun i => (q,i)
  let Z := D.primeFactors.biUnion sites
  have hd : (D.primeFactors : Set ℕ).PairwiseDisjoint sites := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    exact hne (congrArg Prod.fst he.symm)
  have he : (∑ z ∈ Z, (z.1-1)) =
      ∑ q ∈ D.primeFactors, D.factorization q * (q-1) := by
    unfold Z
    rw [sum_biUnion hd]
    refine sum_congr rfl (fun q _ => ?_)
    unfold sites
    rw [sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    simp [sum_const]
  rw [← he]
  by_cases hz : Z.Nonempty
  · refine (tuple_saturation hp hc Z hz ?_).trans_le (card_le_card (filter_subset ..))
    intro z h
    obtain ⟨q,hq,hj⟩ := mem_biUnion.mp h
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    have h := Nat.prime_of_mem_primeFactors hq
    exact ⟨h,period_factor_source hp h (mem_range.mp hj')⟩
  rw [not_nonempty_iff_eq_empty.mp hz,sum_empty]
  obtain ⟨p,ph,_⟩ := hc.1 (fun _ => 0)
  exact card_pos.mpr ⟨p,ph⟩

def periodCharge (D q : ℕ) : ℕ := D.factorization q * (q-1) - (if q = 2 then 0 else 1)

def periodCost (D : ℕ) : ℕ := ∑ q ∈ D.primeFactors, periodCharge D q

private theorem period_factor_pos {D q : ℕ} (hq : q ∈ D.primeFactors) :
    0 < D.factorization q := by
  obtain ⟨h,hd,hD⟩ := Nat.mem_primeFactors.mp hq
  exact h.factorization_pos_of_dvd hD hd

theorem minimal_period_cost {P : Finset ℕ} {r : ℕ → ℕ} {K k : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r) :
    periodCost (coverPeriod P) < K := by
  classical
  let D := coverPeriod P
  let U := P.filter fun p => ¬Wieferich p
  have hs : U ⊆ D.primeFactors := by
    intro p ph
    obtain ⟨pm,hn⟩ := mem_filter.mp ph
    obtain ⟨h,ho⟩ := hp p pm
    have hd : p ∣ squareOrder p := (dvd_mul_right p _).trans (ordinary_order_dvd h ho hn)
    exact Nat.mem_primeFactors.mpr ⟨h,hd.trans (dvd_lcm (f:=squareOrder) pm),
      (coverPeriod_positive hp).ne'⟩
  have he : (∑ q ∈ D.primeFactors, if q ∈ U then 1 else 0) = U.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  have hsum : periodCost D + U.card ≤
      ∑ q ∈ D.primeFactors, D.factorization q * (q-1) := by
    rw [periodCost,← he,← sum_add_distrib]
    refine sum_le_sum fun q qh => ?_
    unfold periodCharge
    by_cases h : q ∈ U
    · have hne : q ≠ 2 := by
        have hodd := Nat.odd_iff.mp (hp q (mem_filter.mp h).1).2
        omega
      have hpos := Nat.mul_pos (period_factor_pos qh)
        (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors qh).one_lt)
      rw [ite_eq_right hne,ite_eq_left h]
      omega
    rw [ite_eq_right h,add_zero]
    exact Nat.sub_le ..
  have hcard : (P.filter Wieferich).card + U.card = P.card := card_filter_add_card_filter_not _
  have hW : (P.filter Wieferich).card ≤ K :=
    hw _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have hh := hsum.trans_lt (tuple_period_saturation hp hc)
  exact Nat.lt_of_add_lt_add_right (hh.trans_le (hcard.symm.le.trans (Nat.add_le_add_right hW _)))

#print axioms Erdos11.tuple_period_saturation
#print axioms Erdos11.minimal_period_cost

private theorem large_digit {q : ℕ} (hq : 4 ≤ q) : q ≤ 2^(q-2) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [show q+1-2=q-2+1 by omega,pow_succ]
    omega

private theorem bound_digit {D q : ℕ} (hq : q ∈ D.primeFactors) (hne : q ≠ 3) :
    q^D.factorization q ≤ 2^periodCharge D q := by
  by_cases h : q = 2
  · subst q
    simp [periodCharge]
  have hq' := (Nat.prime_of_mem_primeFactors hq).two_le
  have hq4 : 4 ≤ q := by omega
  have he := period_factor_pos hq
  calc
    _ ≤ (2^(q-2))^D.factorization q :=
      Nat.pow_le_pow_left (large_digit hq4) _
    _ ≤ _ := by
      rw [← pow_mul,mul_comm (q-2),periodCharge,ite_eq_right h]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [show q-1=q-2+1 by omega,Nat.mul_succ]
      omega

private theorem bound_three {D : ℕ} (h : 3 ∈ D.primeFactors) :
    2 * 3^D.factorization 3 ≤ 3 * 2^periodCharge D 3 := by
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (period_factor_pos h).ne'
  rw [periodCharge,he,ite_eq_right (by decide : 3 ≠ 2),
    show (e+1)*(3-1)-1=2*e+1 by omega,pow_succ,pow_succ,pow_mul]
  have hle := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) e
  omega

theorem periodCost_bound {D : ℕ} (hD : D ≠ 0) : 2*D ≤ 3*2^periodCost D := by
  have hv (S : Finset ℕ) (hs : S ⊆ D.primeFactors) (hne : 3 ∉ S) :
      (∏ q ∈ S, q^D.factorization q) ≤ 2^(∑ q ∈ S, periodCharge D q) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun q hq => bound_digit (hs hq) (fun h => hne (h ▸ hq))
  unfold periodCost
  have he := Nat.prod_primeFactors_pow_factorization hD
  by_cases hh : 3 ∈ D.primeFactors
  · rw [← prod_erase_mul _ _ hh] at he
    have h := Nat.mul_le_mul (hv (D.primeFactors.erase 3) (erase_subset ..) (notMem_erase _ _)) (bound_three hh)
    rw [← sum_erase_add _ _ hh,pow_add]
    calc
      _ = (∏ q ∈ D.primeFactors.erase 3, q ^ D.factorization q) * (2 * 3 ^ D.factorization 3) := by
        rw [mul_left_comm,← he]
      _ ≤ _ := h
      _ = _ := by ring
  have h := hv _ (Subset.refl _) hh
  omega

def periodEnvelope (K : ℕ) : ℕ :=
  ∏ q ∈ (Icc 2 (K+1)).filter Nat.Prime, q^(K/(q-1))

theorem periodEnvelope_pos (K : ℕ) : 0 < periodEnvelope K :=
  prod_pos fun _ h => pow_pos (mem_filter.mp h).2.pos _

theorem periodCost_dvd {D K : ℕ} (hD : D ≠ 0) (hc : periodCost D < K) :
    D ∣ periodEnvelope K := by
  have he (q : ℕ) (hq : q ∈ D.primeFactors) : D.factorization q * (q-1) ≤ K := by
    have h := (single_le_sum (f:=periodCharge D) (fun _ _ => Nat.zero_le _) hq).trans_lt hc
    unfold periodCharge at h
    split at h <;> omega
  have hs : D.primeFactors ⊆ (Icc 2 (K+1)).filter Nat.Prime := by
    intro q hq
    have h := Nat.prime_of_mem_primeFactors hq
    have hle := (Nat.le_mul_of_pos_left _ (period_factor_pos hq)).trans (he q hq)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le,by omega⟩,h⟩
  refine (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hD)).trans
    ((prod_dvd_prod_of_dvd _ _ ?_).trans (prod_dvd_prod_of_subset _ _ _ hs))
  intro q hq
  exact pow_dvd_pow _ ((Nat.le_div_iff_mul_le
    (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt)).mpr (he q hq))

theorem minimal_period_bound {P : Finset ℕ} {r : ℕ → ℕ} {K k : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r) :
    2*coverPeriod P ≤ 3*2^(K-1) ∧ coverPeriod P < 2^K ∧ coverPeriod P ∣ periodEnvelope K := by
  have h := minimal_period_cost hp hw hc
  have hD := (coverPeriod_positive hp).ne'
  have he := (periodCost_bound hD).trans (Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show periodCost (coverPeriod P) ≤ K-1 by omega)))
  refine ⟨he,?_,periodCost_dvd hD h⟩
  have hpow : 2^K = 2^(K-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ K)]
  have hpos := Nat.two_pow_pos (K-1)
  omega

#print axioms Erdos11.periodCost_bound
#print axioms Erdos11.periodCost_dvd
#print axioms Erdos11.periodEnvelope_pos
#print axioms Erdos11.minimal_period_bound

end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11

private abbrev SiteSlot := Σ _ : ℕ × ℕ, ℕ

private theorem site_matching {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r) (Z : Finset (ℕ × ℕ))
    (hz : ∀ z ∈ Z, z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p) :
    let T : Finset SiteSlot := Z.sigma (fun z => range (z.1-1))
    ∃ f : ↥T → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ P ∧ i.val.1.1^(i.val.1.2+1) ∣ squareOrder (f i) := by
  classical
  let T : Finset SiteSlot := Z.sigma (fun z => range (z.1-1))
  let G (i : ↥T) := P.filter fun p => i.val.1.1^(i.val.1.2+1) ∣ squareOrder p
  have cond (S : Finset ↥T) : S.card ≤ (S.biUnion G).card := by
    let U := S.image (fun i => i.val.1)
    have hs : U ⊆ Z := by
      intro z h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (mem_sigma.mp i.property).1
    have hl : S.card ≤ ∑ z ∈ U, (z.1-1) := by
      have he : S.image Subtype.val ⊆ U.sigma (fun z => range (z.1-1)) := by
        intro i h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact mem_sigma.mpr ⟨mem_image_of_mem (fun i : ↥T => i.val.1) hi,
          (mem_sigma.mp i.property).2⟩
      have hh := card_le_card he
      rw [card_image_of_injective _ Subtype.val_injective,card_sigma] at hh
      simpa only [card_range] using hh
    by_cases hh : U.Nonempty
    · refine (hl.trans (tuple_saturation hp hc U hh (fun _ h => hz _ (hs h))).le).trans
        (card_le_card ?_)
      intro p h
      obtain ⟨ph,z,zh,hz⟩ := mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp zh
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ph,hz⟩⟩
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hl
    exact hl.trans (Nat.zero_le _)
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' G).mp cond
  exact ⟨f,hf,fun i => mem_filter.mp (hm i)⟩

theorem tuple_weighted_saturation {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r)
    (A : ℕ → ℕ → ℚ) (B : ℕ → ℚ) (hn : ∀ p ∈ P, 0 ≤ B p)
    (hle : ∀ p ∈ P, ∀ q j : ℕ, q.Prime → q^(j+1) ∣ squareOrder p → A q j ≤ B p) :
    let D := coverPeriod P
    (∑ q ∈ D.primeFactors, ∑ j ∈ range (D.factorization q), ((q-1:ℕ) : ℚ) * A q j)
      ≤ ∑ p ∈ P, B p := by
  classical
  let D := coverPeriod P
  let sites (q : ℕ) := (range (D.factorization q)).image fun j => (q,j)
  let Z := D.primeFactors.biUnion sites
  have hd : (D.primeFactors : Set ℕ).PairwiseDisjoint sites := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    exact hne (congrArg Prod.fst he.symm)
  have hz (z : ℕ × ℕ) (h : z ∈ Z) :
      z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p := by
    obtain ⟨q,hq,hj⟩ := mem_biUnion.mp h
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    have h := Nat.prime_of_mem_primeFactors hq
    exact ⟨h,period_factor_source hp h (mem_range.mp hj')⟩
  let T : Finset SiteSlot := Z.sigma (fun z => range (z.1-1))
  let C (i : SiteSlot) := A i.1.1 i.1.2
  have he : (∑ i ∈ T, C i) =
      ∑ q ∈ D.primeFactors, ∑ j ∈ range (D.factorization q), ((q-1:ℕ):ℚ) * A q j := by
    unfold T Z
    rw [sum_sigma,sum_biUnion hd]
    refine sum_congr rfl (fun q _ => ?_)
    unfold sites
    rw [sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    simp only [C,sum_const,card_range,nsmul_eq_mul]
  obtain ⟨f,hf,hm⟩ := site_matching hp hc Z hz
  dsimp only
  rw [← he,← sum_attach]
  calc
    _ ≤ ∑ i ∈ T.attach, B (f i) := by
      refine sum_le_sum (fun i _ => ?_)
      exact hle _ (hm i).1 _ _ (hz _ (mem_sigma.mp i.property).1).1 (hm i).2
    _ ≤ _ := by
      rw [← sum_image hf.injOn]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p ph
        obtain ⟨i,_,rfl⟩ := mem_image.mp ph
        exact (hm i).1
      exact fun p ph _ => hn p ph

#print axioms Erdos11.tuple_weighted_saturation

end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11

def digitBits (q : ℕ) := (q-1).log2+1

def digitWeight (c H q j : ℕ) : ℚ :=
  max 1 ((c:ℚ)-c*H/(q:ℚ)^(j+1))

def digitLoss (c H q : ℕ) : ℕ :=
  if q ≤ 8*c then
    (Nat.log q H+1)*(c*digitBits q-(q-1)) + c + (if q = 2 then 0 else c)
  else 0

def totalLoss (c H : ℕ) : ℕ :=
  ∑ q ∈ (Icc 2 (8*c)).filter Nat.Prime, digitLoss c H q

private theorem bits_le {q : ℕ} (hq : 1 < q) : digitBits q ≤ q-1 :=
  (Nat.log2_lt (by omega : q-1 ≠ 0)).mpr Nat.lt_two_pow_self

private theorem big_bits {c q : ℕ} (hc : c = 4 ∨ c = 8) (hq : 8*c < q) :
    c*(digitBits q+1) ≤ q-1 := by
  have hh : q-1 ≠ 0 := by omega
  let b := if c = 4 then 5 else 6
  have hb : 2^b ≤ q-1 := by
    unfold b
    split <;> omega
  have hb' : c*(b+2) ≤ 2^b := by
    unfold b
    rcases hc with rfl | rfl <;> decide
  have ht (k : ℕ) (hk : b ≤ k) : c*(k+2) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => exact hb'
    | succ k hk ih =>
      rw [pow_succ,show k+1+2=k+2+1 by omega,Nat.mul_succ]
      have : c ≤ c*(k+2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  exact (ht _ ((Nat.le_log2 hh).mpr hb)).trans ((Nat.le_log2 hh).mp le_rfl)

private theorem digit_head (c H q e : ℕ) :
    (↑((q-1)*e:ℕ):ℚ) ≤ ∑ j ∈ range e, ((q-1:ℕ):ℚ)*digitWeight c H q j := by
  calc
    _ = ∑ _j ∈ range e, ((q-1:ℕ):ℚ)*1 := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,mul_one,mul_comm]
    _ ≤ _ := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)

private theorem digit_tail {q : ℕ} (hq : 1 < q) (c H b n : ℕ) :
    (↑(c*(q-1)*n:ℕ):ℚ) + c*H/(q:ℚ)^(b+n) ≤
      (∑ j ∈ range n, ((q-1:ℕ):ℚ)*digitWeight c H q (b+j)) + c*H/(q:ℚ)^b := by
  have hq' : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left
      (show (c:ℚ)-c*H/(q:ℚ)^(b+n+1) ≤ digitWeight c H q (b+n) from le_max_right ..)
      (Nat.cast_nonneg (α:=ℚ) (q-1))
    have he : ((q-1:ℕ):ℚ)*(c*H/(q:ℚ)^(b+n+1)) =
        c*H/(q:ℚ)^(b+n)-c*H/(q:ℚ)^(b+n+1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,pow_succ]
      field_simp
    rw [mul_sub,he] at h
    rw [Nat.mul_succ,Nat.cast_add,Nat.cast_mul c (q-1),sum_range_succ,← add_assoc b n 1]
    linarith only [h,ih]

private theorem digit_suffix {q : ℕ} (hq : 1 < q) (c H n : ℕ) :
    let b := Nat.log q H+1
    (↑(c*digitBits q*n:ℕ):ℚ) ≤
      (∑ j ∈ range n, ((q-1:ℕ):ℚ)*digitWeight c H q (b+j)) + c := by
  let b := Nat.log q H+1
  have h := digit_tail hq c H b n
  have hn : H ≤ q^b := (Nat.lt_pow_succ_log_self hq H).le
  have hh : (c:ℚ)*H/(q:ℚ)^b ≤ c := by
    rw [div_le_iff₀ (by exact_mod_cast pow_pos (show 0 < q by omega) b)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have hle : c*digitBits q*n ≤ c*(q-1)*n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bits_le hq))
  exact ((Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right (by positivity))).trans
    (h.trans (add_le_add_right hh _))

private theorem digit_prefix {b e : ℕ} (he : e ≤ b) (c H q : ℕ) :
    (↑(c*digitBits q*e:ℕ):ℚ) ≤
      (∑ j ∈ range e, ((q-1:ℕ):ℚ)*digitWeight c H q j) +
        ↑(b*(c*digitBits q-(q-1)) : ℕ) := by
  have h : c*digitBits q*e ≤ (q-1)*e + b*(c*digitBits q-(q-1)) := by
    have hh : c*digitBits q ≤ (q-1)+(c*digitBits q-(q-1)) := by omega
    refine (Nat.mul_le_mul_right e hh).trans ?_
    rw [add_mul,mul_comm (c*digitBits q-(q-1))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add]
  exact add_le_add_left (digit_head c H q e) _

theorem digit_cost {q e c : ℕ} (hq : 1 < q) (he : 0 < e) (hc : c = 4 ∨ c = 8) (H : ℕ) :
    (↑(c*digitBits q*e:ℕ):ℚ) + ↑(if q = 2 then 0 else c : ℕ) ≤
      (∑ j ∈ range e, ((q-1:ℕ):ℚ)*digitWeight c H q j) + ↑(digitLoss c H q) := by
  by_cases h : q ≤ 8*c
  · let b := Nat.log q H+1
    rw [digitLoss,ite_eq_left h,Nat.cast_add,Nat.cast_add]
    rcases le_total e b with hle|hle
    · have hl := digit_prefix hle c H q
      linarith only [hl,Nat.cast_nonneg (α:=ℚ) c]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
    have hpre := digit_prefix (le_refl b) c H q
    have hsuf := digit_suffix hq c H n
    rw [Nat.mul_add,Nat.cast_add,sum_range_add]
    linarith only [hpre,hsuf]
  rw [digitLoss,ite_eq_right h,Nat.cast_zero,add_zero,← Nat.cast_add]
  refine (Nat.cast_le.mpr ?_).trans (digit_head c H q e)
  have hle := Nat.mul_le_mul_right e (big_bits hc (lt_of_not_ge h))
  rw [Nat.mul_succ,add_mul] at hle
  have : c ≤ c*e := Nat.le_mul_of_pos_right c he
  split <;> omega

theorem totalLoss_small : totalLoss 4 273 = 239 := by decide +kernel
theorem totalLoss_large : totalLoss 8 2548 = 1176 := by decide +kernel

#print axioms Erdos11.digit_cost
#print axioms Erdos11.totalLoss_small
#print axioms Erdos11.totalLoss_large

end Erdos11
end

@[expose] public section
open Finset
open scoped Classical
namespace Erdos11

def periodBits (D : ℕ) : ℕ :=
  ∑ q ∈ D.primeFactors, digitBits q * D.factorization q

theorem periodBits_bound {D : ℕ} (hD : D ≠ 0) : D ≤ 2^periodBits D := by
  unfold periodBits
  rw [← prod_pow_eq_pow_sum]
  refine (Nat.prod_primeFactors_pow_factorization hD).le.trans (prod_le_prod ?_)
  intro q hq
  rw [pow_mul]
  have h := Nat.lt_log2_self (n:=q-1)
  exact Nat.pow_le_pow_left (by unfold digitBits; omega) _

private theorem loss_bound (c H D : ℕ) :
    (∑ q ∈ D.primeFactors, (digitLoss c H q:ℚ)) ≤ (totalLoss c H:ℚ) := by
  unfold totalLoss
  rw [Nat.cast_sum]
  let U := D.primeFactors.filter fun q => q ≤ 8*c
  have he : (∑ q ∈ U, (digitLoss c H q:ℚ)) =
      ∑ q ∈ D.primeFactors, (digitLoss c H q:ℚ) := by
    unfold U
    rw [sum_filter]
    refine sum_congr rfl (fun q _ => ?_)
    by_cases h : q ≤ 8*c
    · rw [ite_eq_left h]
    rw [ite_eq_right h,digitLoss,ite_eq_right h,Nat.cast_zero]
  rw [← he]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q h
    obtain ⟨hq,hle⟩ := mem_filter.mp h
    have hp := Nat.prime_of_mem_primeFactors hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩
  exact fun _ _ _ => Nat.cast_nonneg _

private theorem ordinary_credit {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ) :
    ((P.filter (fun p => ¬Wieferich p)).card:ℚ)*c ≤
      ∑ q ∈ (coverPeriod P).primeFactors, (↑(if q = 2 then 0 else c : ℕ):ℚ) := by
  let U := P.filter fun p => ¬Wieferich p
  have hs : U ⊆ (coverPeriod P).primeFactors := by
    intro p ph
    obtain ⟨pm,hn⟩ := mem_filter.mp ph
    obtain ⟨h,ho⟩ := hp p pm
    have hd : p ∣ squareOrder p := (dvd_mul_right p _).trans (ordinary_order_dvd h ho hn)
    exact Nat.mem_primeFactors.mpr ⟨h,hd.trans (dvd_lcm (f:=squareOrder) pm),
      (coverPeriod_positive hp).ne'⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
  have he : ((U.card:ℚ)*c) = ∑ _p ∈ U, (c:ℚ) := by rw [sum_const,nsmul_eq_mul]
  rw [he]
  refine sum_le_sum (fun p ph => ?_)
  have ho := Nat.odd_iff.mp (hp p (mem_filter.mp ph).1).2
  rw [ite_eq_right (by omega : p ≠ 2)]

theorem weighted_period_estimate {P : Finset ℕ} {r : ℕ → ℕ} {k K c H : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r)
    (hscale : c = 4 ∨ c = 8) (g : ℕ → ℚ)
    (hlim : ∀ p ∈ P, Wieferich p → g p ≤ (c:ℚ)-1 ∧ g p ≤ (c:ℚ)*H/squareOrder p) :
    (c:ℚ)*periodBits (coverPeriod P) + ∑ p ∈ P.filter Wieferich, g p ≤
      (c:ℚ)*K + totalLoss c H := by
  let D := coverPeriod P
  let B (p : ℕ) : ℚ := (c:ℚ) - (if Wieferich p then g p else 0)
  have hpos : 1 ≤ (c:ℚ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hb (p : ℕ) (ph : p ∈ P) : 1 ≤ B p := by
    unfold B
    split
    · next h => linarith only [(hlim p ph h).1]
    exact by simpa using hpos
  have hd (p : ℕ) (ph : p ∈ P) (q j : ℕ) (hq : q.Prime)
      (hv : q^(j+1) ∣ squareOrder p) : digitWeight c H q j ≤ B p := by
    refine max_le (hb p ph) (sub_le_sub_left ?_ _)
    by_cases h : Wieferich p
    · rw [ite_eq_left h]
      have hle := Nat.le_of_dvd (squareOrder_pos (hp p ph).1 (hp p ph).2) hv
      have hq' : 0 < (q:ℚ) := by exact_mod_cast hq.pos
      exact (hlim p ph h).2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast hle))
    rw [ite_eq_right h]
    positivity
  have hh := tuple_weighted_saturation hp hc (digitWeight c H) B
    (fun p ph => zero_le_one.trans (hb p ph)) hd
  have hl := sum_le_sum (s:=D.primeFactors) fun q hq =>
    digit_cost (Nat.prime_of_mem_primeFactors hq).one_lt
      ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
        (coverPeriod_positive hp).ne' (Nat.dvd_of_mem_primeFactors hq)) hscale H
  rw [sum_add_distrib,sum_add_distrib] at hl
  have ht := hl.trans (add_le_add hh (loss_bound c H D))
  have hsum : (∑ q ∈ D.primeFactors, (↑(c*digitBits q*D.factorization q:ℕ):ℚ)) =
      (c:ℚ)*periodBits D := by
    rw [periodBits,Nat.cast_sum,mul_sum]
    exact sum_congr rfl (fun _ _ => by rw [mul_assoc,Nat.cast_mul])
  have he : (∑ p ∈ P, B p) = (P.card:ℚ)*c - ∑ p ∈ P.filter Wieferich, g p := by
    unfold B
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter]
  rw [hsum,he] at ht
  have hcard : ((P.filter Wieferich).card:ℚ)+(P.filter (fun p => ¬Wieferich p)).card = P.card :=
    by exact_mod_cast card_filter_add_card_filter_not (s:=P) Wieferich
  have hW : ((P.filter Wieferich).card:ℚ) ≤ K := by
    exact_mod_cast hw _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  linarith only [ht,ordinary_credit hp c,congrArg (fun x : ℚ => x*c) hcard,
    mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α:=ℚ) c)]

#print axioms Erdos11.periodBits_bound
#print axioms Erdos11.weighted_period_estimate
end Erdos11
end

@[expose] public section
open Finset
open scoped Classical
namespace Erdos11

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

theorem single_period_bits {P : Finset ℕ} {r : ℕ → ℕ} {k K : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r) :
    periodBits (coverPeriod P) + 123 ≤ K := by
  obtain ⟨c,he⟩ := (square_cover_iff_exponent_cover hp).mp
    ⟨r,tuple_one_iff.mp (tuple_cover_mono hp hc.1 (Nat.zero_le _))⟩
  have hl := mass_needed_for_cover hp he
  let g := fun p => 1092 * (1 / (squareOrder p : ℚ))
  have hh : ∀ p ∈ P, Wieferich p →
      g p ≤ ((4:ℕ):ℚ) - 1 ∧ g p ≤ ((4:ℕ):ℚ)*(273:ℕ)/squareOrder p := by
    intro p _ h
    have ht : (364:ℚ) ≤ squareOrder p := by exact_mod_cast (show 364 ≤ squareOrder p from wieferich_order_lower h)
    have hpos : (0:ℚ) < squareOrder p := by linarith only [ht]
    unfold g
    norm_num
    constructor
    · rw [← div_eq_mul_inv,div_le_iff₀ hpos]
      linarith only [ht]
    exact le_of_eq (by ring)
  have h := weighted_period_estimate hp hw hc (Or.inl rfl) g hh
  rw [totalLoss_small] at h
  unfold g at h
  rw [← mul_sum] at h
  unfold wieferichMass at hl
  norm_num at h hl
  have hlt : (periodBits (coverPeriod P):ℚ) + 122 < K := by linarith only [hl,h]
  exact_mod_cast (show (periodBits (coverPeriod P):ℚ) + 122 < K from hlt)

theorem pair_period_bits {P : Finset ℕ} {r : ℕ → ℕ} {k K : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+2) P r) :
    periodBits (coverPeriod P) + 1446 ≤ K := by
  have hl := Diagonal.adjusted_budget hp (tuple_two_iff.mp (tuple_cover_mono hp hc.1 (by omega : 1 ≤ k+1)))
  let g := fun p => 2548 * (∑ i ∈ range 8, Diagonal.weight p (r p) i)
  have hh : ∀ p ∈ P, Wieferich p →
      g p ≤ ((8:ℕ):ℚ)-1 ∧ g p ≤ ((8:ℕ):ℚ)*(2548:ℕ)/squareOrder p := by
    intro p _ h
    have ht : (∑ i ∈ range 8, Diagonal.weight p (r p) i) ≤ 1/364 :=
      Diagonal.weight_bound h (r p)
    have ht' : (∑ i ∈ range 8, Diagonal.weight p (r p) i) ≤
        ∑ _i ∈ range 8, (1 / (squareOrder p : ℚ)) := by
      refine sum_le_sum fun i _ => ?_
      unfold Diagonal.weight
      split <;> first | exact le_rfl | positivity
    rw [sum_const,card_range,nsmul_eq_mul] at ht'
    unfold g
    constructor
    · norm_num
      linarith only [ht]
    refine (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℚ) ≤ 2548)).trans_eq ?_
    push_cast
    ring
  have h := weighted_period_estimate hp hw hc (Or.inr rfl) g hh
  rw [totalLoss_large] at h
  unfold g at h
  rw [← mul_sum] at h
  norm_num at h hl
  have hlt : (periodBits (coverPeriod P):ℚ) + 1445 < K := by linarith only [hl,h]
  exact_mod_cast (show (periodBits (coverPeriod P):ℚ) + 1445 < K from hlt)

theorem minimal_cover_period_saving {P : Finset ℕ} {r : ℕ → ℕ} {k K : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r) :
    coverPeriod P * 2^(if k = 0 then 123 else 1446) ≤ 2^K := by
  have h : periodBits (coverPeriod P) + (if k = 0 then 123 else 1446) ≤ K := by
    cases k with
    | zero => exact single_period_bits hp hw hc
    | succ k => exact pair_period_bits hp hw hc
  refine (Nat.mul_le_mul_right _ (periodBits_bound (coverPeriod_positive hp).ne')).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

#print axioms Erdos11.single_period_bits
#print axioms Erdos11.pair_period_bits
#print axioms Erdos11.minimal_cover_period_saving

end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11

local instance (p : ℕ) : Decidable (Wieferich p) := by
  unfold Wieferich
  infer_instance

def squareSupport (M : ℕ) : Finset ℕ :=
  M.primeFactors.filter fun p => Odd p ∧ p^2 ∣ M

def periodTable (k K D M : ℕ) : Prop :=
  ∃ W ∈ ((squareSupport M).filter Wieferich).powerset, W.card ≤ K ∧
    ∃ a ∈ range M, ∀ e : Fin k → Fin D,
      ∃ p ∈ ((squareSupport M).filter fun p => ¬Wieferich p) ∪ W,
        powerSum (fun i => (e i).val) ≡ a [MOD p^2]

instance (k K D M : ℕ) : Decidable (periodTable k K D M) := by
  unfold periodTable
  infer_instance

theorem periodTable.sound {k K D M : ℕ} (hD : 0 < D) (hM : M ∣ 2^D-1)
    (h : periodTable k K D M) :
    ∃ P, OddPrimes P ∧ WieferichCap P K ∧ coverPeriod P ∣ D ∧
      ∃ a : ℕ, a < M ∧ tupleCover k P (fun _ => a) := by
  obtain ⟨W,hw,hk,a,ha,hg⟩ := h
  let P := ((squareSupport M).filter fun p => ¬Wieferich p) ∪ W
  have hs : P ⊆ squareSupport M := by
    intro p ph
    rcases mem_union.mp ph with h|h
    · exact (mem_filter.mp h).1
    exact (mem_filter.mp (mem_powerset.mp hw h)).1
  have hp : OddPrimes P := fun _ h =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (hs h)).1,(mem_filter.mp (hs h)).2.1⟩
  have hc : WieferichCap P K := by
    intro U hu h
    refine (card_le_card ?_).trans hk
    intro p ph
    exact (mem_union.mp (hu ph)).resolve_left (fun hh => (mem_filter.mp hh).2 (h _ ph))
  have hd (p : ℕ) (ph : p ∈ P) : squareOrder p ∣ D :=
    (order_dvd_mersenne _ _).mpr (((mem_filter.mp (hs ph)).2.2).trans hM)
  refine ⟨P,hp,hc,Finset.lcm_dvd hd,a,mem_range.mp ha,?_⟩
  intro e
  let f : Fin k → Fin D := fun i => ⟨e i % D,Nat.mod_lt _ hD⟩
  obtain ⟨p,ph,he⟩ := hg f
  refine ⟨p,ph,Nat.ModEq.trans ?_ he⟩
  rw [← ZMod.natCast_eq_natCast_iff,powerSum,powerSum,Nat.cast_sum,Nat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [ZMod.natCast_eq_natCast_iff,pow_two_modEq_iff (hp p ph).1 (hp p ph).2]
  exact Nat.ModEq.of_dvd (hd p ph) (Nat.mod_modEq _ _).symm

theorem periodTable.complete {k K D M : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover k P r)
    (hm : 0 < M) (hd : ∀ p ∈ P, p^2 ∣ M) : periodTable k K D M := by
  have hs : P ⊆ squareSupport M := fun p ph =>
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hp p ph).1,
      (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hd p ph),hm.ne'⟩,(hp p ph).2,hd p ph⟩
  obtain ⟨n,_,_,hn⟩ := odd_crt_interval hp r 0
  refine ⟨P.filter Wieferich,mem_powerset.mpr (filter_subset_filter _ hs),
    hw _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2),
    n % M,mem_range.mpr (Nat.mod_lt _ hm),?_⟩
  intro e
  obtain ⟨p,ph,hh⟩ := hc (fun i => (e i).val)
  refine ⟨p,?_,(hh.trans (hn p ph).symm).trans ((Nat.mod_modEq _ _).of_dvd (hd p ph)).symm⟩
  by_cases h : Wieferich p
  · exact mem_union_right _ (mem_filter.mpr ⟨ph,h⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hs ph,h⟩)

theorem periodTable_exact (k K : ℕ) {D : ℕ} (hD : 0 < D) :
    periodTable k K D (2^D-1) ↔
      ∃ P, OddPrimes P ∧ WieferichCap P K ∧ coverPeriod P ∣ D ∧ ∃ r, tupleCover k P r := by
  constructor
  · intro h
    obtain ⟨P,hp,hw,hd,a,_,hc⟩ := h.sound hD (dvd_refl _)
    exact ⟨P,hp,hw,hd,fun _ => a,hc⟩
  rintro ⟨P,hp,hw,hd,r,hc⟩
  refine periodTable.complete hp hw hc
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hD.ne' (by decide))) ?_
  exact fun p ph => (order_dvd_mersenne _ _).mp ((dvd_lcm (f:=squareOrder) ph).trans hd)

def orderBound (K : ℕ) : ℕ := 2^(K-123)

theorem period_orderBound {P : Finset ℕ} {r : ℕ → ℕ} {K k : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r) :
    coverPeriod P ≤ orderBound K := by
  refine (periodBits_bound (coverPeriod_positive hp).ne').trans (Nat.pow_le_pow_right (by decide) ?_)
  have h := single_period_bits hp hw hc
  omega

theorem cap_order {P : Finset ℕ} {r : ℕ → ℕ} {K k p : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r)
    (ph : p ∈ P) : squareOrder p ≤ orderBound K :=
  (Nat.le_of_dvd (coverPeriod_positive hp) (dvd_lcm (f:=squareOrder) ph)).trans
    (period_orderBound hp hw hc)

#print axioms Erdos11.period_orderBound
#print axioms Erdos11.cap_order

def allowedPeriods (K : ℕ) : Finset ℕ :=
  (Icc 1 (orderBound K)).filter fun D => periodCost D < K ∧ periodBits D + 123 ≤ K

theorem allowedPeriods.mem {P : Finset ℕ} {r : ℕ → ℕ} {K k : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r) :
    coverPeriod P ∈ allowedPeriods K :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨coverPeriod_positive hp,period_orderBound hp hw hc⟩,
    minimal_period_cost hp hw hc,single_period_bits hp hw hc⟩

private theorem arity_bits {P : Finset ℕ} {r : ℕ → ℕ} {K k : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : minimalTupleCover (k+1) P r) :
    k = 0 ∨ periodBits (coverPeriod P) + 1446 ≤ K := by
  cases k with
  | zero => exact .inl rfl
  | succ k => exact .inr (pair_period_bits hp hw hc)

def periodSearch (k K : ℕ) : Prop :=
  ∃ D ∈ allowedPeriods K, (k = 0 ∨ periodBits D + 1446 ≤ K) ∧
    2*(23^(k-6106)*max 16 (4*(k-6106))) < D ∧ periodTable (k+1) K D (2^D-1)

instance (k K : ℕ) : Decidable (periodSearch k K) := by
  unfold periodSearch
  infer_instance

private theorem periodSearch.sound {k K : ℕ} (h : periodSearch k K) :
    ∃ P, OddPrimes P ∧ WieferichCap P K ∧ ∃ r, tupleCover (k+1) P r := by
  obtain ⟨D,hd,_,_,ht⟩ := h
  have hd' : 0 < D := (mem_Icc.mp (mem_filter.mp hd).1).1
  obtain ⟨P,hp,hw,_,hc⟩ := (periodTable_exact (k+1) K hd').mp ht
  exact ⟨P,hp,hw,hc⟩

private theorem periodSearch.complete {k K : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover (k+1) P r) :
    periodSearch k K := by
  obtain ⟨Q,hs,hq⟩ := minimal_subcover hc
  have hQ : OddPrimes Q := fun p h => hp p (hs h)
  have hP := (periodTable_exact (k+1) K (coverPeriod_positive hQ)).mpr
    ⟨Q,hQ,hw.mono hs,dvd_refl _,r,hq.1⟩
  have hg := TupleGrowth.growth_period hQ hq.1
  exact ⟨coverPeriod Q,allowedPeriods.mem hQ (hw.mono hs) hq,arity_bits hQ (hw.mono hs) hq,hg,hP⟩

theorem periodSearch_iff (k K : ℕ) :
    periodSearch k K ↔ ∃ P, OddPrimes P ∧ WieferichCap P K ∧ ∃ r, tupleCover (k+1) P r :=
  ⟨periodSearch.sound,fun ⟨_,hp,hw,_,hc⟩ => periodSearch.complete hp hw hc⟩

def modulusEnvelope (K : ℕ) : ℕ :=
  (allowedPeriods K).lcm fun t => 2^t-1

set_option maxRecDepth 4096 in
theorem modulusEnvelope_pos (K : ℕ) : 0 < modulusEnvelope K := by
  refine Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun t h => ?_))
  have ht : 0 < t := (mem_Icc.mp (mem_filter.mp h).1).1
  exact (Nat.sub_pos_of_lt (Nat.one_lt_pow ht.ne' (by decide))).ne'

theorem modulusEnvelope_dvd (K : ℕ) : modulusEnvelope K ∣ 2^periodEnvelope K - 1 := by
  apply Finset.lcm_dvd
  intro t h
  have ht : 0 < t := (mem_Icc.mp (mem_filter.mp h).1).1
  apply (order_dvd_mersenne _ _).mp
  exact ((order_dvd_mersenne _ t).mpr (dvd_refl _)).trans
    (periodCost_dvd ht.ne' (mem_filter.mp h).2.1)

#print axioms Erdos11.periodTable.sound
#print axioms Erdos11.periodTable.complete
#print axioms Erdos11.periodTable_exact
#print axioms Erdos11.allowedPeriods.mem
#print axioms Erdos11.periodSearch_iff
#print axioms Erdos11.modulusEnvelope_pos
#print axioms Erdos11.modulusEnvelope_dvd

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

def coverTable (k K B : ℕ) : Prop :=
  periodTable k K (periodBound B) (modulusBound B)

instance (k K B : ℕ) : Decidable (coverTable k K B) := by unfold coverTable; infer_instance

theorem coverTable.sound {k K B : ℕ} (h : coverTable k K B) :
    ∃ P, OddPrimes P ∧ WieferichCap P K ∧ ∃ a : ℕ, a < modulusBound B ∧ tupleCover k P (fun _ => a) := by
  obtain ⟨P,hp,hw,_,h⟩ := periodTable.sound (periodBound_pos B) (modulus_dvd_period B) h
  exact ⟨P,hp,hw,h⟩

#print axioms Erdos11.coverTable.sound

theorem coverTable.complete {k K B : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover k P r)
    (ht : ∀ p ∈ P, squareOrder p ≤ B) : coverTable k K B := by
  exact periodTable.complete hp hw hc (modulusBound_pos B)
    (fun p ph => square_dvd_bound (hp p ph).1 (hp p ph).2 (ht p ph))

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

theorem cap_lower {P : Finset ℕ} {K k : ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover (k+1) P r) :
    (if k = 0 then 249 else 1821) ≤ K ∧ 66366*4^k < 100000*K := by
  constructor
  · split
    · subst k
      obtain ⟨c,he⟩ := (square_cover_iff_exponent_cover hp).mp ⟨r,tuple_one_iff.mp hc⟩
      obtain ⟨W,hs,hl,hW⟩ := cover_fiber_count hp he
      exact hl.trans (hw W hs (fun p ph => (hW p ph).1))
    · have h2 := tuple_cover_mono hp hc (show 1 ≤ k by omega)
      obtain ⟨W,hs,hl,hW⟩ := pair_cover_tag_loss hp (tuple_two_iff.mp h2)
      exact hl.trans (hw W hs hW)
  obtain ⟨W,hs,hW,hl⟩ := exponential_coverage_cost hp hc
  exact hl.trans_le (Nat.mul_le_mul_left _ (hw W hs (fun p ph => (hW p ph).1)))

#print axioms Erdos11.cap_lower

theorem cap_growth {P : Finset ℕ} {K k : ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover (k+1) P r) :
    23^(k-6106) < K := by
  obtain ⟨W,hs,ha,h⟩ := TupleGrowth.geometric_growth hp hc
  exact h.trans_le (hw W hs (fun p ph => (ha p ph).1))

#print axioms Erdos11.cap_growth

def coverCheck (k K : ℕ) : Bool :=
  if (if k = 0 then 249 else 1821) ≤ K ∧ 66366*4^k < 100000*K ∧ 23^(k-6106) < K
    then decide (periodSearch k K)
    else false

theorem coverCheck_eq_true (k K : ℕ) :
    coverCheck k K = true ↔ ∃ P, OddPrimes P ∧ WieferichCap P K ∧ ∃ r, tupleCover (k+1) P r := by
  by_cases h : (if k = 0 then 249 else 1821) ≤ K ∧ 66366*4^k < 100000*K ∧ 23^(k-6106) < K
  · rw [coverCheck,ite_eq_left h,decide_eq_true_iff,periodSearch_iff]
  rw [coverCheck,ite_eq_right h]
  exact iff_of_false (by decide) (by rintro ⟨_,hp,hw,_,hc⟩; exact h ⟨(cap_lower hp hw hc).1,(cap_lower hp hw hc).2,cap_growth hp hw hc⟩)

#print axioms Erdos11.coverCheck_eq_true

end Erdos11
end

@[expose] public section
open Finset Filter
namespace Erdos11

def Obstructed (k K n : ℕ) : Prop :=
  ∃ P, OddPrimes P ∧ WieferichCap P K ∧ tupleCover (k+1) P (fun _ => n)

theorem Obstructed.minimal {k K n : ℕ} (h : Obstructed k K n) :
    ∃ P, OddPrimes P ∧ WieferichCap P K ∧ minimalTupleCover (k+1) P (fun _ => n) ∧
      coverPeriod P ∈ allowedPeriods K ∧ ∀ p ∈ P, p^2 ∣ modulusEnvelope K := by
  obtain ⟨A,ha,hw,hc⟩ := h
  obtain ⟨P,hs,hp⟩ := minimal_subcover hc
  have hP : OddPrimes P := fun _ ph => ha _ (hs ph)
  have hd := allowedPeriods.mem hP (hw.mono hs) hp
  refine ⟨P,hP,hw.mono hs,hp,hd,?_⟩
  intro p ph
  exact ((order_dvd_mersenne _ _).mp (dvd_lcm (f:=squareOrder) ph)).trans
    (dvd_lcm (f:=fun t => 2^t-1) hd)

theorem Obstructed.of_modEq {k K n m : ℕ} (h : Obstructed k K n)
    (hm : m ≡ n [MOD modulusEnvelope K]) : Obstructed k K m := by
  obtain ⟨P,hp,hw,hc,_,hd⟩ := h.minimal
  refine ⟨P,hp,hw,?_⟩
  intro e
  obtain ⟨p,ph,he⟩ := hc.1 e
  exact ⟨p,ph,he.trans (hm.of_dvd (hd p ph)).symm⟩

theorem Obstructed.avoids {k K n : ℕ} (h : Obstructed k K n) :
    Avoids (@powerSum (k+1)) n := by
  obtain ⟨_,hp,_,hc⟩ := h
  intro e a ha he
  obtain ⟨p,ph,hh⟩ := hc e
  rw [he,Nat.right_modEq_add_iff,pow_two] at hh
  exact Nat.squarefree_iff_prime_squarefree.mp ha p (hp p ph).1 hh

theorem Obstructed.step {k K n : ℕ} (h : Obstructed k K n) :
    ∃ d : ℕ, 0 < d ∧ d ∣ modulusEnvelope K ∧ WieferichCap (squareSupport d) K ∧
      ∀ t : ℕ, Avoids (@powerSum (k+1)) (n+d*t) := by
  obtain ⟨P,hp,hw,hc,_,hd⟩ := h.minimal
  let d := ∏ p ∈ P, p^2
  have ht : 0 < d := prod_pos fun p ph => pow_pos (hp p ph).1.pos _
  refine ⟨d,ht,prime_sq_product P (fun p h => (hp p h).1) hd,hw.mono ?_,?_⟩
  · intro p ph
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1
    obtain ⟨q,qh,hq⟩ := hpr.prime.exists_mem_finset_dvd
      (show p ∣ ∏ q ∈ P, q^2 from Nat.dvd_of_mem_primeFactors (mem_filter.mp ph).1)
    exact ((Nat.prime_dvd_prime_iff_eq hpr (hp q qh).1).mp (hpr.dvd_of_dvd_pow hq)).symm ▸ qh
  apply (avoids_progression_iff _ _ ht).mpr
  intro e
  obtain ⟨p,ph,he⟩ := hc.1 e
  exact ⟨p,(hp p ph).1,dvd_prod_of_mem (fun p => p^2) ph,he⟩

theorem tuple_progression {k n d : ℕ} (ho : Odd n) (hd : 0 < d)
    (h : ∀ t : ℕ, Avoids (@powerSum k) (n+d*t)) :
    tupleCover k (squareSupport d) (fun _ => n) := by
  let P := squareSupport d
  have hp : OddPrimes P := fun _ ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1,(mem_filter.mp ph).2.1⟩
  intro e
  let f : Fin k → ℕ := fun i => e i + coverPeriod P
  have hdiv : 2 ∣ powerSum f :=
    Finset.dvd_sum (fun i _ => dvd_pow_self 2 (Nat.add_pos_right (e i) (coverPeriod_positive hp)).ne')
  obtain ⟨p,hpr,hpd,he⟩ := (avoids_progression_iff _ _ hd).mp h f
  have hodd : Odd p := by
    apply hpr.odd_of_ne_two
    rintro rfl
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ho) ((he.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp hdiv)
  have ph : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hpr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hpd,hd.ne'⟩,hodd,hpd⟩
  refine ⟨p,ph,Nat.ModEq.trans ?_ he⟩
  rw [← ZMod.natCast_eq_natCast_iff,powerSum,powerSum,Nat.cast_sum,Nat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [ZMod.natCast_eq_natCast_iff,pow_two_modEq_iff hpr hodd]
  exact Nat.left_modEq_add_iff.mpr (dvd_lcm (f:=squareOrder) ph)

theorem obstructed_iff_progression {k K n : ℕ} (ho : Odd n) :
    Obstructed k K n ↔ ∃ d : ℕ, 0 < d ∧ WieferichCap (squareSupport d) K ∧
      ∀ t : ℕ, Avoids (@powerSum (k+1)) (n+d*t) := by
  constructor
  · intro h
    obtain ⟨d,hd,_,hw,hg⟩ := h.step
    exact ⟨d,hd,hw,hg⟩
  rintro ⟨d,hd,hw,h⟩
  exact ⟨squareSupport d,fun _ ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1,(mem_filter.mp ph).2.1⟩,
    hw,tuple_progression ho hd h⟩

#print axioms Erdos11.Obstructed.minimal
#print axioms Erdos11.Obstructed.of_modEq
#print axioms Erdos11.Obstructed.avoids
#print axioms Erdos11.Obstructed.step
#print axioms Erdos11.tuple_progression
#print axioms Erdos11.obstructed_iff_progression

theorem shifted_tuple {k n : ℕ} {P : Finset ℕ} (hp : OddPrimes P)
    (h : ∀ e : Fin k → ℕ, ∃ p ∈ P, powerSum (fun i => e i+1) ≡ n [MOD p^2]) :
    tupleCover k P (fun _ => n) := by
  intro e
  let g := fun i => e i + coverPeriod P - 1
  obtain ⟨p,ph,he⟩ := h g
  refine ⟨p,ph,Nat.ModEq.trans ?_ he⟩
  rw [← ZMod.natCast_eq_natCast_iff,powerSum,powerSum,Nat.cast_sum,Nat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [ZMod.natCast_eq_natCast_iff,pow_two_modEq_iff (hp p ph).1 (hp p ph).2]
  have := coverPeriod_positive hp
  dsimp [g]
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.left_modEq_add_iff.mpr (dvd_lcm (f:=squareOrder) ph)

theorem shifted_pair_obstructed {K n : ℕ} {P : Finset ℕ} (hn : Odd n)
    (hp : OddPrimes P) (hk : WieferichCap P K)
    (hc : SquareCover (fun z : ℕ × ℕ => 2^z.1+2^z.2) P (pairTarget n)) :
    Obstructed 1 K n := by
  refine ⟨P,hp,hk,shifted_tuple (k:=2) hp ?_⟩
  intro e
  obtain ⟨p,ph,h⟩ := hc (e 0,e 1)
  have hg := h.mul_left 2
  rw [pairTarget,Nat.mul_div_cancel' (hn.add_odd (hp p ph).2.pow).two_dvd,
    mul_add,← pow_succ',← pow_succ'] at hg
  refine ⟨p,ph,?_⟩
  simpa only [powerSum,Fin.sum_univ_two] using (Nat.modEq_add_modulus_iff.mp hg)

theorem Obstructed.one {K n : ℕ} (h : Obstructed 0 K n) : ¬One n := by
  rintro ⟨s,i,hs,he⟩
  exact h.avoids (fun _ => i) s hs (by simpa [powerSum] using he)

theorem Obstructed.pair {K n : ℕ} (h : Obstructed 1 K n) : ¬Two n := by
  rintro ⟨s,i,j,hs,he⟩
  exact h.avoids (fun a => if a = 0 then i else j) s hs
    (by simpa [powerSum,Fin.sum_univ_two,add_assoc] using he)

theorem Obstructed.check {k K n : ℕ} (h : Obstructed k K n) : coverCheck k K = true := by
  obtain ⟨P,hp,hw,hc⟩ := h
  exact (coverCheck_eq_true _ _).mpr ⟨P,hp,hw,_,hc⟩

#print axioms Erdos11.shifted_tuple
#print axioms Erdos11.shifted_pair_obstructed
#print axioms Erdos11.Obstructed.one
#print axioms Erdos11.Obstructed.pair
#print axioms Erdos11.Obstructed.check

theorem check_iff_obstructed (k K : ℕ) :
    coverCheck k K = true ↔ ∃ᶠ n : ℕ in atTop, Odd n ∧ Obstructed k K n := by
  constructor
  · rw [coverCheck_eq_true]
    rintro ⟨P,hp,hw,r,hc⟩
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨n,hn,ho,hh⟩ := odd_crt_interval hp r N
    refine ⟨n,(mem_Ico.mp hn).1,ho,P,hp,hw,?_⟩
    intro e
    obtain ⟨p,ph,he⟩ := hc e
    exact ⟨p,ph,he.trans (hh p ph).symm⟩
  intro h
  obtain ⟨_,_,_,h⟩ := frequently_atTop.mp h 0
  exact h.check

theorem Obstructed.lower {k K n : ℕ} (h : Obstructed k K n) :
    (if k = 0 then 249 else 1821) ≤ K ∧ 66366*4^k < 100000*K := by
  obtain ⟨P,hp,hw,hc⟩ := h
  exact cap_lower hp hw hc

#print axioms Erdos11.check_iff_obstructed
#print axioms Erdos11.Obstructed.lower

end Erdos11
end
