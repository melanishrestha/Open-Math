module

public import BoundedCovers

@[expose] public section

open Finset
open scoped Classical
namespace Erdos11
namespace ExpSieve

private def coprimePart (P : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun i => ∀ p ∈ P, ¬ p ∣ i

private theorem removed_harmonic {P : Finset ℕ} {q N : ℕ} (hq : q.Prime) :
    (∑ i ∈ (coprimePart P N).filter (fun i => q ∣ i), 1/(i:ℚ)) ≤
      (∑ i ∈ coprimePart P N, 1/(i:ℚ)) * (1/q) := by
  let S := (coprimePart P N).filter fun i => q ∣ i
  have hi : Set.InjOn (fun i => i/q) S := by
    intro i ih j jh he
    have h := Nat.div_mul_cancel (mem_filter.mp ih).2
    change i/q = j/q at he
    rw [he] at h
    exact h.symm.trans (Nat.div_mul_cancel (mem_filter.mp jh).2)
  have hs : S.image (fun i => i/q) ⊆ coprimePart P N := by
    intro i ih
    obtain ⟨j,jh,rfl⟩ := mem_image.mp ih
    obtain ⟨jh,hd⟩ := mem_filter.mp jh
    obtain ⟨jm,hn⟩ := mem_filter.mp jh
    obtain ⟨hj,hN⟩ := mem_Icc.mp jm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hq.pos,
      (Nat.div_le_self j q).trans hN⟩,?_⟩
    exact fun p ph h => hn p ph (h.trans (Nat.div_dvd_of_dvd hd))
  calc
    _ = (∑ i ∈ S.image (fun i => i/q), 1/(i:ℚ)) * (1/q) := by
        rw [sum_image hi,sum_mul]
        refine sum_congr rfl (fun i ih => ?_)
        rw [div_mul_div_comm,one_mul,← Nat.cast_mul,Nat.div_mul_cancel (mem_filter.mp ih).2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => 1/(i:ℚ)) hs
      (fun _ _ _ => by positivity)) (by positivity)

private theorem harmonic_product {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    (∑ i ∈ Icc 1 N, 1/(i:ℚ)) * (∏ p ∈ P, (1-1/(p:ℚ))) ≤
      ∑ i ∈ coprimePart P N, 1/(i:ℚ) := by
  induction P using Finset.induction_on with
  | empty => simp [coprimePart]
  | @insert q P hq ih =>
    have hq' := hp q (mem_insert_self ..)
    have hh := ih (fun p ph => hp p (mem_insert_of_mem ph))
    have hn : 0 ≤ 1-1/(q:ℚ) :=
      sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast hq'.one_lt.le))
    have hd := removed_harmonic (P:=P) (N:=N) hq'
    have he : coprimePart (insert q P) N =
        (coprimePart P N).filter (fun i => ¬ q ∣ i) := by
      ext i
      simp only [coprimePart,mem_filter,mem_insert,forall_eq_or_imp]
      tauto
    rw [prod_insert hq,mul_comm (1-_),← mul_assoc,he]
    refine (mul_le_mul_of_nonneg_right hh hn).trans ?_
    have hm := sum_filter_add_sum_filter_not (coprimePart P N)
      (fun i => q ∣ i) (fun i => 1/(i:ℚ))
    linarith only [hd,hm]

private theorem dyadic_harmonic (k : ℕ) :
    ((k:ℚ)+2)/2 ≤ ∑ i ∈ Icc 1 ((2:ℕ)^k), 1/(i:ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    have he : Icc 1 ((2:ℕ)^(k+1)) = Icc 1 ((2:ℕ)^k) ∪ Ioc ((2:ℕ)^k) (2^(k+1)) := by
      ext i
      simp only [mem_union,mem_Icc,mem_Ioc,pow_succ]
      omega
    have hd : Disjoint (Icc 1 ((2:ℕ)^k)) (Ioc ((2:ℕ)^k) (2^(k+1))) :=
      disjoint_left.mpr fun _ hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
    have hb : 1/2 ≤ ∑ i ∈ Ioc ((2:ℕ)^k) (2^(k+1)), 1/(i:ℚ) := by
      calc
        _ = ∑ _i ∈ Ioc ((2:ℕ)^k) (2^(k+1)), 1/(2:ℚ)^(k+1) := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2^(k+1)-2^k = (2:ℕ)^k by
            rw [pow_succ]; omega,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
          field_simp
        _ ≤ _ := sum_le_sum fun i ih =>
          one_div_le_one_div_of_le (by exact_mod_cast hp.trans (mem_Ioc.mp ih).1)
            (by exact_mod_cast (mem_Ioc.mp ih).2)
    rw [he,sum_union hd,Nat.cast_succ]
    linarith only [ih,hb]

private theorem low_factor_upper (k : ℕ) (hk : 0 < k) :
    ((k:ℚ)+2) * ∏ p ∈ (range (2^k+1)).filter (fun p => Nat.Prime p ∧ Odd p), (1-1/(p:ℚ)) ≤ 4 := by
  let R := (range (2^k+1)).filter Nat.Prime
  let S := (range (2^k+1)).filter fun p => Nat.Prime p ∧ Odd p
  have hr : ∀ p ∈ R, Nat.Prime p := fun _ ph => (mem_filter.mp ph).2
  have he : R = insert 2 S := by
    ext p
    simp only [R,S,mem_insert,mem_filter,mem_range]
    constructor
    · rintro ⟨hp,hpr⟩
      exact or_iff_not_imp_left.mpr (fun h => ⟨hp,hpr,hpr.odd_of_ne_two h⟩)
    rintro (rfl | ⟨hp,hpr,_⟩)
    · exact ⟨Nat.lt_succ_of_le (Nat.le_self_pow hk.ne' _),by decide⟩
    exact ⟨hp,hpr⟩
  have hne : 2 ∉ S := fun h => (by simp [Nat.odd_iff] : ¬ Odd (2:ℕ)) (mem_filter.mp h).2.2
  have hs : coprimePart R (2^k) ⊆ {1} := by
    intro i ih
    obtain ⟨hi,hn⟩ := mem_filter.mp ih
    rw [mem_singleton]
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    exact hn p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd (mem_Icc.mp hi).1 hd).trans (mem_Icc.mp hi).2)),hp⟩) hd
  have hh : ∑ i ∈ coprimePart R (2^k), 1/(i:ℚ) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => 1/(i:ℚ)) hs (fun _ _ _ => by positivity)).trans_eq (by simp)
  have hprod : 0 ≤ ∏ p ∈ R, (1-1/(p:ℚ)) := prod_nonneg fun p ph =>
    sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast (hr p ph).one_lt.le))
  have h := (mul_le_mul_of_nonneg_right (dyadic_harmonic k) hprod).trans
    ((harmonic_product hr (2^k)).trans hh)
  rw [he,prod_insert hne,Nat.cast_ofNat] at h
  change ((k:ℚ)+2) * ∏ p ∈ S, (1-1/(p:ℚ)) ≤ 4
  linarith only [h]

theorem block_factor_lower {P : Finset ℕ} {k l : ℕ} (hk : k ≤ 16*l+15)
    (hp : OddPrimes P) (hs : ∀ p ∈ P, 2^l < p ∧ p ≤ 2^k) :
    1 ≤ 4096 * ∏ p ∈ P, (1-1/(p:ℚ)) := by
  have hnonneg : 0 ≤ ∏ p ∈ P, (1-1/(p:ℚ)) := prod_nonneg fun p ph =>
    sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast (hp p ph).1.one_lt.le))
  by_cases hl : 0 < l
  case neg =>
    have h := prime_factor_lower (k:=15) (by decide) hp (fun p ph =>
      (hs p ph).2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hnonneg)
  by_cases hle : l ≤ k
  case neg =>
    have h : P = ∅ := eq_empty_of_forall_notMem fun p ph =>
      (hs p ph).1.not_ge ((hs p ph).2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h,prod_empty,mul_one]
    norm_num
  let R := (range (2^l+1)).filter fun p => Nat.Prime p ∧ Odd p
  have hr : OddPrimes R := fun _ ph => (mem_filter.mp ph).2
  have hlt (p : ℕ) (ph : p ∈ R) : p ≤ 2^l :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ph).1)
  have hd : Disjoint R P := disjoint_left.mpr fun p ph ph' => (hs p ph').1.not_ge (hlt p ph)
  have hb := prime_factor_lower (hl.trans_le hle) (P:=R ∪ P)
    (fun p ph => (mem_union.mp ph).elim (hr p) (hp p))
    (fun p ph => (mem_union.mp ph).elim
      (fun h => (hlt p h).trans (Nat.pow_le_pow_right (by decide) hle)) (fun h => (hs p h).2))
  rw [prod_union hd,← mul_assoc] at hb
  have hh : (64*(k:ℚ)+4) * ∏ p ∈ R, (1-1/(p:ℚ)) ≤ 4096 := by
    have hscale : 64*(k:ℚ)+4 ≤ 1024*(l+2) := by exact_mod_cast (by omega : 64*k+4 ≤ 1024*(l+2))
    have hpos : 0 ≤ ∏ p ∈ R, (1-1/(p:ℚ)) := prod_nonneg fun p ph =>
      sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast (hr p ph).1.one_lt.le))
    refine (mul_le_mul_of_nonneg_right hscale hpos).trans ?_
    have hlow : ((l:ℚ)+2) * ∏ p ∈ R, (1-1/(p:ℚ)) ≤ 4 := low_factor_upper l hl
    linarith only [hlow]
  exact hb.trans (mul_le_mul_of_nonneg_right hh hnonneg)

#print axioms Erdos11.ExpSieve.block_factor_lower

end ExpSieve
end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11
namespace IntervalSieve

def sifted (P : Finset ℕ) (A : ℕ → Finset ℕ) (H a d : ℕ) : Finset ℕ :=
  (range H).filter fun i => ∀ p ∈ P, (a+d*i)%p ∉ A p

def fraction (A : ℕ → Finset ℕ) (p : ℕ) : ℚ := (A p).card / (p:ℚ)

def volume (P : Finset ℕ) (A : ℕ → Finset ℕ) : ℚ :=
  ∏ p ∈ P, (1 - fraction A p)

def mass (P : Finset ℕ) (A : ℕ → Finset ℕ) : ℚ :=
  ∏ p ∈ P, (1 + 4*fraction A p)

def size (P : Finset ℕ) (A : ℕ → Finset ℕ) : ℕ :=
  1+2*(∑ p ∈ P, (A p).card)

private theorem reduced_residues {q a d : ℕ} {B : Finset ℕ} (hq : 0 < q)
    (hd : d.Coprime q) (hb : B ⊆ range q) :
    ((range q).filter (fun r => (a+d*r)%q ∈ B)).card = B.card := by
  let f := fun r => (a+d*r)%q
  have hi : Set.InjOn f (range q : Set ℕ) := by
    intro i iH j jH he
    have h : i ≡ j [MOD q] := Nat.ModEq.cancel_left_of_coprime hd.symm
      (Nat.ModEq.add_left_cancel' a he)
    exact h.eq_of_lt_of_lt (mem_range.mp iH) (mem_range.mp jH)
  have hu : (range q).image f = range q :=
    eq_of_subset_of_card_le
      (by rintro x hx; obtain ⟨r,_,rfl⟩ := mem_image.mp hx; exact mem_range.mpr (Nat.mod_lt _ hq))
      (card_image_of_injOn hi).ge
  let S := (range q).filter (fun r => f r ∈ B)
  have hs : S.image f = B := by
    ext x
    constructor
    · intro h
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hr).2
    intro h
    have h' : x ∈ (range q).image f := hu.symm ▸ hb h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h'
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,h⟩,rfl⟩
  exact (card_image_of_injOn (hi.mono (show (S : Set ℕ) ⊆ range q from filter_subset ..))).symm.trans
    (congrArg card hs)

private theorem split_class (P : Finset ℕ) (A : ℕ → Finset ℕ) (H a d q r : ℕ)
    (hr : r < q) :
    let S := (sifted P A H a d).filter fun i => i%q = r
    let T := sifted P A (H/q) (a+d*r) (d*q)
    T.card ≤ S.card ∧ S.card ≤ T.card + 1 := by
  let S := (sifted P A H a d).filter fun i => i%q = r
  let T := sifted P A (H/q) (a+d*r) (d*q)
  have hq : 0 < q := by omega
  have ge (j : ℕ) : a+d*(r+q*j) = a+d*r+d*q*j := by ring
  have ml (i : ℕ) (hi : i ∈ S) : r+q*(i/q) = i ∧ i < H :=
    ⟨by rw [← (mem_filter.mp hi).2]; exact Nat.mod_add_div ..,
      mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1⟩
  constructor
  · apply card_le_card_of_injOn (fun j => r+q*j)
    · intro j hj
      obtain ⟨hj,hh⟩ := mem_filter.mp hj
      have h : r+q*j < H := by
        calc
          _ < q+q*j := Nat.add_lt_add_right hr _
          _ = q*(j+1) := by ring
          _ ≤ q*(H/q) := Nat.mul_le_mul_left _ (mem_range.mp hj)
          _ ≤ H := Nat.mul_div_le ..
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h,?_⟩,?_⟩
      · rw [ge]; exact hh
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  have hs : S ⊆ (insert (H/q) T).image (fun j => r+q*j) := by
    intro i hi
    obtain ⟨he,hl⟩ := ml i hi
    refine mem_image.mpr ⟨i/q,?_,he⟩
    rcases (show i/q ≤ H/q from Nat.div_le_div_right hl.le).eq_or_lt with h|h
    · exact mem_insert.mpr (.inl h)
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr h,?_⟩)
    rw [← ge,he]
    exact (mem_filter.mp (mem_filter.mp hi).1).2
  exact (card_le_card hs).trans (card_image_le.trans (card_insert_le ..))

private theorem sieve_step {q : ℕ} (P : Finset ℕ) (A : ℕ → Finset ℕ)
    (H a d : ℕ) (hq : 0 < q) :
    let B := (range q).filter fun r => (a+d*r)%q ∈ A q
    let S := sifted P A H a d
    (sifted (insert q P) A H a d).card +
      ∑ r ∈ B, (S.filter fun i => i%q = r).card = S.card := by
  intro B S
  have hs := sum_card_fiberwise_eq_card_filter S B (fun i => i%q)
  rw [hs]
  have h : sifted (insert q P) A H a d = S.filter (fun i => i%q ∉ B) := by
    ext i
    have he : (a+d*(i%q))%q = (a+d*i)%q :=
      ((Nat.mod_modEq i q).mul_left d).add_left a
    simp only [B,S,sifted,mem_filter,mem_range,mem_insert,forall_eq_or_imp,he,Nat.mod_lt _ hq,
      true_and]
    tauto
  rw [h,add_comm]
  exact card_filter_add_card_filter_not ..

private theorem size_pos (P : Finset ℕ) (A : ℕ → Finset ℕ) :
    (1:ℚ) ≤ size P A := by
  exact_mod_cast (show 1 ≤ size P A from Nat.le_add_right ..)

theorem volume_bounds {P : Finset ℕ} {A : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, 0 < p) (ha : ∀ p ∈ P, A p ⊆ range p) :
    0 ≤ volume P A ∧ volume P A ≤ 1 := by
  have hv (p : ℕ) (ph : p ∈ P) : 0 ≤ 1 - fraction A p := by
    refine sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp p ph : (0:ℚ) < p)).mpr ?_)
    exact_mod_cast (card_le_card (ha p ph)).trans (card_range p).le
  refine ⟨prod_nonneg hv,prod_le_one₀ hv (fun i _ => sub_le_self _ ?_)⟩
  unfold fraction
  positivity

theorem mass_lower (P : Finset ℕ) (A : ℕ → Finset ℕ) : 1 ≤ mass P A := by
  refine one_le_prod₀ (fun _ _ => ?_)
  unfold fraction
  exact le_add_of_nonneg_right (by positivity)

#print axioms Erdos11.IntervalSieve.volume_bounds
#print axioms Erdos11.IntervalSieve.mass_lower

private theorem size_next {q : ℕ} {P : Finset ℕ} (A : ℕ → Finset ℕ)
    (h : q ∉ P) (j : ℕ) :
    (size P A:ℚ)^(j+1) + (A q).card*((size P A:ℚ)^j+1) ≤ (size (insert q P) A:ℚ)^(j+1) := by
  have hs : (size (insert q P) A : ℚ) = (size P A:ℚ) + 2*(A q).card := by
    rw [size,size,sum_insert h]
    push_cast
    ring
  rw [hs,pow_succ,pow_succ]
  have hle : (size P A:ℚ) ≤ size P A + 2*(A q).card := le_add_of_nonneg_right (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle j) (by positivity))
  have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ (size_pos P A) (n:=j))
    (Nat.cast_nonneg (α:=ℚ) (A q).card)
  linarith only [ht]

private theorem round_bound {q H : ℕ} (hq : 0 < q) :
    ((H/q:ℕ):ℚ) ≤ (H:ℚ)/q ∧ (H:ℚ)/q ≤ ((H/q:ℕ):ℚ)+1 := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  refine ⟨(le_div_iff₀ hq').mpr (by exact_mod_cast Nat.div_mul_le_self H q),
    (div_le_iff₀ hq').mpr ?_⟩
  exact_mod_cast (by have h := Nat.mod_lt H hq; have he := Nat.div_add_mod H q
                     rw [Nat.succ_mul,mul_comm (H/q)]; omega : H ≤ (H/q+1)*q)

theorem mass_volume {P : Finset ℕ} {A : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, 0 < p) (ha : ∀ p ∈ P, A p ⊆ range p) :
    mass P A * (volume P A)^4 ≤ 1 := by
  rw [mass,volume,← prod_pow,← prod_mul_distrib]
  apply prod_le_one₀
  · intro p _
    unfold fraction
    positivity
  intro p ph
  have h : fraction A p ≤ 1 := by
    refine (div_le_one (by exact_mod_cast hp p ph : (0:ℚ) < p)).mpr ?_
    exact_mod_cast (card_le_card (ha p ph)).trans (card_range p).le
  have ht : (1+2*fraction A p)*(1-fraction A p)^2 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (fraction A p)),sq_nonneg (fraction A p)]
  have hs := pow_le_pow_left₀ (by unfold fraction; positivity) ht 2
  have hw := mul_nonneg (sq_nonneg (fraction A p)) (pow_nonneg (sub_nonneg.mpr h) 4)
  linarith only [hs,hw]

#print axioms Erdos11.IntervalSieve.mass_volume

private theorem prod_fraction {P : Finset ℕ} {f : ℕ → ℚ}
    (h0 : ∀ p ∈ P, 0 ≤ f p) (h1 : ∀ p ∈ P, f p ≤ 1) :
    1 - (∑ p ∈ P, f p) ≤ ∏ p ∈ P, (1 - f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hn := h0 q (mem_insert_self ..)
    have hl := sub_nonneg.mpr (h1 q (mem_insert_self ..))
    have ht (p) (ph : p ∈ P) := h0 p (mem_insert_of_mem ph)
    have hs := mul_nonneg hn (sum_nonneg ht)
    have hx := mul_le_mul_of_nonneg_left
      (ih ht (fun p ph => h1 p (mem_insert_of_mem ph))) hl
    rw [sum_insert hq,prod_insert hq]
    linarith only [hs,hx]

theorem volume_from_primes {P : Finset ℕ} {A : ℕ → Finset ℕ} {y : ℕ} {B : ℚ}
    (hy : 0 < y) (hp : OddPrimes P) (hs : ∀ p ∈ P, y < p)
    (hn : ∀ p ∈ P, (A p).Nonempty)
    (hc : 2*(∑ p ∈ P, ((A p).card-1)) ≤ y) (hB : 0 ≤ B)
    (hx : 1 ≤ B * ∏ p ∈ P, (1-1/(p:ℚ))) : 1 ≤ (2*B) * volume P A := by
  let f (p : ℕ) : ℚ := (((A p).card-1 : ℕ):ℚ) / y
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  have ht : (∑ p ∈ P, f p) ≤ 1/2 := by
    dsimp [f]
    rw [sum_congr rfl (fun p _ => div_eq_mul_inv (((A p).card-1 : ℕ):ℚ) (y:ℚ)),← sum_mul,← div_eq_mul_inv,div_le_div_iff₀ hy' (by norm_num),one_mul,mul_comm]
    exact_mod_cast hc
  have hf (p) (_ : p ∈ P) : 0 ≤ f p := by unfold f; positivity
  have h1 (p) (ph : p ∈ P) : f p ≤ 1 :=
    (single_le_sum hf ph).trans (ht.trans (by norm_num))
  have hr : 1/2 ≤ ∏ p ∈ P, (1 - f p) :=
    le_trans (by linarith only [ht]) (prod_fraction hf h1)
  have hg (p) (ph : p ∈ P) : 0 ≤ 1-1/(p:ℚ) :=
    sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast (hp p ph).1.one_lt.le))
  have hb : (∏ p ∈ P, (1 - 1/(p:ℚ))) * (∏ p ∈ P, (1-f p)) ≤ volume P A := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun p ph => mul_nonneg (hg p ph) (sub_nonneg.mpr (h1 p ph))) ?_
    intro p ph
    have ht' : (1:ℚ) ≤ (A p).card := by exact_mod_cast card_pos.mpr (hn p ph)
    have hq : (0:ℚ) < p := by exact_mod_cast (hp p ph).1.pos
    have hyq : (y:ℚ) + 1 ≤ p := by exact_mod_cast hs p ph
    have hm := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hyq)
    unfold f fraction
    rw [Nat.cast_sub (card_pos.mpr (hn p ph)),Nat.cast_one]
    field_simp
    linarith only [hm]
  have hm := mul_le_mul hx hr (by norm_num) (by
    exact mul_nonneg (by positivity) (prod_nonneg hg))
  have hu := mul_le_mul_of_nonneg_left hb hB
  linarith only [hu,hm]

#print axioms Erdos11.IntervalSieve.volume_from_primes

theorem volume_lower {P : Finset ℕ} {A : ℕ → Finset ℕ} {y k : ℕ}
    (hy : 0 < y) (hk : 0 < k)
    (hp : OddPrimes P) (hs : ∀ p ∈ P, y < p ∧ p ≤ 2^k)
    (hn : ∀ p ∈ P, (A p).Nonempty)
    (hc : 2*(∑ p ∈ P, ((A p).card-1)) ≤ y) :
    1 ≤ (2*(64*k+4)) * volume P A :=
  volume_from_primes hy hp (fun p ph => (hs p ph).1) hn hc (by positivity)
    (ExpSieve.prime_factor_lower hk hp (fun p ph => (hs p ph).2))

#print axioms Erdos11.IntervalSieve.volume_lower

def ErrorAt (P : Finset ℕ) (A : ℕ → Finset ℕ) (B : ℚ) (j : ℕ) : Prop :=
  ∀ (H a d : ℕ), (∀ p ∈ P, d.Coprime p) →
    |((sifted P A H a d).card:ℚ) - H*volume P A| ≤ B + H*(volume P A/4^j)

private theorem round_error {P : Finset ℕ} {A : ℕ → Finset ℕ} {H a d q r : ℕ}
    {B M : ℚ} (hr : r < q) (hv : 0 ≤ volume P A ∧ volume P A ≤ 1) (hm : 0 ≤ M)
    (ih : |((sifted P A (H/q) (a+d*r) (d*q)).card:ℚ) - (H/q:ℕ)*volume P A| ≤
      B + ((H/q:ℕ):ℚ)*M) :
    |(((sifted P A H a d).filter fun i => i%q = r).card:ℚ) - (H:ℚ)/q*volume P A| ≤
      B + 1 + (H:ℚ)/q*M := by
  obtain ⟨hl,hu⟩ := split_class P A H a d q r hr
  obtain ⟨hd,he⟩ := round_bound (H:=H) (Nat.zero_lt_of_lt hr)
  have h1 : ((sifted P A (H/q) (a+d*r) (d*q)).card:ℚ) ≤
      ((sifted P A H a d).filter fun i => i%q = r).card := by exact_mod_cast hl
  have h2 : (((sifted P A H a d).filter fun i => i%q = r).card:ℚ) ≤
      (sifted P A (H/q) (a+d*r) (d*q)).card+1 := by exact_mod_cast hu
  have hv1 := mul_le_mul_of_nonneg_right hd hv.1
  have hv2 := mul_le_mul_of_nonneg_right he hv.1
  have hm' := mul_le_mul_of_nonneg_right hd hm
  rw [abs_le] at ih ⊢
  constructor
  · linarith only [h1,hv2,hv.2,ih.1,hm']
  linarith only [h2,hv1,ih.2,hm']

private theorem zero_block {P Q : Finset ℕ} {A : ℕ → Finset ℕ} {B : ℚ}
    (hp : ∀ p ∈ P ∪ Q, Nat.Prime p) (ha : ∀ p ∈ P ∪ Q, A p ⊆ range p)
    (hs : Disjoint P Q) (hb : 1 ≤ B) (he : ErrorAt Q A B 0)
    (H a d : ℕ) (hd : ∀ p ∈ P ∪ Q, d.Coprime p) :
    |((sifted (P ∪ Q) A H a d).card:ℚ) - H*volume (P ∪ Q) A| ≤
      B*(size P A:ℚ)^0 + H*(2*volume Q A*mass P A/4^0) := by
  have hv := volume_bounds (fun p ph => (hp p ph).pos) ha
  have hvP := volume_bounds (P:=P) (fun p ph => (hp p (mem_union_left _ ph)).pos)
    (fun p ph => ha p (mem_union_left _ ph))
  have hvQ := volume_bounds (P:=Q) (fun p ph => (hp p (mem_union_right _ ph)).pos)
    (fun p ph => ha p (mem_union_right _ ph))
  have hV : volume (P ∪ Q) A ≤ volume Q A := by
    rw [volume,prod_union hs]
    exact mul_le_of_le_one_left hvQ.1 hvP.2
  have hc : (sifted (P ∪ Q) A H a d).card ≤ (sifted Q A H a d).card := by
    apply card_le_card
    intro i ih
    obtain ⟨hm,ht⟩ := mem_filter.mp ih
    exact mem_filter.mpr ⟨hm,fun p ph => ht p (mem_union_right _ ph)⟩
  have hrest := (abs_le.mp (he H a d (fun p ph => hd p (mem_union_right _ ph)))).2
  rw [pow_zero,div_one] at hrest
  have hcmp := mul_le_mul_of_nonneg_left (mass_lower P A)
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) H) hvQ.1)
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) H) hv.1
  have h1 := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg (α:=ℚ) H)
  have h2 := Nat.cast_nonneg (α:=ℚ) (sifted (P ∪ Q) A H a d).card
  have h3 := Nat.cast_le (α:=ℚ) |>.mpr hc
  have h4 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) H) hvQ.1
  rw [abs_le,pow_zero,mul_one,pow_zero,div_one]
  constructor <;> linarith only [hrest,hcmp,h0,h1,h2,h3,h4,hb]

theorem block_estimate {P Q : Finset ℕ} {A : ℕ → Finset ℕ} {B : ℚ}
    (hp : ∀ p ∈ P ∪ Q, Nat.Prime p) (ha : ∀ p ∈ P ∪ Q, A p ⊆ range p)
    (hs : Disjoint P Q) (hb : 1 ≤ B) {j : ℕ} (he : ErrorAt Q A B j)
    (H a d : ℕ) (hd : ∀ p ∈ P ∪ Q, d.Coprime p) :
    |((sifted (P ∪ Q) A H a d).card:ℚ) - H*volume (P ∪ Q) A| ≤
      B*(size P A:ℚ)^j + H*(2*volume Q A*mass P A/4^j) := by
  induction P using Finset.induction_on generalizing H a d j with
  | empty =>
    rw [empty_union] at hp ha hd ⊢
    have hv := (volume_bounds (fun p ph => (hp p ph).pos) ha).1
    simp only [size,mass,sum_empty,prod_empty,mul_zero,add_zero,Nat.cast_one,one_pow,mul_one]
    refine (he H a d hd).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)) _)
    linarith only [hv]
  | @insert q P hq ih =>
    cases j with
    | zero => exact zero_block hp ha hs hb he H a d hd
    | succ j =>
      have hs' : Disjoint P Q := hs.mono_left (subset_insert ..)
      have hq' : q ∉ P ∪ Q := fun h => (mem_union.mp h).elim hq
        (fun h' => disjoint_left.mp hs (mem_insert_self ..) h')
      rw [insert_union] at hp ha hd ⊢
      have hpr := hp q (mem_insert_self ..)
      have hcop := hd q (mem_insert_self ..)
      have hp' (p) (ph : p ∈ P ∪ Q) := hp p (mem_insert_of_mem ph)
      have hd' (p) (ph : p ∈ P ∪ Q) := hd p (mem_insert_of_mem ph)
      have ha' (p) (ph : p ∈ P ∪ Q) := ha p (mem_insert_of_mem ph)
      have hv := volume_bounds (fun p ph => (hp' p ph).pos) ha'
      have hvQ := (volume_bounds (P:=Q) (fun p ph => (hp' p (mem_union_right _ ph)).pos)
        (fun p ph => ha' p (mem_union_right _ ph))).1
      have hh (p) (ph : p ∈ P ∪ Q) : (d*q).Coprime p :=
        (hd' p ph).mul_left ((Nat.coprime_primes hpr (hp' p ph)).mpr
          (fun h => hq' (h.symm ▸ ph)))
      have he' : ErrorAt Q A B j := by
        intro H a d hd
        refine (he H a d hd).trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hvQ (by positivity) ?_) (by positivity)) _)
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
      let U := (range q).filter fun r => (a+d*r)%q ∈ A q
      let S := sifted (P ∪ Q) A H a d
      let f := fun r => ((S.filter fun i => i%q = r).card:ℚ)
      have hu : U.card = (A q).card := reduced_residues hpr.pos hcop (ha q (mem_insert_self ..))
      have hmain := ih hp' ha' hs' he H a d hd'
      have hm0 : 0 ≤ mass P A := zero_le_one.trans (mass_lower ..)
      have hsub : |(∑ r ∈ U, f r) - (A q).card*((H:ℚ)/q*volume (P ∪ Q) A)| ≤
          (A q).card*(B*(size P A:ℚ)^j+1+(H:ℚ)/q*(2*volume Q A*mass P A/4^j)) := by
        rw [← hu]
        simp only [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun r rh => ?_))
        apply round_error (mem_range.mp (mem_filter.mp rh).1) hv (by positivity)
        exact ih hp' ha' hs' he' _ _ _ hh
      have hi : ((sifted (insert q (P ∪ Q)) A H a d).card:ℚ) + ∑ r ∈ U, f r =
          (sifted (P ∪ Q) A H a d).card := by
        unfold f S U
        exact_mod_cast sieve_step (P ∪ Q) A H a d hpr.pos
      have hm : mass (insert q P) A = (1+4*((A q).card/(q:ℚ)))*mass P A := by
        rw [mass,prod_insert hq]
        rfl
      rw [volume,prod_insert hq',←volume,fraction,hm]
      rw [show ((sifted (insert q (P ∪ Q)) A H a d).card:ℚ) -
        H*((1-(A q).card/(q:ℚ))*volume (P ∪ Q) A) =
        ((sifted (P ∪ Q) A H a d).card - H*volume (P ∪ Q) A) -
        ((∑ r ∈ U, f r) - (A q).card*((H:ℚ)/q*volume (P ∪ Q) A)) by rw [← hi]; ring]
      refine (abs_sub ..).trans ((add_le_add hmain hsub).trans ?_)
      have hsize := mul_le_mul_of_nonneg_left (size_next A hq j) (zero_le_one.trans hb)
      have hcoeff := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℚ) (A q).card)
      rw [pow_succ (4:ℚ)]
      simp only [div_eq_mul_inv,mul_inv_rev]
      linarith only [hsize,hcoeff]

#print axioms Erdos11.IntervalSieve.block_estimate

private theorem scale_volume {u v m : ℚ} (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hv : 1 ≤ 8192*v) (hvm : m*v^4 ≤ 1) (i : ℕ) :
    2*u*m/4^(i+33) ≤ v*u/4^i := by
  have hb : m ≤ 8192^4 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hv (n:=4)) hm
    have hh := mul_le_mul_of_nonneg_left hvm (by norm_num : (0:ℚ) ≤ 8192^4)
    linarith only [h,hh]
  have hc : 2*m ≤ v*4^33 := by linarith only [hb,hv]
  rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hu (by positivity : (0:ℚ) ≤ 4^i))]

private theorem scale_step {i k l : ℕ} (hl : 16*l ≤ k) :
    (2:ℚ)^((2*(i+33)+40)*l) * (2^k)^(i+33) ≤ 2^((2*i+40)*k) := by
  rw [← pow_mul (2:ℚ) k,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  linarith only [Nat.mul_le_mul_left (2*i+106) hl,Nat.zero_le (i*k),Nat.zero_le k]

private theorem size_bound {P : Finset ℕ} {A : ℕ → Finset ℕ} {k y : ℕ}
    (hk : 2 ≤ k) (hp : OddPrimes P) (hs : ∀ p ∈ P, y < p ∧ p ≤ 2^k)
    (he : 2*(∑ p ∈ P, ((A p).card-1)) < y) : size P A ≤ 2^k := by
  by_cases h : P.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h]
    simpa [size] using Nat.one_le_pow k 2 (by decide)
  obtain ⟨p,ph⟩ := h
  have hky := (hs p ph).1.trans_le (hs p ph).2
  have hev : 2^k%2 = (0:ℕ) := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  have hc : P.card ≤ (Ico ((y+1)/2) (2^k/2)).card := by
    refine card_le_card_of_injOn (fun p => p/2) ?_ ?_
    · intro p ph
      obtain ⟨h1,h2⟩ := hs p ph
      have hh := Nat.odd_iff.mp (hp p ph).2
      change p/2 ∈ Ico ((y+1)/2) (2^k/2)
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    intro p ph q qh heq
    have hh := Nat.odd_iff.mp (hp p ph).2
    have hh' := Nat.odd_iff.mp (hp q qh).2
    change p/2 = q/2 at heq
    omega
  rw [Nat.card_Ico] at hc
  have hsum : ∑ p ∈ P, (A p).card ≤ P.card + ∑ p ∈ P, ((A p).card-1) := by
    calc
      _ ≤ ∑ p ∈ P, (1+((A p).card-1)) := sum_le_sum fun _ _ => by omega
      _ = _ := by rw [sum_add_distrib]; simp
  unfold size
  omega

private theorem geometric_step {P Q : Finset ℕ} {A : ℕ → Finset ℕ} {k l y i : ℕ}
    (hk : 2 ≤ k) (hl : 16*l ≤ k) (hl' : k ≤ 16*l+15) (hy : 2 ≤ y)
    (hp : OddPrimes (P ∪ Q)) (hs : ∀ p ∈ P, y < p ∧ p ≤ 2^k)
    (hlo : ∀ p ∈ P, 2^l < p) (hd : Disjoint P Q)
    (ha : ∀ p ∈ P ∪ Q, A p ⊆ range p) (hn : ∀ p ∈ P, (A p).Nonempty)
    (hc : 2*(∑ p ∈ P, ((A p).card-1)) < y)
    (he : ErrorAt Q A (2^((2*(i+33)+40)*l)) (i+33)) :
    ErrorAt (P ∪ Q) A (2^((2*i+40)*k)) i := by
  have hp' : OddPrimes P := fun p ph => hp p (mem_union_left _ ph)
  have ha' (p) (ph : p ∈ P) := ha p (mem_union_left _ ph)
  have hu := (volume_bounds (P:=Q) (fun p ph => (hp p (mem_union_right _ ph)).1.pos)
    (fun p ph => ha p (mem_union_right _ ph))).1
  have hb := ExpSieve.block_factor_lower hl' hp'
    (fun p ph => ⟨hlo p ph,(hs p ph).2⟩)
  have hv : 1 ≤ 8192*volume P A := by
    have hh := volume_from_primes (by omega : 0 < y) hp' (fun p ph => (hs p ph).1) hn hc.le
      (by norm_num) hb
    linarith only [hh]
  have hm := mass_volume (fun p ph => (hp' p ph).1.pos) ha'
  have hscl := scale_volume hu (zero_le_one.trans (mass_lower P A)) hv hm i
  have hsize : (size P A:ℚ) ≤ 2^k := by exact_mod_cast size_bound hk hp' hs hc
  intro H a d hcop
  have hh := block_estimate (fun p ph => (hp p ph).1) ha hd
    (one_le_pow₀ (by norm_num)) he H a d hcop
  have heq : volume (P ∪ Q) A = volume P A * volume Q A := prod_union hd
  rw [heq] at hh ⊢
  exact hh.trans (add_le_add
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize _) (by positivity)).trans
      (scale_step hl))
    (mul_le_mul_of_nonneg_left hscl (by positivity)))

theorem geometric_estimate {P : Finset ℕ} {A : ℕ → Finset ℕ} {k y : ℕ}
    (hy : 2 ≤ y) (hp : OddPrimes P) (hs : ∀ p ∈ P, y < p ∧ p ≤ 2^k)
    (ha : ∀ p ∈ P, A p ⊆ range p) (hn : ∀ p ∈ P, (A p).Nonempty)
    (hc : 2*(∑ p ∈ P, ((A p).card-1)) < y) (i : ℕ) :
    ErrorAt P A (2^((2*i+40)*k)) i := by
  induction k using Nat.strong_induction_on generalizing P i with
  | ind k ih =>
    by_cases hk : 2 ≤ k
    case neg =>
      have h : P = ∅ := by
        refine eq_empty_of_forall_notMem fun p ph => ?_
        have hh := (hs p ph).1.trans_le (hs p ph).2
        have ht : 2^k ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [h]
      intro H a d _
      simp [sifted,volume]
      positivity
    let l := k/16
    let Q := P.filter fun p => p ≤ 2^l
    let R := P \ Q
    have hq : Q ⊆ P := filter_subset ..
    have hr : R ⊆ P := sdiff_subset
    have hdis : Disjoint R Q := sdiff_disjoint
    have hun : R ∪ Q = P := sdiff_union_of_subset hq
    have hsub (T : Finset ℕ) (hT : T ⊆ P) : 2*(∑ p ∈ T, ((A p).card-1)) < y :=
      (Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.zero_le _))).trans_lt hc
    have hQ := ih l (by unfold l; omega) (P:=Q)
      (fun p ph => hp p (hq ph)) (fun p ph => ⟨(hs p (hq ph)).1,(mem_filter.mp ph).2⟩)
      (fun p ph => ha p (hq ph)) (fun p ph => hn p (hq ph)) (hsub Q hq) (i+33)
    have hR : ∀ p ∈ R, 2^l < p := fun p ph => lt_of_not_ge fun h =>
      (mem_sdiff.mp ph).2 (mem_filter.mpr ⟨hr ph,h⟩)
    have hres := geometric_step (l:=l) (k:=k) (A:=A) hk (by unfold l; omega) (by unfold l; omega) hy
      (P:=R) (Q:=Q) (by rwa [hun]) (fun p ph => hs p (hr ph)) hR hdis
      (by rwa [hun]) (fun p ph => hn p (hr ph)) (hsub R hr) hQ
    rwa [hun] at hres

#print axioms Erdos11.IntervalSieve.geometric_estimate

theorem population {P : Finset ℕ} {A : ℕ → Finset ℕ} {H B k y a d : ℕ}
    (hy : 2 ≤ y) (hp : OddPrimes P) (hs : ∀ p ∈ P, y < p ∧ p ≤ 2^k)
    (ha : ∀ p ∈ P, A p ⊆ range p) (hn : ∀ p ∈ P, (A p).Nonempty)
    (hc : 2*(∑ p ∈ P, ((A p).card-1)) < y)
    (hd : ∀ p ∈ P, d.Coprime p) {F : ℚ} (hF : 0 ≤ F ∧ F ≤ 1)
    (hv : 1 ≤ B * F * volume P A) (hH : 4*B*2^(42*k) ≤ H) :
    (H:ℚ) ≤ 2*B*F*(sifted P A H a d).card := by
  have he := geometric_estimate hy hp hs ha hn hc 1 H a d hd
  rw [show 2*1+40 = (42:ℕ) by decide] at he
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp he).1
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) B) hF.1)
  have hb : 4*(B:ℚ)*2^(42*k) ≤ H := by exact_mod_cast hH
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) H)
  have hf := mul_le_mul_of_nonneg_left hF.2 (by positivity : (0:ℚ) ≤ B*2^(42*k))
  linarith only [hb,hh,ht,hf]

#print axioms Erdos11.IntervalSieve.population

end IntervalSieve
end Erdos11
end

@[expose] public section

open Finset
open scoped Classical
namespace Erdos11

private theorem reduce_digit {q r t c : ℕ} (hq : q.Prime) (hr : r < q)
    (h : q ∣ t → c%q = r) :
    ∃ d u : ℕ, d ∣ t ∧ ∀ i, i ≡ u [MOD d] ↔ r + q*i ≡ c [MOD t] := by
  by_cases hd : q ∣ t
  · refine ⟨t/q,c/q,Nat.div_dvd_of_dvd hd,?_⟩
    intro i
    have he : r+q*(c/q) = c := by rw [← h hd,Nat.mod_add_div]
    constructor
    · intro hi
      have hh := hi.mul_left' q
      rw [Nat.mul_div_cancel' hd] at hh
      exact (hh.add_left r).trans (by rw [he])
    intro hi
    have hh : r+q*i ≡ r+q*(c/q) [MOD t] := by rwa [he]
    apply Nat.ModEq.mul_left_cancel' hq.ne_zero
    rw [Nat.mul_div_cancel' hd]
    exact Nat.ModEq.add_left_cancel' r hh
  obtain ⟨x,hx,he⟩ := Nat.chineseRemainder (hq.coprime_iff_not_dvd.mpr hd) r c
  have hx' : x%q = r := Eq.trans hx (Nat.mod_eq_of_lt hr)
  have hu : r+q*(x/q) ≡ c [MOD t] := by rwa [← hx',Nat.mod_add_div]
  exact ⟨t,x/q,dvd_refl _,fun _ => ⟨fun hi => ((hi.mul_left q).add_left r).trans hu,
    fun hi => Nat.ModEq.cancel_left_of_coprime (hq.coprime_iff_not_dvd.mpr hd).symm
      (Nat.ModEq.add_left_cancel' r (hi.trans hu.symm))⟩⟩

theorem smooth_avoid {P Q : Finset ℕ} {m c : ℕ → ℕ} {a : ℕ}
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hm : ∀ i ∈ P, 0 < m i)
    (hs : ∀ i ∈ P, ∀ q : ℕ, q.Prime → q ∣ m i → q ∈ Q)
    (ha : ∀ i ∈ P, ¬ a ≡ c i [MOD m i]) :
    ∃ D b : ℕ, 0 < D ∧ D ≤ 2^P.card * ∏ q ∈ Q, q ∧
      (∀ q : ℕ, q.Prime → (q ∣ D ↔ q ∈ Q)) ∧
      ∀ x, x ≡ b [MOD D] → ∀ i ∈ P, ¬ x ≡ c i [MOD m i] := by
  induction P using Finset.strongInductionOn generalizing Q m c a with
  | _ P ih =>
    by_cases hne : P.Nonempty
    case neg =>
      have hp : 0 < ∏ q ∈ Q, q := prod_pos fun q qh => (hQ q qh).pos
      refine ⟨∏ q ∈ Q, q,0,hp,Nat.le_mul_of_pos_left _ (by positivity),?_,
        fun _ _ i hi => (hne ⟨i,hi⟩).elim⟩
      intro p hpr
      refine ⟨?_,fun ph => dvd_prod_of_mem id ph⟩
      intro h
      obtain ⟨q,qh,hd⟩ := (hpr.prime.dvd_finsetProd_iff id).mp h
      exact (Nat.prime_dvd_prime_iff_eq hpr (hQ q qh)).mp hd ▸ qh
    obtain ⟨k,kh⟩ := hne
    have hnk : m k ≠ 1 := fun h => ha k kh (by simp [h,Nat.ModEq,Nat.mod_one])
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hnk
    have qh := hs k kh q hq hd
    by_cases hfree : ∃ r < q, ∀ i ∈ P, q ∣ m i → c i%q ≠ r
    · obtain ⟨r,hr,hfree⟩ := hfree
      let S := P.filter fun i => ¬ q ∣ m i
      have hsub : S ⊆ P := filter_subset ..
      have hlt := (ssubset_iff_of_subset hsub).mpr
        ⟨k,kh,fun h => (mem_filter.mp h).2 hd⟩
      have hs' : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ m i → p ∈ Q.erase q := by
        intro i hi p hp h
        exact mem_erase.mpr ⟨fun he => (mem_filter.mp hi).2 (he ▸ h),hs i (hsub hi) p hp h⟩
      obtain ⟨D,b,hD,hb,hsm,havoid⟩ := ih S hlt
        (fun p ph => hQ p (mem_of_mem_erase ph)) (fun i hi => hm i (hsub hi)) hs'
        (fun i hi => ha i (hsub hi))
      have hc := hq.coprime_iff_not_dvd.mpr (fun h => notMem_erase _ _ ((hsm q hq).mp h))
      obtain ⟨z,hzq,hzD⟩ := Nat.chineseRemainder hc r b
      refine ⟨q*D,z,Nat.mul_pos hq.pos hD,?_,?_,?_⟩
      · refine (Nat.mul_le_mul_left q hb).trans ?_
        rw [mul_left_comm,show q*(∏ p ∈ Q.erase q, p) = ∏ p ∈ Q, p from
          mul_prod_erase Q id qh]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (card_le_card hsub))
      · intro p hp
        rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq,hsm p hp,mem_erase]
        exact ⟨fun h => h.elim (fun he => he ▸ qh) And.right,
          fun ph => or_iff_not_imp_left.mpr fun h => ⟨h,ph⟩⟩
      intro x hx i hi hh
      by_cases h : q ∣ m i
      · have hxq := (hx.of_dvd (dvd_mul_right q D)).trans hzq
        exact hfree i hi h (Eq.trans ((hh.symm.of_dvd h).trans hxq) (Nat.mod_eq_of_lt hr))
      exact havoid x ((hx.of_dvd (dvd_mul_left D q)).trans hzD) i
        (mem_filter.mpr ⟨hi,h⟩) hh
    push Not at hfree
    let r := a%q
    have hr : r < q := Nat.mod_lt _ hq.pos
    let S := P.filter fun i => q ∣ m i → c i%q = r
    have hsub : S ⊆ P := filter_subset ..
    have hcount : q-1 ≤ (P \ S).card := by
      have ht : (range q).erase r ⊆ (P \ S).image (fun i => c i%q) := by
        intro t th
        obtain ⟨hne,ht⟩ := mem_erase.mp th
        obtain ⟨i,hi,h,he⟩ := hfree t (mem_range.mp ht)
        exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun h' =>
          hne (he.symm.trans ((mem_filter.mp h').2 h))⟩,he⟩
      have h := (card_le_card ht).trans card_image_le
      rwa [card_erase_of_mem (mem_range.mpr hr),card_range] at h
    have hq' := hq.one_lt
    have hcard := card_sdiff_add_card_eq_card hsub
    have hlt : S ⊂ P := ⟨hsub,fun h => by have := card_le_card h; omega⟩
    choose! d u hd' hu using (fun i (hi : i ∈ S) =>
      reduce_digit (t:=m i) (c:=c i) hq hr (mem_filter.mp hi).2)
    have ha' : ∀ i ∈ S, ¬ a/q ≡ u i [MOD d i] := by
      intro i hi hh
      have h := (hu i hi _).mp hh
      rw [show r+q*(a/q)=a from Nat.mod_add_div ..] at h
      exact ha i (hsub hi) h
    obtain ⟨D,b,hD,hb,hsm,havoid⟩ := ih S hlt hQ
      (fun i hi => Nat.pos_of_dvd_of_pos (hd' i hi) (hm i (hsub hi)))
      (fun i hi p hp h => hs i (hsub hi) p hp (h.trans (hd' i hi))) ha'
    refine ⟨q*D,r+q*b,Nat.mul_pos hq.pos hD,?_,?_,?_⟩
    · have hcost : q ≤ 2^(P \ S).card :=
        le_trans (by omega : q ≤ (P \ S).card+1) Nat.lt_two_pow_self
      refine (Nat.mul_le_mul hcost hb).trans_eq ?_
      rw [← mul_assoc,← pow_add,hcard]
    · intro p hp
      rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq,hsm p hp]
      exact ⟨fun h => h.elim (fun he => he ▸ qh) id,Or.inr⟩
    intro x hx i hi hh
    have hxq : x%q = r := by
      have h : x%q = (r+q*b)%q := hx.of_dvd (dvd_mul_right q D)
      rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at h
    have hix : i ∈ S := mem_filter.mpr ⟨hi,fun h => Eq.trans (hh.symm.of_dvd h) hxq⟩
    have he : r+q*(x/q) = x := by rw [← hxq,Nat.mod_add_div]
    have hx' : x/q ≡ b [MOD D] := by
      apply Nat.ModEq.mul_left_cancel' hq.ne_zero
      exact Nat.ModEq.add_left_cancel' r (by rwa [he])
    exact havoid _ hx' i hix ((hu i hix _).mpr (by rwa [he]))

#print axioms Erdos11.smooth_avoid


private theorem high_factorial {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ,hp.dvd_mul,not_or]
    exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn,ih (by omega)⟩

private theorem prime_product {P : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, p ≤ n) : (∏ p ∈ P, p) ≤ 4^n := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases h : 2 ≤ n
    case neg =>
      rw [show n = 1 by omega]
      exact dyadic_product 0 P fun p ph => ⟨hp p ph,(hs p ph).trans (by omega)⟩
    let m := n/2
    have hm : m ≤ n-m := by unfold m; omega
    have hb : n.choose m ≤ 4^m := by
      rcases show n = 2*m ∨ n = 2*m+1 by unfold m; omega with ht | ht
      · rw [ht]
        exact (Nat.choose_le_two_pow _ _).trans_eq (by rw [pow_mul]; rfl)
      rw [ht]
      exact Nat.choose_middle_le_pow _
    let Q := P.filter fun p => ¬ p ≤ n-m
    have hQ : (∏ p ∈ Q, p) ∣ n.choose m := by
      apply prod_primes_dvd _ (fun p ph => (hp p (mem_filter.mp ph).1).prime)
      intro p ph
      obtain ⟨ph,hle⟩ := mem_filter.mp ph
      have hpr := hp p ph
      have hd := Nat.dvd_factorial hpr.pos (hs p ph)
      rw [← Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega),hpr.dvd_mul,hpr.dvd_mul] at hd
      exact (hd.resolve_right (high_factorial hpr (by omega))).resolve_right
        (high_factorial hpr (by omega))
    rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ n-m)]
    have hlow := ih (n-m) (by unfold m; omega) (P:=P.filter fun p => p ≤ n-m)
      (by omega) (fun p ph => hp p (mem_filter.mp ph).1) (fun _ ph => (mem_filter.mp ph).2)
    refine (Nat.mul_le_mul hlow ((Nat.le_of_dvd (Nat.choose_pos (by omega)) hQ).trans hb)).trans_eq ?_
    rw [← pow_add,Nat.sub_add_cancel (show m ≤ n by omega)]

def shortStrideExponent (K y : ℕ) := 3*y + K

noncomputable def strideOrder (D p : ℕ) := squareOrder p / (squareOrder p).gcd D

def orderSmooth (y p : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ squareOrder p → q ≤ y

structure ShortStride (P : Finset ℕ) (K y D b : ℕ) (c : ℕ → ℕ) : Prop where
  pos : 0 < D
  start : b < D
  bound : D ≤ 2^shortStrideExponent K y
  smooth : ∀ q : ℕ, q.Prime → (q ∣ D ↔ q ≤ y)
  avoid : ∀ p ∈ P, orderSmooth y p → ∀ j, ¬ b+D*j ≡ c p [MOD squareOrder p]

theorem shortStride_exists {P : Finset ℕ} {K y a : ℕ} (hp : OddPrimes P)
    (hw : WieferichCap P K) (hy : 0 < y)
    {c : ℕ → ℕ} (ha : ∀ p ∈ P, ¬ a ≡ c p [MOD squareOrder p]) :
    ∃ D b, ShortStride P K y D b c := by
  let Q := (range (y+1)).filter Nat.Prime
  let S := P.filter (orderSmooth y)
  have hQ : ∀ q ∈ Q, Nat.Prime q := fun _ qh => (mem_filter.mp qh).2
  have hqle (q : ℕ) (qh : q ∈ Q) : q ≤ y := Nat.le_of_lt_succ
    (mem_range.mp (mem_filter.mp qh).1)
  have hsub : S ⊆ P := filter_subset ..
  have hs : OddPrimes S := fun p ph => hp p (hsub ph)
  have hcard : S.card ≤ K+y := by
    have hW := hw (S.filter Wieferich) ((filter_subset ..).trans hsub)
      (fun _ ph => (mem_filter.mp ph).2)
    have ho : S.filter (fun p => ¬Wieferich p) ⊆ Icc 1 y := by
      intro p ph
      obtain ⟨hm,hn⟩ := mem_filter.mp ph
      obtain ⟨hpr,hod⟩ := hs p hm
      exact mem_Icc.mpr ⟨hpr.pos,(mem_filter.mp hm).2 p hpr
        ((dvd_mul_right p _).trans (ordinary_order_dvd hpr hod hn))⟩
    have he := card_le_card ho
    rw [Nat.card_Icc,Nat.add_sub_cancel] at he
    rw [← card_filter_add_card_filter_not (s:=S) Wieferich]
    exact Nat.add_le_add hW he
  have hprod : (∏ q ∈ Q, q) ≤ 2^(2*y) := by
    rw [pow_mul]
    exact prime_product hy hQ hqle
  obtain ⟨D,b,hd,hb,hsm,havoid⟩ := smooth_avoid (P:=S) (m:=squareOrder) hQ
    (fun p ph => squareOrder_pos (hs p ph).1 (hs p ph).2)
    (fun p ph q hpr hdiv => mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((mem_filter.mp ph).2 q hpr hdiv)),hpr⟩)
    (fun p ph => ha p (hsub ph))
  refine ⟨D,b%D,hd,Nat.mod_lt _ hd,hb.trans ?_,?_,?_⟩
  · refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcard) hprod).trans_eq ?_
    rw [← pow_add,shortStrideExponent]; congr 1; omega
  · intro q hq
    rw [hsm q hq]
    exact ⟨hqle q,fun h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hq⟩⟩
  intro p ph h j
  have he : b%D + D*j ≡ b [MOD D] := by simp [Nat.ModEq]
  exact havoid _ he p (mem_filter.mpr ⟨ph,h⟩)

#print axioms Erdos11.shortStride_exists

theorem ShortStride.large_dvd {P : Finset ℕ} {K y D b p q : ℕ} {c : ℕ → ℕ}
    (s : ShortStride P K y D b c) (hq : q.Prime) (h : y < q) (hd : q ∣ squareOrder p) :
    q ∣ strideOrder D p := by
  have hm : q ∣ (squareOrder p).gcd D * strideOrder D p :=
    hd.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left (squareOrder p) D)).symm.dvd
  exact (hq.dvd_mul.mp hm).resolve_left fun h' =>
    h.not_ge ((s.smooth q hq).mp (h'.trans (Nat.gcd_dvd_right ..)))

theorem orderSmooth_of_small {p y : ℕ} (hp : p.Prime) (ho : Odd p) (hy : p ≤ y) :
    orderSmooth y p := by
  intro q hq hd
  rcases hq.dvd_mul.mp (hd.trans (squareOrder_dvd hp ho)) with h | h
  · exact (Nat.le_of_dvd hp.pos h).trans hy
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h).trans ((Nat.sub_le ..).trans hy)

#print axioms Erdos11.ShortStride.large_dvd
#print axioms Erdos11.orderSmooth_of_small

theorem strideOrder_pos {p : ℕ} (hp : p.Prime) (ho : Odd p) (D : ℕ) :
    0 < strideOrder D p :=
  Nat.div_pos (Nat.le_of_dvd (squareOrder_pos hp ho) (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ (squareOrder_pos hp ho))

#print axioms Erdos11.strideOrder_pos

private theorem stride_classes {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ) (D b : ℕ) :
    ∃ r : ℕ → ℕ, ∀ p ∈ P, ∀ j, b + D*j ≡ c p [MOD squareOrder p] →
      j ≡ r p [MOD strideOrder D p] := by
  have hm (p : ℕ) : ∃ r, ∀ j, b + D*j ≡ c p [MOD squareOrder p] →
      b + D*r ≡ c p [MOD squareOrder p] := by
    by_cases h : ∃ r, b + D*r ≡ c p [MOD squareOrder p]
    · obtain ⟨r,hr⟩ := h
      exact ⟨r,fun _ _ => hr⟩
    exact ⟨0,fun j hj => (h ⟨j,hj⟩).elim⟩
  choose r hr using hm
  refine ⟨r,?_⟩
  intro p ph j hj
  exact Nat.ModEq.cancel_left_div_gcd (squareOrder_pos (hp p ph).1 (hp p ph).2)
    (Nat.ModEq.add_left_cancel' b (hj.trans (hr p j hj).symm))

structure ForbiddenResidues (Q : Finset ℕ) (A : ℕ → Finset ℕ) (K y X : ℕ) : Prop where
  primes : ∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ X
  range : ∀ q ∈ Q, A q ⊆ Finset.range q
  nonempty : ∀ q ∈ Q, (A q).Nonempty
  excess : (∑ q ∈ Q, ((A q).card-1)) ≤ K

theorem ForbiddenResidues.card {Q : Finset ℕ} {A : ℕ → Finset ℕ} {K y X q : ℕ}
    (h : ForbiddenResidues Q A K y X) (qh : q ∈ Q) : (A q).card ≤ K+1 := by
  have hs : (A q).card-1 ≤ K :=
    (single_le_sum (f:=fun p => (A p).card-1) (fun _ _ => Nat.zero_le _) qh).trans h.excess
  omega

#print axioms Erdos11.ForbiddenResidues.card

private theorem pack_residues {I U : Finset ℕ} {K y X : ℕ} {f : ℕ → ℕ}
    (hs : U ⊆ I) (hk : I.card ≤ U.card + K)
    (hf : ∀ p ∈ U, f p = p) (ht : ∀ p ∈ I, (f p).Prime ∧ y < f p ∧ f p ≤ X)
    (r : ℕ → ℕ) :
    ∃ (Q : Finset ℕ) (A : ℕ → Finset ℕ), ForbiddenResidues Q A K y X ∧
      ∀ p ∈ I, f p ∈ Q ∧ r p % f p ∈ A (f p) := by
  let Q := I.image f
  let A (q : ℕ) := (I.filter fun p => f p = q).image fun p => r p % q
  have hq (q : ℕ) (qh : q ∈ Q) : q.Prime ∧ y < q ∧ q ≤ X := by
    obtain ⟨p,ph,rfl⟩ := mem_image.mp qh
    exact ht p ph
  have hmem (p : ℕ) (ph : p ∈ I) : f p ∈ Q ∧ r p % f p ∈ A (f p) :=
    ⟨mem_image_of_mem _ ph,mem_image.mpr ⟨p,mem_filter.mpr ⟨ph,rfl⟩,rfl⟩⟩
  have hne (q : ℕ) (qh : q ∈ Q) : (A q).Nonempty := by
    obtain ⟨p,ph,rfl⟩ := mem_image.mp qh
    exact ⟨_,(hmem p ph).2⟩
  refine ⟨Q,A,⟨hq,?_,hne,?_⟩,hmem⟩
  · intro q qh a ah
    obtain ⟨p,_,rfl⟩ := mem_image.mp ah
    exact mem_range.mpr (Nat.mod_lt _ (hq q qh).1.pos)
  have hU : U ⊆ Q := fun p ph => mem_image.mpr ⟨p,hs ph,hf p ph⟩
  have hsum : (∑ q ∈ Q, (A q).card) ≤ I.card := by
    calc
      _ ≤ ∑ q ∈ Q, (I.filter fun p => f p = q).card := sum_le_sum fun _ _ => card_image_le
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_le_card (filter_subset ..)
  have he : (∑ q ∈ Q, ((A q).card-1)) + Q.card = ∑ q ∈ Q, (A q).card := by
    calc
      _ = (∑ q ∈ Q, ((A q).card-1)) + ∑ _q ∈ Q, 1 := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun q qh => Nat.sub_add_cancel (card_pos.mpr (hne q qh)))
  have := card_le_card hU
  omega

structure StrideTransfer (P : Finset ℕ) (K y X D b : ℕ) (c : ℕ → ℕ)
    (Q : Finset ℕ) (A : ℕ → Finset ℕ) (W : Finset ℕ) (r : ℕ → ℕ) : Prop where
  stride : ShortStride P K y D b c
  sieve : ForbiddenResidues Q A K y X
  residual : ∀ w ∈ W, w ∈ P ∧ Wieferich w ∧ X < strideOrder D w
  total : W.card + (∑ q ∈ Q, ((A q).card-1)) ≤ K
  hit : ∀ p ∈ P, ∀ j, b+D*j ≡ c p [MOD squareOrder p] →
    (∃ q ∈ Q, j%q ∈ A q) ∨ (p ∈ W ∧ j ≡ r p [MOD strideOrder D p]) ∨
      (¬ Wieferich p ∧ X < p)

theorem ShortStride.transfer {P : Finset ℕ} {K y X D b : ℕ} {c : ℕ → ℕ}
    (s : ShortStride P K y D b c) (hp : OddPrimes P) (hw : WieferichCap P K) :
    ∃ Q A W r, StrideTransfer P K y X D b c Q A W r := by
  let O := P.filter fun p => ¬ Wieferich p ∧ y < p ∧ p ≤ X
  let S := P.filter fun p => Wieferich p ∧ ¬ orderSmooth y p ∧ strideOrder D p ≤ X
  let W := P.filter fun p => Wieferich p ∧ X < strideOrder D p
  let I := O ∪ S
  have hws : W.card + S.card ≤ K := by
    have hd : Disjoint W S := disjoint_left.mpr fun _ wh sh =>
      (mem_filter.mp wh).2.2.not_ge (mem_filter.mp sh).2.2.2
    rw [← card_union_of_disjoint hd]
    exact hw _ (union_subset (filter_subset ..) (filter_subset ..)) (fun _ ph =>
      (mem_union.mp ph).elim (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2.1))
  have hchoice (p : ℕ) : ∃ q : ℕ, (p ∈ O → q = p) ∧
      (p ∈ I → q.Prime ∧ y < q ∧ q ≤ X ∧ q ∣ strideOrder D p) := by
    by_cases ph : p ∈ O
    · obtain ⟨h,hn,hy,hx⟩ := mem_filter.mp ph
      obtain ⟨hp',ho⟩ := hp p h
      exact ⟨p,fun _ => rfl,fun _ => ⟨hp',hy,hx,s.large_dvd hp' hy
        ((dvd_mul_right p _).trans (ordinary_order_dvd hp' ho hn))⟩⟩
    by_cases h : p ∈ S
    · obtain ⟨hm,_,hn,ht⟩ := mem_filter.mp h
      unfold orderSmooth at hn
      push Not at hn
      obtain ⟨q,hq,hd,hgt⟩ := hn
      have hv := s.large_dvd hq hgt hd
      have hu := strideOrder_pos (hp p hm).1 (hp p hm).2 D
      exact ⟨q,fun h => (ph h).elim,fun _ => ⟨hq,hgt,(Nat.le_of_dvd hu hv).trans ht,hv⟩⟩
    exact ⟨p,fun _ => rfl,fun hh => (h ((mem_union.mp hh).resolve_left ph)).elim⟩
  choose f hf hfd using hchoice
  obtain ⟨r,hr⟩ := stride_classes hp c D b
  obtain ⟨Q,A,hforb,hmem⟩ := pack_residues (I:=I) (U:=O) (subset_union_left)
    (card_union_le O S) hf
    (fun p ph => ⟨(hfd p ph).1,(hfd p ph).2.1,(hfd p ph).2.2.1⟩) r
  have he := hforb.excess
  refine ⟨Q,A,W,r,s,⟨hforb.primes,hforb.range,hforb.nonempty,by omega⟩,
    fun _ wh => mem_filter.mp wh,by omega,?_⟩
  intro p ph j hj
  have hn : ¬ orderSmooth y p := fun hd => s.avoid p ph hd j hj
  have hh := hr p ph j hj
  have hbad (h : p ∈ I) : ∃ q ∈ Q, j%q ∈ A q := by
    have hmod : j%f p = r p%f p := hh.of_dvd (hfd p h).2.2.2
    exact ⟨f p,(hmem p h).1,hmod.symm ▸ (hmem p h).2⟩
  by_cases hw' : Wieferich p
  · by_cases ht : X < strideOrder D p
    · exact .inr (.inl ⟨mem_filter.mpr ⟨ph,hw',ht⟩,hh⟩)
    exact .inl (hbad (mem_union.mpr (.inr (mem_filter.mpr ⟨ph,hw',hn,le_of_not_gt ht⟩))))
  by_cases hxp : X < p
  · exact .inr (.inr ⟨hw',hxp⟩)
  have hgt : y < p := lt_of_not_ge (fun h => hn (orderSmooth_of_small (hp p ph).1 (hp p ph).2 h))
  exact .inl (hbad (mem_union.mpr (.inl (mem_filter.mpr ⟨ph,hw',hgt,le_of_not_gt hxp⟩))))

#print axioms Erdos11.ShortStride.transfer

theorem short_progression {P : Finset ℕ} {K y X a : ℕ} (hp : OddPrimes P)
    (hw : WieferichCap P K) (hy : 0 < y)
    {c : ℕ → ℕ} (ha : ∀ p ∈ P, ¬ a ≡ c p [MOD squareOrder p]) :
    ∃ D b Q A W r, StrideTransfer P K y X D b c Q A W r := by
  obtain ⟨D,b,s⟩ := shortStride_exists hp hw hy ha
  exact ⟨D,b,s.transfer hp hw⟩

#print axioms Erdos11.short_progression


private theorem residue_count {u y : ℕ} (hy : 0 < y) (hu : y < u) (H r : ℕ) :
    (((range H).filter fun j => j ≡ r [MOD u]).card:ℚ) ≤ H/(y:ℚ) + 1 := by
  have hc : ((range H).filter fun j => j ≡ r [MOD u]).card ≤ H/u+1 := by
    rw [← card_range (H/u+1)]
    refine card_le_card_of_injOn (fun j => j/u) ?_ ?_
    · intro j jh
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp jh).1).le))
    intro i ih j jh he
    have hm : i%u = j%u := (mem_filter.mp ih).2.trans (mem_filter.mp jh).2.symm
    have hh := Nat.mod_add_div i u
    change i/u = j/u at he
    rw [hm,he] at hh
    exact hh.symm.trans (Nat.mod_add_div j u)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_left (H/u) hu.le).trans (Nat.div_mul_le_self H u)

private theorem residual_count {W : Finset ℕ} {D K y : ℕ} (hy : 0 < y)
    (hw : W.card ≤ K) (hu : ∀ w ∈ W, y < strideOrder D w) (H : ℕ) (r : ℕ → ℕ) :
    ((W.biUnion fun w => (range H).filter fun j =>
      j ≡ r w [MOD strideOrder D w]).card:ℚ) ≤ K*(H/(y:ℚ)+1) := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _w ∈ W, (H/(y:ℚ)+1) := sum_le_sum fun w wh => residue_count hy (hu w wh) H (r w)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (by positivity)

theorem ShortStride.starts {P : Finset ℕ} {K y D b : ℕ} {c : ℕ → ℕ}
    (s : ShortStride P K y D b c) (hp : OddPrimes P) (hw : WieferichCap P K) :
    ∃ T U : Finset ℕ, OddPrimes U ∧ (∀ p ∈ U, p ≤ y) ∧
      (0 ≤ ExpSieve.factor U ∧ ExpSieve.factor U ≤ 1) ∧
      (D:ℚ)*ExpSieve.factor U ≤ T.card*(2:ℚ)^K ∧ ∀ t ∈ T, ShortStride P K y D t c := by
  let S := P.filter (orderSmooth y)
  let U := S.filter fun p => ¬ Wieferich p
  let m (p : ℕ) := D.gcd (squareOrder p)
  let T := ExpSieve.survivors D S m c
  have hs : S ⊆ P := filter_subset ..
  have hu : U ⊆ S := filter_subset ..
  have hu' : OddPrimes U := fun p ph => hp p (hs (hu ph))
  have hdiv (p : ℕ) (ph : p ∈ U) : p ∣ squareOrder p :=
    (dvd_mul_right p _).trans (ordinary_order_dvd (hu' p ph).1 (hu' p ph).2 (mem_filter.mp ph).2)
  have hbound (p : ℕ) (ph : p ∈ U) : p ≤ y :=
    (mem_filter.mp (hu ph)).2 p (hu' p ph).1 (hdiv p ph)
  have hstr : ExpSieve.Structured U m := fun p ph =>
    ⟨(hu' p ph).1,Nat.dvd_gcd ((s.smooth p (hu' p ph).1).mpr (hbound p ph)) (hdiv p ph),
      (Nat.gcd_dvd_right ..).trans (squareOrder_dvd (hu' p ph).1 (hu' p ph).2)⟩
  have hW : (S \ U).card ≤ K := by
    apply hw _ (sdiff_subset.trans hs)
    intro p ph
    obtain ⟨pm,hn⟩ := mem_sdiff.mp ph
    exact of_not_not fun h => hn (mem_filter.mpr ⟨pm,h⟩)
  have hn : ∀ p ∈ S, ¬ b ≡ c p [MOD m p] := by
    intro p ph h
    obtain ⟨x,hx,he⟩ := Nat.chineseRemainder' (n:=D) (m:=squareOrder p) h
    have hb : x%D = b := Eq.trans hx (Nat.mod_eq_of_lt s.start)
    exact s.avoid p (hs ph) (mem_filter.mp ph).2 (x/D) (by rwa [← hb,Nat.mod_add_div])
  have hnonneg (p : ℕ) (ph : p ∈ U) : 0 ≤ 1-1/(p:ℚ) := sub_nonneg.mpr
    (div_le_self (by norm_num) (by exact_mod_cast (hu' p ph).1.one_lt.le))
  refine ⟨T,U,hu',hbound,⟨prod_nonneg hnonneg,
    prod_le_one₀ hnonneg (fun _ _ => sub_le_self _ (by positivity))⟩,?_,?_⟩
  · exact (ExpSieve.count s.pos hu hstr (fun _ _ => Nat.gcd_dvd_left ..) hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hW) (by positivity))
  intro t th
  obtain ⟨ht,hnot⟩ := mem_filter.mp th
  refine ⟨s.pos,mem_range.mp ht,s.bound,s.smooth,?_⟩
  intro p ph h j he
  have hmod : t+D*j ≡ t [MOD D] := by simp [Nat.ModEq]
  exact hnot p (mem_filter.mpr ⟨ph,h⟩) ((hmod.symm.of_dvd (Nat.gcd_dvd_left ..)).trans
    (he.of_dvd (Nat.gcd_dvd_right ..)))

#print axioms Erdos11.ShortStride.starts

private theorem order_weight {P : Finset ℕ} {w : ℕ → ℕ} {d : ℕ}
    (hp : OddPrimes P) (hd : 0 < d) (hw : ∀ p ∈ P, 4^(w p) ≤ p)
    (he : ∀ p ∈ P, orderOf (2 : ZMod p) = d) :
    2*(∑ p ∈ P, w p) ≤ d := by
  have hdv : (∏ p ∈ P, p) ∣ 2^d-1 := by
    refine prod_primes_dvd _ (fun p h => (hp p h).1.prime) ?_
    exact fun p ph => (order_dvd_mersenne _ _).mp (dvd_of_eq (he p ph))
  have hn : 0 < (2:ℕ)^d-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' (by decide))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul,← prod_pow_eq_pow_sum]
  exact (prod_le_prod hw).trans ((Nat.le_of_dvd hn hdv).trans (Nat.sub_le ..))

theorem ordinary_weight_cube {P : Finset ℕ} {w : ℕ → ℕ} {M : ℕ}
    (hp : OddPrimes P) (ho : ∀ p ∈ P, ¬ Wieferich p)
    (ht : ∀ p ∈ P, squareOrder p ≤ M) (hw : ∀ p ∈ P, 4^(w p) ≤ p) :
    (∑ p ∈ P, w p)^3 ≤ 4*M^2 := by
  let N := ∑ p ∈ P, w p
  by_cases hn : 0 < N
  case neg =>
    change N^3 ≤ _
    simp [Nat.eq_zero_of_not_pos hn]
  let S := P.filter fun p => p ≤ N/2
  let T := P.filter fun p => ¬ p ≤ N/2
  let f := fun p => orderOf (2 : ZMod p)
  let m := 2*M/N
  have hs : (∑ p ∈ S, w p) ≤ N/2 := by
    by_cases h : 0 < N/2
    · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
      rw [← prod_pow_eq_pow_sum]
      exact (prod_le_prod (fun p ph => hw p (mem_filter.mp ph).1)).trans (prime_product h
        (fun p ph => (hp p (mem_filter.mp ph).1).1) (fun _ ph => (mem_filter.mp ph).2))
    have he : S = ∅ := eq_empty_of_forall_notMem fun p ph => h
      ((hp p (mem_filter.mp ph).1).1.pos.trans_le (mem_filter.mp ph).2)
    simp [he]
  have hmap (p : ℕ) (ph : p ∈ T) : f p ∈ Icc 1 m := by
    obtain ⟨ph,hle⟩ := mem_filter.mp ph
    obtain ⟨hpr,hodd⟩ := hp p ph
    have hd : p*f p ≤ M := (Nat.le_of_dvd (squareOrder_pos hpr hodd)
      (ordinary_order_dvd hpr hodd (ho p ph))).trans (ht p ph)
    refine mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (prime_order_dvd hpr hodd)
      (Nat.sub_pos_of_lt hpr.one_lt),(Nat.le_div_iff_mul_le hn).mpr ?_⟩
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (by omega : N ≤ 2*p)).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hd)
  have hT : 2*(∑ p ∈ T, w p) ≤ m*m := by
    rw [← sum_fiberwise_of_maps_to (s:=T) (t:=Icc 1 m) (g:=f) hmap,mul_sum]
    refine le_trans (b:=∑ _d ∈ Icc 1 m, m) (sum_le_sum ?_) ?_
    · intro d dh
      refine (order_weight (fun p ph => hp p (mem_filter.mp (mem_filter.mp ph).1).1)
        (mem_Icc.mp dh).1 (fun p ph => hw p (mem_filter.mp (mem_filter.mp ph).1).1)
        (fun _ ph => (mem_filter.mp ph).2)).trans (mem_Icc.mp dh).2
    simp [Nat.card_Icc]
  have he : (∑ p ∈ S, w p) + (∑ p ∈ T, w p) = N :=
    sum_filter_add_sum_filter_not P (fun p => p ≤ N/2) w
  have hm : N ≤ m*m := by omega
  calc
    _ = N*(N*N) := by unfold N; ring
    _ ≤ m*m*(N*N) := Nat.mul_le_mul_right _ hm
    _ = (m*N)^2 := by ring
    _ ≤ (2*M)^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _
    _ = _ := by ring

#print axioms Erdos11.ordinary_weight_cube

theorem ordinary_count_cube {P : Finset ℕ} {j M : ℕ}
    (hp : OddPrimes P) (ho : ∀ p ∈ P, ¬ Wieferich p)
    (ht : ∀ p ∈ P, squareOrder p ≤ M) (hw : ∀ p ∈ P, 4^j ≤ p) :
    (j*P.card)^3 ≤ 4*M^2 := by
  simpa only [sum_const,smul_eq_mul,mul_comm P.card] using
    ordinary_weight_cube (w:=fun _ => j) hp ho ht hw

#print axioms Erdos11.ordinary_count_cube

noncomputable def ordinaryTail (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P.filter fun p => ¬ Wieferich p ∧ 4^j < p

noncomputable def ordinaryTailClasses (P : Finset ℕ) (j L : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  (ordinaryTail P j).biUnion fun p => hitClass L p (c p)

theorem ordinaryTailClasses_bound {P : Finset ℕ} {j L : ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) :
    ((ordinaryTailClasses P j L c).card:ℚ) ≤ L*(10/(2:ℚ)^j) + (ordinaryTail P j).card := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have ho : OddPrimes (ordinaryTail P j) := fun p ph => hp p (mem_filter.mp ph).1
  have hs := ordinary_tail j ho (fun _ ph => (mem_filter.mp ph).2.1)
    (fun _ ph => (mem_filter.mp ph).2.2.le)
  refine (sum_le_sum (s:=ordinaryTail P j) (fun p ph =>
    hitClass_interval (squareOrder_pos (ho p ph).1 (ho p ph).2) L (c p))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl

#print axioms Erdos11.ordinaryTailClasses_bound

theorem ordinaryTail_bound {P : Finset ℕ} {j K L : ℕ}
    (hp : OddPrimes P) (hj : 0 < j)
    (ht : ∀ p ∈ P, ¬ Wieferich p → 2^(3*K+42)*(squareOrder p)^2 ≤ L^3) :
    32*(2*(128*j+4))*2^K*(ordinaryTail P j).card ≤ L := by
  let R := ordinaryTail P j
  by_cases h : R.Nonempty
  case neg => simp [show ordinaryTail P j = ∅ from not_nonempty_iff_eq_empty.mp h]
  obtain ⟨q,qh,hq⟩ := exists_max_image R squareOrder h
  have hh := ordinary_count_cube (j:=j)
    (fun p ph => hp p (mem_filter.mp ph).1)
    (fun _ ph => (mem_filter.mp ph).2.1) hq (fun _ ph => (mem_filter.mp ph).2.2.le)
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ ≤ (8448*2^K*(j*R.card))^3 := by
      refine Nat.pow_le_pow_left ((Nat.mul_le_mul_right R.card
        (Nat.mul_le_mul_right (2^K) (by omega : 32*(2*(128*j+4)) ≤ 8448*j))).trans_eq ?_) _
      ring
    _ ≤ (8448*2^K)^3*(4*(squareOrder q)^2) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hh
    _ = 8448^3*4*2^(3*K)*(squareOrder q)^2 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm K 3]
      ring
    _ ≤ 2^42*2^(3*K)*(squareOrder q)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = 2^(3*K+42)*(squareOrder q)^2 := by rw [pow_add,mul_comm (2^42)]
    _ ≤ L^3 := ht q (mem_filter.mp qh).1 (mem_filter.mp qh).2.1

#print axioms Erdos11.ordinaryTail_bound

theorem StrideTransfer.fiber {P Q W S T : Finset ℕ} {K y j D b H L : ℕ}
    {c r : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (h : StrideTransfer P K y (4^j) D b c Q A W r)
    (hl : D*H ≤ L)
    (hS : ∀ i < L, i ∈ S ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p])
    (hT : ∀ i ∈ T, i < H ∧ ∀ q ∈ Q, i%q ∉ A q) :
    (T.card:ℚ) ≤ ((S ∪ ordinaryTailClasses P j L c).filter fun x => x%D = b).card +
      K*(H/(4:ℚ)^j+1) := by
  let B := W.biUnion fun w => (range H).filter fun i => i ≡ r w [MOD strideOrder D w]
  let E := ordinaryTailClasses P j L c
  let F := (S ∪ E).filter fun x => x%D = b
  have hd := h.stride.pos
  have hb := h.stride.start
  have hB : (B.card:ℚ) ≤ K*(H/(4:ℚ)^j+1) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using residual_count (y:=4^j) (by positivity)
      ((Nat.le_add_right _ _).trans h.total) (fun w wh => (h.residual w wh).2.2) H r
  have hcount : (T \ B).card ≤ F.card := by
    refine card_le_card_of_injOn (fun i => b+D*i) ?_ ?_
    · intro i ih
      obtain ⟨it,hn⟩ := mem_sdiff.mp ih
      obtain ⟨hi,ha⟩ := hT i it
      have hlt : b+D*i < L := by
        have hmul := (Nat.mul_le_mul_left D (show i+1 ≤ H from hi)).trans hl
        rw [Nat.mul_succ] at hmul
        omega
      refine mem_filter.mpr ⟨?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]⟩
      rcases hS _ hlt with hs | ⟨p,ph,hm⟩
      · exact mem_union.mpr (.inl hs)
      rcases h.hit p ph i hm with ⟨q,qh,hq⟩ | ⟨pw,hw⟩ | hh
      · exact (ha q qh hq).elim
      · exact (hn (mem_biUnion.mpr ⟨p,pw,mem_filter.mpr ⟨mem_range.mpr hi,hw⟩⟩)).elim
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ph,hh⟩,
        mem_filter.mpr ⟨mem_range.mpr hlt,hm⟩⟩))
    intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  have hs : T ⊆ (T \ B) ∪ B := by
    intro i ih
    exact mem_union.mpr (or_iff_not_imp_right.mpr (fun hn => mem_sdiff.mpr ⟨ih,hn⟩))
  have hcard : T.card ≤ F.card + B.card :=
    (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right hcount _))
  exact (Nat.cast_le.mpr hcard).trans (by
    rw [Nat.cast_add]
    exact add_le_add le_rfl hB)

#print axioms Erdos11.StrideTransfer.fiber

end Erdos11
end

@[expose] public section
open Finset
open scoped Classical
namespace Erdos11
open IntervalSieve

theorem ForbiddenResidues.sift {Q U : Finset ℕ} {A : ℕ → Finset ℕ} {K y j H : ℕ}
    (h : ForbiddenResidues Q A K y (4^j))
    (hy : 2 ≤ y) (hk : 2*K < y) (hj : 0 < j) (hx : y ≤ 4^j)
    (hu : OddPrimes U) (hsu : ∀ p ∈ U, p ≤ y)
    (hf : 0 ≤ ExpSieve.factor U ∧ ExpSieve.factor U ≤ 1)
    (hH : 4*(2*(128*j+4))*2^(42*(2*j)) ≤ H) :
    (H:ℚ) ≤ 2*(2*(128*j+4))*ExpSieve.factor U*(sifted Q A H 0 1).card := by
  have hp (p) (ph : p ∈ Q) := (h.primes p ph).1
  have ho : OddPrimes Q := by
    intro p ph
    have := (h.primes p ph).2.1
    exact ⟨hp p ph,(hp p ph).odd_of_ne_two (by omega)⟩
  have hs : ∀ p ∈ Q, y < p ∧ p ≤ 2^(2*j) := by
    intro p ph
    rw [pow_mul]
    exact (h.primes p ph).2
  have hd : Disjoint U Q := disjoint_left.mpr fun p ph qh => (hs p qh).1.not_ge (hsu p ph)
  have hb := ExpSieve.prime_factor_lower (by omega : 0 < 2*j) (P:=U ∪ Q)
    (fun p ph => (mem_union.mp ph).elim (hu p) (ho p))
    (fun p ph => (mem_union.mp ph).elim (fun h => (hsu p h).trans (by rw [pow_mul]; exact hx))
      (fun h => (hs p h).2))
  rw [prod_union hd,← mul_assoc,← ExpSieve.factor] at hb
  have he := (Nat.mul_le_mul_left _ h.excess).trans_lt hk
  have hv := volume_from_primes (by omega : 0 < y) ho (fun p ph => (hs p ph).1) h.nonempty
    he.le (mul_nonneg (by positivity) hf.1) hb
  refine (population (a:=0) (B:=2*(128*j+4)) hy ho hs h.range h.nonempty he
    (fun p _ => Nat.coprime_one_left _) hf ?_ hH).trans ?_
  · push_cast
    push_cast at hv
    linarith only [hv]
  push_cast
  exact le_rfl

#print axioms Erdos11.ForbiddenResidues.sift

private theorem fiber_budget {K j B H T S : ℕ} {u : ℚ} (hu : 0 ≤ u ∧ u ≤ 1)
    (hk : 8*B*K ≤ H) (hx : 8*B*K ≤ 4^j)
    (hc : (H:ℚ) ≤ 2*B*u*T)
    (hs : (T:ℚ) ≤ S + K*(H/(4:ℚ)^j+1)) :
    (H:ℚ) ≤ 4*B*u*S := by
  have hk' : (8:ℚ)*B*K ≤ H := by exact_mod_cast hk
  have hx' : (8:ℚ)*B*K*(H/(4:ℚ)^j) ≤ H := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (H:ℚ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity : (0:ℚ) ≤ 4*B) hu.1)
  have hm := mul_le_mul_of_nonneg_left hu.2
    (by positivity : (0:ℚ) ≤ 4*B*K*(H/(4:ℚ)^j+1))
  linarith only [hk',hx',hc,hh,hm]

private theorem combine_fibers {T S E : Finset ℕ} {D K H L B : ℕ} {F : ℚ}
    (hf : 0 < F) (hd : (D:ℚ)*F ≤ T.card*(2:ℚ)^K)
    (hl : L ≤ 2*D*H)
    (hb : ∀ t ∈ T, (H:ℚ) ≤ 4*B*F*((S ∪ E).filter fun i => i%D = t).card) :
    (L:ℚ) ≤ 8*B*2^K*(S.card+(E.card:ℚ)) := by
  have ht := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter] at ht
  have hs := (card_le_card (filter_subset (fun i => i%D ∈ T) (S ∪ E))).trans (card_union_le ..)
  have hc := ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by positivity))
  rw [Nat.cast_add] at hc
  apply le_of_mul_le_mul_right _ hf
  calc
    _ ≤ 2*D*H*F := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hf.le
    _ = (D*F)*(2*H) := by ring
    _ ≤ (T.card*2^K)*(2*H) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (T.card*(H:ℚ))*(2*2^K) := by ring
    _ ≤ (4*B*F*(S.card+(E.card:ℚ)))*(2*2^K) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private theorem tail_budget {S E R K L j B : ℕ}
    (ht : 320*B*2^K ≤ 2^j) (hr : 32*B*2^K*R ≤ L)
    (hc : (L:ℚ) ≤ 8*B*2^K*((S:ℚ)+E))
    (he : (E:ℚ) ≤ L*(10/(2:ℚ)^j)+R) :
    L ≤ 16*B*2^K*S := by
  have h1 : (32:ℚ)*B*2^K*(L*(10/(2:ℚ)^j)) ≤ L := by
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have ht' : (320:ℚ)*B*2^K ≤ 2^j := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℚ) L)]
  have h2 : (32:ℚ)*B*2^K*R ≤ L := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_left he (by positivity : (0:ℚ) ≤ 32*B*2^K)
  exact_mod_cast (show (L:ℚ) ≤ 16*B*2^K*S by linarith only [h1,h2,hh,hc])

theorem WieferichCap.interval_count {P S : Finset ℕ} {K j L a : ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K)
    (ha : ∀ p ∈ P, ¬ a ≡ c p [MOD squareOrder p])
    (hs : ∀ i < L, i ∈ S ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p])
    (hj : 0 < j) (hy : 2*(K+1) ≤ 4^j) (hx : 8*(2*(128*j+4))*K ≤ 4^j)
    (hm : 320*(2*(128*j+4))*2^K ≤ 2^j)
    (hr : 32*(2*(128*j+4))*2^K*(ordinaryTail P j).card ≤ L)
    (hl : 4*(2*(128*j+4))*2^(42*(2*j))*2^(7*K+6) ≤ L) :
    L ≤ 16*(2*(128*j+4))*2^K*S.card := by
  let y := 2*(K+1)
  let B := 2*(128*j+4)
  obtain ⟨D,b,s⟩ := shortStride_exists hp hw (by unfold y; omega : 0 < y) ha
  obtain ⟨T,U,hu,hsu,hf,hd,hts⟩ := s.starts hp hw
  let H := L/D
  have hD : D ≤ 2^(7*K+6) := s.bound.trans (Nat.pow_le_pow_right (by decide)
    (by unfold shortStrideExponent y; omega))
  have hH : 4*B*2^(42*(2*j)) ≤ H :=
    (Nat.le_div_iff_mul_le s.pos).mpr ((Nat.mul_le_mul_left _ hD).trans hl)
  have hX : 4^j ≤ H := by
    rw [show 4^j = 2^(2*j) by rw [pow_mul (2:ℕ) 2]; rfl]
    exact (Nat.pow_le_pow_right (by decide) (show 2*j ≤ 42*(2*j) by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by unfold B; positivity)).trans hH)
  have hhigh : L ≤ 2*D*H := by
    have hle := Nat.le_mul_of_pos_right D (show 0 < H from (by positivity : 0 < 4^j).trans_le hX)
    have he : L%D+D*H = L := Nat.mod_add_div ..
    have := Nat.mod_lt L s.pos
    rw [mul_assoc]
    omega
  have hpos : 0 < ExpSieve.factor U :=
    prod_pos fun p ph => sub_pos.mpr ((div_lt_one (by exact_mod_cast (hu p ph).1.pos :
      (0:ℚ) < p)).mpr (by exact_mod_cast (hu p ph).1.one_lt))
  refine tail_budget hm hr (combine_fibers hpos hd hhigh ?_) (ordinaryTailClasses_bound (c:=c) hp)
  intro t th
  obtain ⟨Q,A,W,r,h⟩ := (hts t th).transfer (X:=4^j) hp hw
  have hcount := h.sieve.sift (by unfold y; omega) (by unfold y; omega) hj hy hu hsu hf hH
  refine fiber_budget hf (hx.trans hX) hx ?_ (h.fiber (T:=sifted Q A H 0 1) (Nat.mul_div_le _ _) hs ?_)
  · push_cast
    exact hcount
  intro i ih
  simpa only [sifted,mem_filter,mem_range,one_mul,zero_add] using ih

#print axioms Erdos11.WieferichCap.interval_count

def sieveLength (N : ℕ) := 2^(91*N+85*N.log2+1864)

def sieveGap (N : ℕ) : ℚ := 1/(2:ℚ)^(N+N.log2+17)

theorem sieveGap_pos (N : ℕ) : 0 < sieveGap N := by unfold sieveGap; positivity

#print axioms Erdos11.sieveGap_pos

private theorem sieve_parameters {K N : ℕ} (hK : K < N) :
    let j := N+N.log2+22
    let B := 2*(128*j+4)
    2*(K+1) ≤ 4^j ∧ 8*B*K ≤ 4^j ∧ 320*B*2^K ≤ 2^j ∧
    4*B*2^(42*(2*j))*2^(7*K+6) ≤ sieveLength N ∧ 16*B*2^K ≤ 2^(N+N.log2+17) := by
  intro j B
  have hn : N.log2 ≤ N := Nat.log2_le_self _
  have hb : B ≤ 2^(N.log2+14) := by
    rw [show N.log2+14 = N.log2+1+13 by omega,pow_add _ _ 13]
    have h := Nat.lt_log2_self (n:=N)
    unfold B j
    omega
  have hk : K+1 ≤ 2^N := (show K+1 ≤ N from hK).trans Nat.lt_two_pow_self.le
  have hj : 4^j = 2^(2*j) := by rw [pow_mul (2:ℕ) 2 j]; rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine (Nat.mul_le_mul_left 2 hk).trans ?_
    rw [hj,mul_comm 2,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hb) ((Nat.le_succ K).trans hk)).trans ?_
    rw [hj,show 8=(2:ℕ)^3 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  · refine (Nat.mul_le_mul_right (2^K) (Nat.mul_le_mul (by decide : 320 ≤ 2^9) hb)).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hb))).trans ?_
    rw [show 4=(2:ℕ)^2 by decide,← pow_add,← pow_add,← pow_add]
    unfold sieveLength
    exact Nat.pow_le_pow_right (by decide) (by unfold j; linarith only [hK])
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hb)).trans ?_
  rw [show 16=(2:ℕ)^4 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem WieferichCap.windows_of_size {P : Finset ℕ} {K N L : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hK : K < N) (hL : sieveLength N ≤ L)
    (hr : let j := N+N.log2+22
          32*(2*(128*j+4))*2^K*(ordinaryTail P j).card ≤ L) :
    LocalWindow P L (sieveGap N) := by
  intro U hu c hno S hs
  have hp' : OddPrimes U := fun p ph => hp p (hu ph)
  have h : ¬∀ i, ∃ p ∈ U, i ≡ c p [MOD squareOrder p] := hno
  push Not at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨hy,hx,hm,hl,hg⟩ := sieve_parameters hK
  have hsub (j : ℕ) : ordinaryTail U j ⊆ ordinaryTail P j := filter_subset_filter _ hu
  have hcount := interval_count hp' (hw.mono hu) ha hs (by omega) hy hx hm
    ((Nat.mul_le_mul_left _ (card_le_card (hsub _))).trans hr) (hl.trans hL)
  have hfinal := hcount.trans (Nat.mul_le_mul_right _ hg)
  rw [sieveGap,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast hfinal

#print axioms Erdos11.WieferichCap.windows_of_size

theorem WieferichCap.windows_of_growth {P : Finset ℕ} {K N L : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hK : K < N) (hL : sieveLength N ≤ L)
    (ht : ∀ p ∈ P, ¬ Wieferich p → 2^(3*K+42)*(squareOrder p)^2 ≤ L^3) :
    LocalWindow P L (sieveGap N) :=
  windows_of_size hp hw hK hL (ordinaryTail_bound hp (by omega) ht)

#print axioms Erdos11.WieferichCap.windows_of_growth

theorem WieferichCap.power_windows {P : Finset ℕ} {K N L : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hK : K < N) (hL : sieveLength N ≤ L)
    (ht : ∀ p ∈ P, ¬ Wieferich p → (squareOrder p)^60 ≤ L^89) :
    LocalWindow P L (sieveGap N) := by
  have hb : (2^(3*K+42))^30 ≤ L := by
    rw [← pow_mul]
    refine le_trans ?_ hL
    exact Nat.pow_le_pow_right (by decide) (by linarith only [hK,Nat.zero_le N.log2])
  refine windows_of_growth hp hw hK hL (fun p ph hn => ?_)
  apply (Nat.pow_le_pow_iff_left (by decide : 30 ≠ 0)).mp
  rw [mul_pow,← pow_mul (squareOrder p),← pow_mul L]
  exact (Nat.mul_le_mul hb (ht p ph hn)).trans_eq (by rw [← pow_succ'])

#print axioms Erdos11.WieferichCap.power_windows

theorem WieferichCap.short_windows {P : Finset ℕ} {K C N L : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (ht : ∀ p ∈ P, squareOrder p ≤ C*L)
    (hK : K < N) (hC : C+1 ≤ 2^N) (hL : sieveLength N ≤ L) :
    LocalWindow P L (sieveGap N) := by
  have hb : 2^(3*K+42)*C^2 ≤ L := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_succ C).trans hC) 2)).trans ?_
    rw [← pow_mul,← pow_add]
    refine le_trans ?_ hL
    exact Nat.pow_le_pow_right (by decide) (by linarith only [hK,Nat.zero_le N.log2])
  refine windows_of_growth hp hw hK hL (fun p ph _ => ?_)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht p ph) 2)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact (Nat.mul_le_mul_right _ hb).trans_eq (by ring)

#print axioms Erdos11.WieferichCap.short_windows

end Erdos11
end
