module

public import OrderChains
public import PeriodGrids
public import LiftSlope
import all Covers

@[expose] public section
open Finset Filter
namespace Erdos11

theorem MinimalExponentCover.period {P : Finset ℕ} {c : ℕ → ℕ} (hc : MinimalExponentCover P c)
    (hp : OddPrimes P) : coverPeriod P = P.lcm (fun p => orderOf (2 : ZMod p)) := by
  let L := P.lcm (fun p => orderOf (2 : ZMod p))
  have hl (p : ℕ) (ph : p ∈ P) : orderOf (2 : ZMod p) ∣ L :=
    dvd_lcm (f := fun q => orderOf (2 : ZMod q)) ph
  refine Nat.dvd_antisymm (lcm_dvd ?_) (lcm_dvd ?_)
  · intro p ph
    obtain ⟨h,ho⟩ := hp p ph
    change squareOrder p ∣ L
    by_cases hw : Wieferich p
    · rw [← wieferich_prime_order_eq hw]
      exact hl p ph
    have hd : p ∣ squareOrder p := by
      by_contra hn
      exact hw ((wieferich_iff h ho).mpr hn)
    have hs := prime_saturation hp hc h ⟨p,ph,hd⟩
    have hdiv : p ∣ L := by
      by_contra hn
      have hb : (P.filter fun q => p ∣ squareOrder q) ⊆ {p} := by
        intro q qh
        obtain ⟨hm,hdq⟩ := mem_filter.mp qh
        obtain ⟨hq,hoq⟩ := hp q hm
        rcases h.dvd_mul.mp (hdq.trans (squareOrder_dvd_lift hq hoq)) with h1|h1
        · exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq h hq).mp h1).symm
        exact False.elim (hn (h1.trans (hl q hm)))
      have hz := hs.trans (card_le_card hb)
      rw [card_singleton] at hz
      exact h.one_lt.not_ge hz
    have hcop := (Nat.coprime_of_lt_prime (Nat.sub_pos_of_lt h.one_lt).ne'
      (Nat.sub_lt h.pos Nat.one_pos) h).of_dvd_right (prime_order_dvd h ho)
    exact (squareOrder_dvd_lift h ho).trans (hcop.mul_dvd_of_dvd_of_dvd hdiv (hl p ph))
  intro p ph
  have hd : squareOrder p ∣ coverPeriod P :=
    dvd_lcm (f := fun q => orderOf (2 : ZMod (q^2))) ph
  exact (order_dvd_mersenne p _).mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans
    ((order_dvd_mersenne (p^2) _).mp hd))

def AllClasses (d : ℕ) : Prop := ∀ a : ℕ, Odd a → ∃ i : ℕ, Odd (a+d*i) ∧ One (a+d*i)

theorem allClasses_iff {d : ℕ} (hd : 0 < d) :
    AllClasses d ↔ ∀ (P : Finset ℕ) (c : ℕ → ℕ), OddPrimes P → (∀ p ∈ P, p^2 ∣ d) →
      ¬ MinimalExponentCover P c := by
  constructor
  · intro h P c hp hdiv hc
    obtain ⟨r,hr⟩ := (square_cover_iff_exponent_cover hp).mpr ⟨c,hc.1⟩
    let Q := insert 2 P
    let b := fun p => if p = 2 then 1 else r p
    have hpr (p : ℕ) (ph : p ∈ Q) : p.Prime := by
      rcases mem_insert.mp ph with rfl|pm
      · exact Nat.prime_two
      exact (hp p pm).1
    have hn (p : ℕ) (ph : p ∈ Q) : p^2 ≠ 0 := pow_ne_zero _ (hpr p ph).ne_zero
    have hcpr : Set.Pairwise (Q : Set ℕ) (fun p q => (p^2).Coprime (q^2)) :=
      fun p ph q qh ne => Nat.coprime_pow_primes 2 2 (hpr p ph) (hpr q qh) ne
    let a := Nat.chineseRemainderOfFinset b (fun p => p^2) Q hn hcpr
    have ha : Odd a.val := Nat.odd_iff.mpr
      ((a.prop 2 (mem_insert_self ..)).of_dvd (by decide : 2 ∣ (2:ℕ)^2))
    obtain ⟨i,_,k,j,hk,he⟩ := h _ ha
    obtain ⟨p,ph,hm⟩ := hr j
    have hp2 : p ≠ 2 := by have := Nat.odd_iff.mp (hp p ph).2; omega
    have hab := a.prop p (mem_insert_of_mem ph)
    rw [show b p = r p from ite_eq_right hp2] at hab
    have hda : a.val + d*i ≡ a.val [MOD d] :=
      Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    have hz := hm.trans (((hda.of_dvd (hdiv p ph)).trans hab).symm)
    rw [he,Nat.right_modEq_add_iff,pow_two] at hz
    exact Nat.squarefree_iff_prime_squarefree.mp hk p (hp p ph).1 hz
  intro h a ha
  by_contra! hn
  obtain ⟨P,hp,hdiv,c,hc⟩ := progression_cover (by positivity : 0 < 2*d) ha (by
    intro i j k hk he
    have ho := ha.add_even ((even_two.mul_right d).mul_right i)
    rw [show 2*d*i = d*(2*i) by ring] at ho he
    exact hn (2*i) ho ⟨k,j+1,hk,he⟩)
  obtain ⟨S,hs,_,hmin⟩ := minimal_exponent_subcover hc
  exact h S c (fun p ph => hp p (hs ph))
    (fun p ph => (show Odd (p^2) from (hp p (hs ph)).2.pow).coprime_two_right.dvd_of_dvd_mul_left
      (hdiv p (hs ph))) hmin

theorem allClasses_descent {d m : ℕ} (hd : 0 < d)
    (hm : ∀ p : ℕ, p.Prime → Odd p → p^2 ∣ d → p ∣ 2^m-1) :
    AllClasses d ↔ AllClasses (d.gcd (2^m-1)) := by
  rw [allClasses_iff hd, allClasses_iff (Nat.gcd_pos_of_pos_left _ hd)]
  constructor
  · exact fun h P c hp hdiv => h P c hp fun p ph => (hdiv p ph).trans (Nat.gcd_dvd_left ..)
  intro h P c hp hdiv hc
  have ht : coverPeriod P ∣ m := by
    rw [hc.period hp]
    exact lcm_dvd fun p ph => (order_dvd_mersenne p m).mpr (hm p (hp p ph).1 (hp p ph).2 (hdiv p ph))
  refine h P c hp (fun p ph => Nat.dvd_gcd (hdiv p ph) ?_) hc
  exact (order_dvd_mersenne (p^2) m).mp
    ((dvd_lcm (f := fun q => orderOf (2 : ZMod (q^2))) ph).trans ht)

theorem allClasses_power {d m e : ℕ} (hd : 0 < d) (h1 : 2^m-1 ∣ d) (h2 : d ∣ (2^m-1)^e) :
    AllClasses d ↔ AllClasses (2^m-1) := by
  rw [allClasses_descent (m := m) hd (fun p hp _ ph =>
    hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (ph.trans h2)))]
  rw [Nat.gcd_eq_right h1]

theorem allClasses_density {d : ℕ} (hd : 0 < d) :
    AllClasses d ↔ ∀ a : ℕ, Odd a → ∀ K B : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => Odd (a+d*i) ∧ powerRun (a+d*i) K B) N := by
  classical
  constructor
  · intro h a ha K B
    obtain ⟨i,hi,hg⟩ := h a ha
    exact (local_power_run K B).positive_on_progression hd ⟨i,hi,hi,hg⟩
  intro h a ha
  obtain ⟨c,_,hc⟩ := h a ha 1 0
  obtain ⟨N,hN,hpos⟩ := (hc.and (eventually_gt_atTop 0)).exists
  have hcard : 0 < countBelow (fun i => Odd (a+d*i) ∧ powerRun (a+d*i) 1 0) N :=
    Nat.pos_of_mul_pos_left (hpos.trans_le hN)
  unfold countBelow at hcard
  obtain ⟨t,ht⟩ := card_pos.mp hcard
  simp only [mem_filter] at ht
  obtain ⟨ho,u,L,_,_,he⟩ := ht.2
  obtain ⟨k,hk,hke⟩ := he 0 (by decide)
  exact ⟨t,ho,k,u+0*L,hk,hke⟩

theorem fermatPrefix_dvd {J p : ℕ} :
    p ∈ fermatPrefix J ↔ p.Prime ∧ Odd p ∧ p^2 ∣ 2^(2^J)-1 := by
  rw [fermatPrefix_spec, ← order_dvd_mersenne]
  constructor
  · rintro ⟨hp,ho,i,hi,he⟩
    exact ⟨hp,ho,he.dvd.trans (Nat.pow_dvd_pow 2 hi)⟩
  rintro ⟨hp,ho,h⟩
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases i with
  | zero =>
    have h1 := (order_dvd_mersenne (p^2) 1).mp (by simpa using he.dvd)
    have h2 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h1
    exact False.elim (hp.not_dvd_one (by simpa using h2))
  | succ i => exact ⟨hp,ho,i,hi,he⟩

theorem fermat_classes (J : ℕ) :
    AllClasses (2^(2^J)-1) ↔ fermatMass J < 1 := by
  have hpos : 0 < 2^(2^J)-1 := Nat.sub_pos_of_lt
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.two_pow_pos J).ne')
  rw [allClasses_iff hpos, ← not_le, ← fermat_cover_iff]
  constructor
  · rintro h ⟨c,hc⟩
    obtain ⟨S,hs,_,hm⟩ := minimal_exponent_subcover hc
    exact h S c (fun p ph => fermatPrefix_primes J p (hs ph))
      (fun _ ph => (fermatPrefix_dvd.mp (hs ph)).2.2) hm
  intro h P c hp hd hc
  apply h
  refine ⟨c,fun j => ?_⟩
  obtain ⟨p,ph,he⟩ := hc.1 j
  exact ⟨p,fermatPrefix_dvd.mpr ⟨(hp p ph).1,(hp p ph).2,hd p ph⟩,he⟩

theorem fermat_runs {d J e : ℕ} (hd : 0 < d) (h₁ : 2^(2^J)-1 ∣ d) (h₂ : d ∣ (2^(2^J)-1)^e) :
    fermatMass J < 1 ↔ ∀ a : ℕ, Odd a → ∀ K B : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => Odd (a+d*i) ∧ powerRun (a+d*i) K B) N := by
  rw [← allClasses_density hd, allClasses_power hd h₁ h₂, fermat_classes]

#print axioms Erdos11.MinimalExponentCover.period
#print axioms Erdos11.allClasses_iff
#print axioms Erdos11.allClasses_descent
#print axioms Erdos11.allClasses_power
#print axioms Erdos11.allClasses_density
#print axioms Erdos11.fermatPrefix_dvd
#print axioms Erdos11.fermat_classes
#print axioms Erdos11.fermat_runs

theorem MinimalExponentCover.outside {P : Finset ℕ} {c : ℕ → ℕ} (hc : MinimalExponentCover P c)
    (hp : OddPrimes P) (ht : ∀ p ∈ P, Wieferich p → ∀ q ∈ P, ¬q ∣ squareOrder p) :
    ∀ p ∈ P, Wieferich p := by
  classical
  intro u uh
  by_contra hu
  let A := P.filter fun p => ¬Wieferich p
  obtain ⟨p,ph,hm⟩ := exists_max_image A id ⟨u,mem_filter.mpr ⟨uh,hu⟩⟩
  obtain ⟨pu,pn⟩ := mem_filter.mp ph
  obtain ⟨hpr,ho⟩ := hp p pu
  have hd : p ∣ squareOrder p := by
    by_contra hn
    exact pn ((wieferich_iff hpr ho).mpr hn)
  have hs := prime_saturation hp hc hpr ⟨p,pu,hd⟩
  have hb : (P.filter fun q => p ∣ squareOrder q) ⊆ {p} := by
    intro q qh
    obtain ⟨qm,qd⟩ := mem_filter.mp qh
    obtain ⟨qpr,qo⟩ := hp q qm
    have hn : ¬Wieferich q := fun hw => ht q qm hw p pu qd
    have hl : q ≤ p := hm q (mem_filter.mpr ⟨qm,hn⟩)
    rcases hpr.dvd_mul.mp (qd.trans (squareOrder_dvd qpr qo)) with h|h
    · exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hpr qpr).mp h).symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt qpr.one_lt) h
    exact False.elim ((Nat.sub_lt qpr.pos Nat.one_pos).not_ge (hl.trans this))
  have hz := hs.trans (card_le_card hb)
  rw [card_singleton] at hz
  exact hpr.one_lt.not_ge hz

theorem allClasses_isolated {d : ℕ} (hd : 0 < d) (ht : ∀ p : ℕ, Wieferich p → p^2 ∣ d →
    ∀ q : ℕ, Nat.Prime q → Odd q → q^2 ∣ d → ¬q ∣ squareOrder p) :
    AllClasses d ↔ ∀ (P : Finset ℕ) (c : ℕ → ℕ), (∀ p ∈ P, Wieferich p ∧ p^2 ∣ d) →
      ¬ MinimalExponentCover P c := by
  rw [allClasses_iff hd]
  constructor
  · exact fun h P c hp => h P c (fun p ph => ⟨(hp p ph).1.1,(hp p ph).1.2.1⟩)
      (fun p ph => (hp p ph).2)
  intro h P c hp hdiv hc
  have hw := hc.outside hp fun p ph pw q qh =>
    ht p pw (hdiv p ph) q (hp q qh).1 (hp q qh).2 (hdiv q qh)
  exact h P c (fun p ph => ⟨hw p ph,hdiv p ph⟩) hc

#print axioms Erdos11.MinimalExponentCover.outside
#print axioms Erdos11.allClasses_isolated

private theorem layer_data {p j : ℕ} (ph : p ∈ fermatLayer j) :
    8 ≤ j ∧ 16 ≤ p.log2 ∧ 2^(j+1) ∣ p-1 := by
  obtain ⟨hp,ho,he⟩ := fermatLayer_iff.mp ph
  have hw := fermatPrefix_wieferich (fermatPrefix_spec.mpr ⟨hp,ho,j,Nat.lt_succ_self j,he⟩)
  have hj : 8 ≤ j := by
    by_contra! h
    have hs := wieferich_order_lower hw
    rw [he] at hs
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ 8 by omega)
    omega
  have h16 : 16 ∣ squareOrder p := by
    rw [he]
    exact pow_dvd_pow 2 (show 4 ≤ j+1 by omega)
  have hgt : 100000 < p := by
    apply wieferich_gt hw
    · rintro rfl
      rw [known_square_orders.1] at h16
      omega
    · rintro rfl
      rw [known_square_orders.2] at h16
      omega
  refine ⟨hj,(Nat.le_log2 hp.ne_zero).mpr (by omega),?_⟩
  rw [← he,← wieferich_prime_order_eq hw]
  exact prime_order_dvd hp ho

private theorem layer_bits (j : ℕ) :
    2 * ∑ p ∈ fermatLayer j, p.log2 ≤ 2^j := by
  have hp (p : ℕ) (ph : p ∈ fermatLayer j) := (fermatLayer_iff.mp ph).1
  have hd : (∏ p ∈ fermatLayer j, p^2) ∣ 2^(2^j)+1 :=
    prime_sq_product _ hp (fun _ ph => (mem_filter.mp ph).2)
  have hlt : 2^(2 * ∑ p ∈ fermatLayer j, p.log2) < (2:ℕ)^(2^j+1) := by
    calc
      _ = ∏ p ∈ fermatLayer j, ((2:ℕ)^p.log2)^2 := by
        rw [mul_comm,pow_mul,← prod_pow_eq_pow_sum,prod_pow]
      _ ≤ ∏ p ∈ fermatLayer j, p^2 := prod_le_prod (fun p ph =>
        Nat.pow_le_pow_left (Nat.log2_self_le (hp p ph).ne_zero) _)
      _ ≤ 2^(2^j)+1 := Nat.le_of_dvd (by positivity) hd
      _ < _ := by
        have := Nat.one_lt_pow (Nat.two_pow_pos j).ne' (by decide : 1 < (2:ℕ))
        rw [pow_succ]
        omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)

theorem fermatLayer_card (j k : ℕ) :
    2*(j+1+k)*(fermatLayer j).card ≤ 2^j + 2*k*2^k := by
  let S := fermatLayer j
  let L := S.filter fun p => p.log2 < j+1+k
  let f := fun p : ℕ => (p-1)/2^(j+1)
  have he (p : ℕ) (ph : p ∈ S) : 2^(j+1)*f p = p-1 :=
    Nat.mul_div_cancel' (layer_data ph).2.2
  have hl : L.card ≤ 2^k := by
    rw [← card_range (2^k)]
    apply card_le_card_of_injOn f
    · intro p ph
      obtain ⟨pm,pl⟩ := mem_filter.mp ph
      apply mem_range.mpr
      apply Nat.lt_of_mul_lt_mul_left (a := 2^(j+1))
      rw [he p pm, ← pow_add]
      exact (Nat.sub_le _ _).trans_lt
        (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) pl))
    intro p ph q qh heq
    have pm := (mem_filter.mp ph).1
    have qm := (mem_filter.mp qh).1
    have hz := he p pm
    rw [heq,he q qm] at hz
    have := (fermatLayer_iff.mp pm).1.pos
    have := (fermatLayer_iff.mp qm).1.pos
    omega
  have hs : (∑ _p ∈ S, (j+1+k)) ≤ (∑ p ∈ S, p.log2) + ∑ _p ∈ L, k := by
    unfold L
    rw [sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p ph => ?_
    have hp := (fermatLayer_iff.mp ph).1
    have h0 := (Nat.le_log2 hp.ne_zero).mpr
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (layer_data ph).2.2 |>.trans (Nat.sub_le ..))
    split <;> omega
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  change 2*(j+1+k)*S.card ≤ _
  calc
    _ = 2*(S.card*(j+1+k)) := by ring
    _ ≤ 2*((∑ p ∈ S, p.log2) + L.card*k) := Nat.mul_le_mul_left _ hs
    _ = 2*(∑ p ∈ S, p.log2) + 2*k*L.card := by ring
    _ ≤ _ := Nat.add_le_add (layer_bits j) (Nat.mul_le_mul_left _ hl)

#print axioms Erdos11.fermatLayer_card

private def layerWeight (j : ℕ) : ℕ :=
  if j < 8 then 0 else if j < 12 then 100000000/64+1 else
    let k := j-(2*j.log2+2)
    100000000*(2^j+2*k*2^k)/(4*(j+1+k)*2^j)+1

private def cost (a : ℕ) : ℕ → ℕ
  | 0 => layerWeight a
  | i+1 => cost a i + cost (a+2^i) i

private theorem layer_cost (j : ℕ) :
    (fermatLayer j).card*100000000 ≤ layerWeight j * 2^(j+1) := by
  unfold layerWeight
  split
  · rename_i h
    have h0 : fermatLayer j = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ ph => h.not_ge (layer_data ph).1)
    simp [h0]
  split
  · have h16 : (∑ _p ∈ fermatLayer j, (16:ℕ)) ≤ ∑ p ∈ fermatLayer j, p.log2 :=
      sum_le_sum (fun _ ph => (layer_data ph).2.1)
    rw [sum_const,smul_eq_mul] at h16
    have := layer_bits j
    rw [pow_succ]
    omega
  let k := j-(2*j.log2+2)
  let D := 4*(j+1+k)*2^j
  let A := 100000000*(2^j+2*k*2^k)
  change _ ≤ (A/D+1)*2^(j+1)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*(j+1+k))
  calc
    _ = 100000000*(2*(j+1+k)*(fermatLayer j).card) := by ring
    _ ≤ A := Nat.mul_le_mul_left _ (fermatLayer_card j k)
    _ ≤ D*(A/D+1) := (Nat.lt_mul_div_succ A (by unfold D; positivity : 0 < D)).le
    _ = _ := by unfold D; rw [pow_succ]; ring

private theorem block_cost (a i : ℕ) :
    fermatMass (a+2^i) ≤ fermatMass a + (cost a i : ℚ)/100000000 := by
  induction i generalizing a with
  | zero =>
    rw [pow_zero,cost,fermatMass,sum_range_succ]
    refine add_le_add le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast layer_cost a
  | succ i ih =>
    rw [pow_succ',two_mul,← add_assoc,cost,Nat.cast_add,add_div,← add_assoc]
    exact (ih (a+2^i)).trans (add_le_add (ih a) le_rfl)

private theorem extend_cost {a w : ℕ} (h : fermatMass a ≤ (w:ℚ)/100000000) (i : ℕ) :
    fermatMass (a+2^i) ≤ ((w+cost a i : ℕ):ℚ)/100000000 := by
  rw [Nat.cast_add,add_div]
  exact (block_cost a i).trans (add_le_add h le_rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem cost_ok :
    cost 0 13 + cost 8192 10 + cost 9216 9 + cost 9728 8 + cost 9984 4 = 98172134 := by
  decide +kernel

private theorem next_block {a w : ℕ} (h : fermatMass a ≤ (w:ℚ)/100000000) (i b : ℕ)
    (e : a+2^i = b) : fermatMass b ≤ ((w+cost a i : ℕ):ℚ)/100000000 :=
  e ▸ extend_cost h i

private theorem first_block (i b : ℕ) (e : 0+2^i = b) :
    fermatMass b ≤ (cost 0 i : ℚ)/100000000 := by
  have h0 : fermatMass 0 = 0 := by simp [fermatMass]
  have h := block_cost 0 i
  rw [e,h0,zero_add] at h
  exact h

private theorem close_block {a w : ℕ} (h : fermatMass a ≤ (w:ℚ)/100000000)
    (hw : w = 98172134) {J : ℕ} (hj : J ≤ a) : fermatMass J ≤ 98172134/100000000 := by
  rw [hw,Nat.cast_ofNat] at h
  refine le_trans ?_ h
  unfold fermatMass
  exact sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => by positivity)

theorem fermatMass_bound {J : ℕ} (hj : J ≤ 10000) : fermatMass J ≤ 98172134/100000000 := by
  have h₁ := first_block 13 8192 (by decide)
  have h₂ := next_block h₁ 10 9216 (by decide)
  have h₃ := next_block h₂ 9 9728 (by decide)
  have h₄ := next_block h₃ 8 9984 (by decide)
  have h₅ := next_block h₄ 4 10000 (by decide)
  exact close_block h₅ cost_ok hj

#print axioms Erdos11.fermatMass_bound

private theorem dyadic_mass {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c)
    (ht : ∀ p ∈ P, Wieferich p → ∃ j : ℕ, squareOrder p = 2^(j+1)) :
    (∀ p ∈ P, Wieferich p ∧ ∃ j : ℕ, squareOrder p = 2^(j+1)) ∧
    1 ≤ ∑ p ∈ P, 1 / (squareOrder p : ℚ) := by
  have hw := hc.outside hp (by
    intro p ph pw q qh hd
    obtain ⟨j,hj⟩ := ht p ph pw
    rw [hj] at hd
    obtain ⟨hq,ho⟩ := hp q qh
    exact hq.coprime_iff_not_dvd.mp ho.coprime_two_right (hq.dvd_of_dvd_pow hd))
  have hh (p : ℕ) (ph : p ∈ P) := ht p ph (hw p ph)
  refine ⟨fun p ph => ⟨hw p ph,hh p ph⟩,?_⟩
  have hchain : OrderChain P := by
    intro p ph q qh
    obtain ⟨i,hi⟩ := hh p ph
    obtain ⟨j,hj⟩ := hh q qh
    rw [hi,hj]
    rcases le_total (i+1) (j+1) with h|h
    · exact Or.inl (pow_dvd_pow 2 h)
    exact Or.inr (pow_dvd_pow 2 h)
  exact (hchain.cover_iff hp).mp ⟨c,hc.1⟩

private theorem dyadic_many {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c)
    (ht : ∀ p ∈ P, Wieferich p → ∃ j : ℕ, squareOrder p = 2^(j+1))
    {b : ℕ} (hb : fermatMass (b+5) < 63/64) :
    ∃ S ⊆ P, 2^b < S.card ∧ ∀ p ∈ S, Wieferich p ∧ 2^(b+6) ≤ squareOrder p := by
  classical
  obtain ⟨U,hU,_,hmin⟩ := minimal_exponent_subcover hc
  obtain ⟨hu,hm⟩ := dyadic_mass (P := U) (fun p ph => hp p (hU ph)) hmin
    (fun p ph => ht p (hU ph))
  let A := fermatPrefix (b+5)
  let S := U \ A
  have hh (p : ℕ) (ph : p ∈ S) : Wieferich p ∧ 2^(b+6) ≤ squareOrder p := by
    obtain ⟨u,n⟩ := mem_sdiff.mp ph
    obtain ⟨hw,j,hj⟩ := hu p u
    have hle : b+5 ≤ j := by
      by_contra! h
      exact n (fermatPrefix_spec.mpr ⟨hw.1,hw.2.1,j,h,hj⟩)
    exact ⟨hw,hj ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hle)⟩
  refine ⟨S,(sdiff_subset.trans hU),?_,hh⟩
  by_contra! hn
  let f := fun p => 1 / (squareOrder p : ℚ)
  have hsmall : (∑ p ∈ U ∩ A, f p) < 63/64 := by
    rw [← fermatPrefix_mass] at hb
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ _ _ => by unfold f; positivity)) hb
  have hlarge : (∑ p ∈ S, f p) ≤ 1/64 := by
    calc
      _ ≤ ∑ _p ∈ S, 1 / (2:ℚ)^(b+6) := by
        apply sum_le_sum
        intro p ph
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (hh p ph).2
      _ = (S.card : ℚ) * (1 / (2:ℚ)^(b+6)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (2:ℚ)^b * (1 / (2:ℚ)^(b+6)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      _ = _ := by rw [pow_add]; field_simp; ring
  have he : (∑ p ∈ U ∩ A, f p) + (∑ p ∈ S, f p) = ∑ p ∈ U, f p :=
    sum_inter_add_sum_sdiff U A f
  have hx := add_lt_add_of_lt_of_le hsmall hlarge
  rw [he] at hx
  exact (by norm_num : ¬ (1:ℚ) < 63/64 + 1/64) (hm.trans_lt hx)

theorem dyadic_cover_size {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c)
    (ht : ∀ p ∈ P, Wieferich p → ∃ j : ℕ, squareOrder p = 2^(j+1)) :
    ∃ S ⊆ P, 2^9995 < S.card ∧ ∀ p ∈ S, Wieferich p ∧ 2^(9995+6) ≤ squareOrder p := by
  exact dyadic_many hp hc ht (b := 9995)
    ((fermatMass_bound (by decide : 9995+5 ≤ 10000)).trans_lt (by norm_num))

theorem fermat_classes_of_dvd {J d : ℕ} (hj : J ≤ 10000) (hd : 0 < d)
    (hp : ∀ p : ℕ, Wieferich p → p^2 ∣ d → p ∣ 2^(2^J)-1) : AllClasses d := by
  have ht (p : ℕ) (hw : Wieferich p) (ph : p^2 ∣ d) : squareOrder p ∣ 2^J := by
    rw [← wieferich_prime_order_eq hw]
    exact (order_dvd_mersenne p _).mpr (hp p hw ph)
  rw [allClasses_isolated hd (fun p hw ph q hq ho _ h =>
    hq.coprime_iff_not_dvd.mp ho.coprime_two_right (hq.dvd_of_dvd_pow (h.trans (ht p hw ph))))]
  intro P c hP hc
  have hf := (fermat_classes J).mpr ((fermatMass_bound hj).trans_lt (by norm_num))
  have h0 : 0 < 2^(2^J)-1 := Nat.sub_pos_of_lt
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.two_pow_pos J).ne')
  exact (allClasses_iff h0).mp hf P c (fun p ph => ⟨(hP p ph).1.1,(hP p ph).1.2.1⟩)
    (fun p ph => (order_dvd_mersenne (p^2) _).mp (ht p (hP p ph).1 (hP p ph).2)) hc

#print axioms Erdos11.dyadic_cover_size
#print axioms Erdos11.fermat_classes_of_dvd

end Erdos11
end

@[expose] public section
open Finset
namespace Erdos11

open scoped Classical
noncomputable def ordinaryRoots (d m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => Odd p ∧ p^2 ∣ d ∧ ¬ Wieferich p

noncomputable def orderDepth (d m : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 =>
    let n := orderDepth d m i
    n.lcm ((ordinaryRoots d n).lcm fun p => orderOf (2 : ZMod p))

theorem orderDepth_pos {m : ℕ} (hm : 0 < m) (d i : ℕ) : 0 < orderDepth d m i := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    rw [orderDepth]
    refine Nat.lcm_pos ih (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr ?_))
    intro p ph
    obtain ⟨ph,ho,_⟩ := mem_filter.mp ph
    have hp := Nat.prime_of_mem_primeFactors ph
    exact (Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)).ne'

private theorem dvd_depth (d m i : ℕ) : m ∣ orderDepth d m i := by
  induction i with
  | zero => exact dvd_refl _
  | succ i ih =>
    rw [orderDepth]
    exact ih.trans (Nat.dvd_lcm_left ..)

private theorem next_order {p d m i : ℕ} (hp : p ∈ ordinaryRoots d (orderDepth d m i)) :
    orderOf (2 : ZMod p) ∣ orderDepth d m (i+1) := by
  rw [orderDepth]
  exact (dvd_lcm (f := fun q => orderOf (2 : ZMod q)) hp).trans (Nat.dvd_lcm_right ..)

private theorem ordinary_parents {P : Finset ℕ} {c : ℕ → ℕ} {q m : ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c)
    (hw : ∀ p ∈ P, Wieferich p → squareOrder p ∣ m)
    (hq : q ∈ P) (ho : ¬Wieferich q) (hn : ¬ q ∣ m) :
    ∃ T ⊆ P, q-1 ≤ T.card ∧ ∀ p ∈ T, ¬Wieferich p ∧
      q ∣ orderOf (2 : ZMod p) ∧ 2*q ∣ p-1 := by
  obtain ⟨hq',hodd⟩ := hp q hq
  have hd : q ∣ squareOrder q := (dvd_mul_right q _).trans (ordinary_order_dvd hq' hodd ho)
  let A := P.filter fun p => q ∣ squareOrder p
  have hA : q ≤ A.card := prime_saturation hp hc hq' ⟨q,hq,hd⟩
  refine ⟨A.erase q,(erase_subset _ _).trans (filter_subset ..),
    (Nat.sub_le_sub_right hA 1).trans pred_card_le_card_erase,?_⟩
  intro p ph
  obtain ⟨hne,ph⟩ := mem_erase.mp ph
  obtain ⟨pm,hdiv⟩ := mem_filter.mp ph
  obtain ⟨hpr,hpo⟩ := hp p pm
  have ht := (hq'.dvd_mul.mp (hdiv.trans (squareOrder_dvd_lift hpr hpo))).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq' hpr).mp h).symm)
  refine ⟨fun h => hn (hdiv.trans (hw p pm h)),ht,
    hodd.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd ?_ (ht.trans (prime_order_dvd hpr hpo))⟩
  have := Nat.odd_iff.mp hpo
  omega

private theorem large_parent {T : Finset ℕ} {q : ℕ} (hq : 1 < q)
    (ht : q-1 ≤ T.card) (hp : ∀ p ∈ T, 1 < p ∧ 2*q ∣ p-1) :
    ∃ p ∈ T, (2*q-1)^2 ≤ 2*p-1 := by
  have hne : T.Nonempty := card_pos.mp (by omega)
  let p := T.max' hne
  have hm : p ∈ T := T.max'_mem hne
  let f := fun x : ℕ => (x-1)/(2*q)
  have hf (x : ℕ) (xh : x ∈ T) : 2*q*f x = x-1 := Nat.mul_div_cancel' (hp x xh).2
  have ht' : T.card ≤ (Ioc 0 (f p)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x xh
      have hx := hp x xh
      refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hx.1) hx.2)
        (by omega), Nat.div_le_div_right (Nat.sub_le_sub_right (T.le_max' x xh) 1)⟩
    intro x xh y yh he
    have hx := hf x xh
    rw [he,hf y yh] at hx
    have := (hp x xh).1
    have := (hp y yh).1
    omega
  rw [Nat.card_Ioc,Nat.sub_zero] at ht'
  have hb := Nat.mul_le_mul_left (2*q) (ht.trans ht')
  rw [hf p hm] at hb
  refine ⟨p,hm,?_⟩
  have hp' := (hp p hm).1
  have ha : 2*q-1+1 = 2*q := by omega
  have hq' : q-1+1 = q := by omega
  have hsq : (2*q-1)^2 = 2*(2*q*(q-1))+1 := by
    nlinarith [congrArg (fun z : ℕ => z^2) ha, congrArg (fun z : ℕ => 4*q*z) hq']
  omega

theorem MinimalExponentCover.missing_bound {P : Finset ℕ} {c : ℕ → ℕ} {d m : ℕ}
    (hc : MinimalExponentCover P c) (hp : OddPrimes P) (hm : 0 < m)
    (hd : ∀ p ∈ P, p^2 ∣ d) (hw : ∀ p ∈ P, Wieferich p → squareOrder p ∣ m)
    (i : ℕ) {q : ℕ} (hq : q ∈ P) (ho : ¬ Wieferich q) (hn : ¬ q ∣ orderDepth d m i) :
    (2*q-1)^(2^i) ≤ 2*(ordinaryRoots d m).card+1 := by
  induction i generalizing q with
  | zero =>
    change ¬ q ∣ m at hn
    let U := P.filter fun p => ¬Wieferich p ∧ ¬ p ∣ m
    have hu : q ∈ U := mem_filter.mpr ⟨hq,ho,hn⟩
    obtain ⟨r,hr,hmax⟩ := exists_max_image U id ⟨q,hu⟩
    obtain ⟨rm,ro,rn⟩ := mem_filter.mp hr
    obtain ⟨T,hs,ht,hT⟩ := ordinary_parents hp hc hw rm ro rn
    have hs' : T ⊆ ordinaryRoots d m := by
      intro p ph
      obtain ⟨hpr,hpo⟩ := hp p (hs ph)
      obtain ⟨hno,htp,_⟩ := hT p ph
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,?_,hm.ne'⟩,hpo,hd p (hs ph),hno⟩
      by_contra hn'
      have hb : p ≤ r := hmax p (mem_filter.mpr ⟨hs ph,hno,hn'⟩)
      have ht' := Nat.le_of_dvd (Nat.sub_pos_of_lt hpr.one_lt)
        (htp.trans (prime_order_dvd hpr hpo))
      have := hpr.one_lt
      omega
    have hr' := ht.trans (card_le_card hs')
    have hqr : q ≤ r := hmax q hu
    rw [pow_zero,pow_one]
    omega
  | succ i ih =>
    obtain ⟨T,hs,ht,hT⟩ := ordinary_parents hp hc hw hq ho
      (fun h => hn (h.trans (dvd_depth ..)))
    obtain ⟨p,ph,hl⟩ := large_parent (hp q hq).1.one_lt ht (fun p ph =>
      ⟨(hp p (hs ph)).1.one_lt,(hT p ph).2.2⟩)
    obtain ⟨hno,hdp,_⟩ := hT p ph
    have hn' : ¬p ∣ orderDepth d m i := by
      intro hdiv
      obtain ⟨hpr,hpo⟩ := hp p (hs ph)
      apply hn
      exact hdp.trans (next_order (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hpr,hdiv,(orderDepth_pos hm d i).ne'⟩,hpo,hd p (hs ph),hno⟩))
    rw [pow_succ',pow_mul]
    exact (Nat.pow_le_pow_left hl _).trans (ih (hs ph) hno hn')

theorem MinimalExponentCover.depth {P : Finset ℕ} {c : ℕ → ℕ} {d m i : ℕ}
    (hc : MinimalExponentCover P c) (hp : OddPrimes P) (hm : 0 < m)
    (hd : ∀ p ∈ P, p^2 ∣ d) (hw : ∀ p ∈ P, Wieferich p → squareOrder p ∣ m)
    (hi : 2*(ordinaryRoots d m).card+1 < 5^(2^i)) :
    coverPeriod P ∣ orderDepth d m (i+1) := by
  rw [hc.period hp]
  refine lcm_dvd ?_
  intro p ph
  by_cases h : Wieferich p
  · rw [wieferich_prime_order_eq h]
    exact (hw p ph h).trans (dvd_depth ..)
  obtain ⟨hpr,hpo⟩ := hp p ph
  have hv : p ∣ orderDepth d m i := by
    by_contra hn
    have h3 := hpr.two_le
    have hodd := Nat.odd_iff.mp hpo
    exact hi.not_ge ((Nat.pow_le_pow_left (show 5 ≤ 2*p-1 by omega) _).trans
      (hc.missing_bound hp hm hd hw i ph h hn))
  exact next_order (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hpr,hv,(orderDepth_pos hm d i).ne'⟩,hpo,hd p ph,h⟩)

theorem allClasses_orderDepth {d m i : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hw : ∀ p : ℕ, Wieferich p → p^2 ∣ d → squareOrder p ∣ m)
    (hi : 2*(ordinaryRoots d m).card+1 < 5^(2^i)) :
    AllClasses d ↔ AllClasses (d.gcd (2^orderDepth d m (i+1)-1)) := by
  rw [allClasses_iff hd, allClasses_iff (Nat.gcd_pos_of_pos_left _ hd)]
  constructor
  · exact fun h P c hp hdiv => h P c hp fun p ph => (hdiv p ph).trans (Nat.gcd_dvd_left ..)
  intro h P c hp hdiv hc
  have ht := hc.depth hp hm hdiv (fun p ph w => hw p w (hdiv p ph)) hi
  refine h P c hp (fun p ph => Nat.dvd_gcd (hdiv p ph) ?_) hc
  exact (order_dvd_mersenne (p^2) _).mp ((dvd_lcm (f := squareOrder) ph).trans ht)

#print axioms Erdos11.orderDepth_pos
#print axioms Erdos11.MinimalExponentCover.missing_bound
#print axioms Erdos11.MinimalExponentCover.depth
#print axioms Erdos11.allClasses_orderDepth

end Erdos11
end
