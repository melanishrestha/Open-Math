module

public import Orders
public import PrimeIncidence
import all Covers

@[expose] public section
open Finset
open scoped Classical
namespace Erdos11.Width

def band (t : ℕ) := (t/364).log2/3

theorem band_spec {t : ℕ} (ht : 364 ≤ t) :
    364*8^band t ≤ t ∧ t < 364*8^(band t+1) := by
  have h : 0 < t / 364 := by omega
  have hi := Nat.log2_self_le h.ne'
  have hu := Nat.lt_log2_self (n := t/364)
  unfold band
  rw [show (8 : ℕ) = 2^3 from rfl, ← pow_mul, ← pow_mul]
  have ha := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3*((t/364).log2/3) ≤ (t/364).log2 by omega)).trans hi
  have hb := hu.trans_le (Nat.pow_le_pow_right (by decide)
    (show (t/364).log2+1 ≤ 3*((t/364).log2/3+1) by omega))
  omega

def rate (i : ℕ) : ℚ := if i < 2 then 251/500 else (80/57) / 2^i

def cost (i : ℕ) : ℚ := rate i / 33 + 1 / (364*8^i)

private theorem rate_pos (i : ℕ) : 0 < rate i := by
  unfold rate
  split <;> positivity

private theorem rate_bound (i : ℕ) : rate i ≤ (80/57) / 2^i := by
  unfold rate
  split
  · interval_cases i <;> norm_num
  exact le_rfl

private theorem rate_cube {t : ℕ} (ht : 364 ≤ t) :
    1000 ≤ ((80/57:ℚ) / 2^band t)^3 * t := by
  have hh : 364*(8:ℚ)^band t ≤ t := by exact_mod_cast (band_spec ht).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [div_pow, ← pow_mul, mul_comm (band t), pow_mul]
  norm_num
  field_simp
  norm_num

private theorem cost_hit {p r L : ℕ} (hw : Wieferich p) (hd : squareOrder p ∣ L)
    (hr : ¬r ≡ 0 [MOD p^2]) :
    ((pairHits L p r).card : ℚ) ≤ (L:ℚ)^2 * (rate (band (squareOrder p)) / squareOrder p) := by
  let t := squareOrder p
  let x := ((pairHits L p r).card : ℚ)
  have ht : 364 ≤ t := wieferich_order_lower hw
  have hh : (364:ℚ) ≤ t := by exact_mod_cast ht
  have h0 : (0:ℚ) < t := by linarith
  change x ≤ (L:ℚ)^2 * (rate (band t) / t)
  rw [← mul_div_assoc,le_div_iff₀ h0]
  unfold rate
  split
  · have hc := pairHits_bound hw.1 hw.2.1 hd r
    have he := pairValues_le_half hw hr L
    have hf : 2*(x*(t:ℚ)^2) ≤ ((t:ℚ)+1)*L^2 := by
      have he' := Nat.mul_le_mul_right (L^2) he
      rw [mul_assoc] at he'
      unfold x t
      exact_mod_cast (Nat.mul_le_mul_left 2 hc).trans he'
    apply le_of_mul_le_mul_right _ h0
    nlinarith only [hf,mul_le_mul_of_nonneg_right hh (sq_nonneg (L:ℚ))]
  have hv : x^3*t^4 ≤ 1000*(L:ℚ)^6 := by
    unfold x t
    exact_mod_cast wieferich_pairHits_periodic_cube hw hd hr
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ h0
  calc
    _ = x^3*t^4 := by ring
    _ ≤ _ := hv
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right (rate_cube ht) (sq_nonneg ((L:ℚ)^3)) using 1 <;> ring

private def potential (i : ℕ) : ℚ :=
  12*((((2-i:ℕ):ℚ)*(251/500) + (160/57) / 2^(max 2 i)) / 33 + 8/7/(364*8^i)) +
    1/(400*(i+1))

private theorem step (i : ℕ) :
    potential i = 12*cost i + 1/(400*((i:ℚ)+1)*(i+2)) + potential (i+1) := by
  by_cases h : i < 2
  · interval_cases i <;> norm_num [potential,cost,rate]
  have h1 : 2 ≤ i := by omega
  have h2 : 2 ≤ i+1 := by omega
  unfold cost potential rate
  rw [ite_eq_right h, Nat.sub_eq_zero_of_le h1,Nat.sub_eq_zero_of_le h2,max_eq_right h1,max_eq_right h2]
  push_cast
  rw [pow_succ,pow_succ]
  rw [show (i:ℚ)+1+1 = i+2 by ring]
  field_simp
  ring

private theorem estimate : potential 0 + 2/364 < 667/1000 := by
  norm_num [potential]

private theorem scaled (i : ℕ) : (2:ℚ)^i * cost i ≤ 1/20 := by
  have h := rate_bound i
  have ge : (2:ℚ)^i ≤ 8^i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [le_div_iff₀ (by positivity)] at h
  unfold cost
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,mul_one]
  have e : (2:ℚ)^i/(364*8^i) ≤ 1/364 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith
private theorem small_cost (i m : ℕ)
    (h : ¬(13 ≤ m ∧ 2^i < 20*(i+1)*(i+2)*m)) :
    (m:ℚ)*cost i + potential (i+1) ≤ potential i := by
  rw [step i,add_assoc,← add_assoc]
  apply add_le_add_left
  have hh : 0 ≤ cost i := by unfold cost; have := rate_pos i; positivity
  by_cases hm : m ≤ 12
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh).trans
      (le_add_of_nonneg_right (by positivity))
  have hs : 20*((i:ℚ)+1)*(i+2)*m ≤ 2^i := by
    exact_mod_cast le_of_not_gt (fun he => h ⟨by omega,he⟩)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs hh,scaled i]

private theorem concentrate {T : Finset ℕ}
    (hc : potential 0 < ∑ t ∈ T, cost (band t)) :
    ∃ i : ℕ, let m := (T.filter fun t => band t = i).card
             13 ≤ m ∧ 2^i < 20*(i+1)*(i+2)*m := by
  by_contra h
  let n := T.sup band + 1
  have he (i : ℕ) : (∑ t ∈ T.filter (fun t => band t = i), cost (band t)) ≤
      potential i - potential (i+1) := by
    rw [← sub_nonneg]
    have ha := small_cost i (T.filter fun t => band t = i).card (fun hm => h ⟨i,hm⟩)
    have hf : (∑ t ∈ T.filter (fun t => band t = i), cost (band t)) =
        ∑ _t ∈ T.filter (fun t => band t = i), cost i :=
      sum_congr rfl fun _ ht => congrArg cost (mem_filter.mp ht).2
    rw [hf,sum_const,nsmul_eq_mul]
    linarith
  have hsum := sum_le_sum (s := range n) (fun i _ => he i)
  rw [sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := band) ht))),sum_range_sub'] at hsum
  have hn : 0 ≤ potential n := by unfold potential; positivity
  linarith

noncomputable def charge (r : ℕ → ℕ) (p : ℕ) : ℚ :=
  if r p ≡ 0 [MOD p^2] then 1 / squareOrder p else rate (band (squareOrder p)) / squareOrder p

private theorem charge_le {p : ℕ} (hw : Wieferich p) (r : ℕ → ℕ) :
    charge r p ≤ 1/364 := by
  have h : (364:ℚ) ≤ squareOrder p := by exact_mod_cast wieferich_order_lower hw
  have h0 : (0:ℚ) < squareOrder p := by linarith
  unfold charge
  split
  · exact one_div_le_one_div_of_le (by norm_num) h
  refine le_trans ?_ (one_div_le_one_div_of_le (by norm_num) h)
  apply div_le_div_of_nonneg_right _ h0.le
  unfold rate
  split
  · norm_num
  rename_i hi
  have hx := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (not_lt.mp hi)
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem charge_fiber {U : Finset ℕ} {t : ℕ} {r : ℕ → ℕ} (ht : 364 ≤ t)
    (hw : ∀ p ∈ U, Wieferich p ∧ 100000 < p)
    (he : ∀ p ∈ U, squareOrder p = t)
    (hu : ∀ p ∈ U, ∀ q ∈ U, r p ≡ 0 [MOD p^2] → r q ≡ 0 [MOD q^2] → q = p) :
    ∑ p ∈ U, charge r p ≤ cost (band t) := by
  let Z := U.filter fun p => r p ≡ 0 [MOD p^2]
  let V := U.filter fun p => ¬r p ≡ 0 [MOD p^2]
  have hz : Z.card ≤ 1 := card_le_one.mpr fun p ph q qh =>
    hu q (mem_filter.mp qh).1 p (mem_filter.mp ph).1 (mem_filter.mp qh).2 (mem_filter.mp ph).2
  have hv := large_fiber_card V t (by omega)
    (fun p ph => hw p (mem_filter.mp ph).1) (fun p ph => he p (mem_filter.mp ph).1)
  have h0 : (0:ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [← sum_filter_add_sum_filter_not U (fun p => r p ≡ 0 [MOD p^2]),cost,add_comm (rate (band t) / 33)]
  apply add_le_add
  · calc
      _ = ∑ _p ∈ Z, 1/(t:ℚ) := by
        refine sum_congr rfl fun p ph => ?_
        rw [charge,ite_eq_left (mem_filter.mp ph).2,he p (mem_filter.mp ph).1]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
        exact (div_le_div_of_nonneg_right (by exact_mod_cast hz : (Z.card:ℚ) ≤ 1) h0.le).trans
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (band_spec ht).1))
  calc
    _ = ∑ _p ∈ V, rate (band t)/(t:ℚ) := by
      refine sum_congr rfl fun p ph => ?_
      rw [charge,ite_eq_right (mem_filter.mp ph).2,he p (mem_filter.mp ph).1]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ h0 (by norm_num)]
      have hb : 33*(V.card:ℚ) ≤ t := by exact_mod_cast hv
      linarith only [mul_le_mul_of_nonneg_right hb (rate_pos (band t)).le]

theorem cover_orders {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun z : ℕ × ℕ => 2^z.1 + 2^z.2) P r) :
    ∃ i : ℕ, ∃ D : Finset ℕ, 13 ≤ D.card ∧ 2^i < 20*(i+1)*(i+2)*D.card ∧
      ∀ t ∈ D, 364*8^i ≤ t ∧ t < 364*8^(i+1) ∧
        ∃ p ∈ P, Wieferich p ∧ 100000 < p ∧ squareOrder p = t := by
  obtain ⟨S,hs,hsc,exc⟩ := pair_irredundant hc
  have hS : OddPrimes S := fun _ h => hp _ (hs h)
  let W := S.filter Wieferich
  let U := W.filter fun p => 100000 < p
  let B := W.filter fun p => ¬100000 < p
  let T := U.image squareOrder
  have hw : ∀ p ∈ W, Wieferich p := fun _ h => (mem_filter.mp h).2
  have hu : ∀ p ∈ U, Wieferich p ∧ 100000 < p :=
    fun p h => ⟨hw p (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hsub : U ⊆ S := (filter_subset ..).trans (filter_subset ..)
  have hm : 667/1000 < ∑ p ∈ W, charge r p := by
    apply pair_mass_required hS hsc
    intro p ph hh
    have hd : squareOrder p ∣ coverPeriod S := dvd_lcm (f := squareOrder) ph
    unfold charge
    split
    · exact pairHits_cost hh.1 hh.2.1 hd _
    exact cost_hit hh hd (by assumption)
  have hb : ∑ p ∈ B, charge r p ≤ 2/364 := by
    have hB : B ⊆ {1093,3511} := by
      intro p ph
      obtain ⟨ph,he⟩ := mem_filter.mp ph
      simp only [mem_insert,mem_singleton]
      by_contra! h
      exact he (wieferich_gt (hw p ph) h.1 h.2)
    have hcard : B.card ≤ 2 := (card_le_card hB).trans (by decide)
    refine (sum_le_sum (s := B) fun p ph => charge_le (hw p (mem_filter.mp ph).1) r).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
  have hv : (∑ p ∈ U, charge r p) ≤ ∑ t ∈ T, cost (band t) := by
    rw [← sum_fiberwise_of_maps_to (s := U) (t := T) (g := squareOrder)
      (fun _ h => mem_image_of_mem _ h)]
    refine sum_le_sum fun t th => ?_
    obtain ⟨p,ph,rfl⟩ := mem_image.mp th
    refine charge_fiber (wieferich_order_lower (hu p ph).1)
      (fun _ h => hu _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2) ?_
    intro a ah b bh ha hb'
    obtain ⟨aa,ht⟩ := mem_filter.mp ah
    obtain ⟨bb,ht'⟩ := mem_filter.mp bh
    obtain ⟨i,j,hh,huq⟩ := exc a (hsub aa)
    obtain ⟨k,hk,ha'⟩ := pair_zero_half_period (hS _ (hsub aa)).1 (hS _ (hsub aa)).2 (hh.trans ha)
    have hz := (pair_zero_iff_half_period (i := i) (j := j) (hS _ (hsub bb)).1
      (hS _ (hsub bb)).2).mpr ⟨k, (ht'.trans ht.symm).trans hk,ha'⟩
    exact huq b (hsub bb) (hz.trans hb'.symm)
  rw [← sum_filter_add_sum_filter_not W (fun p => 100000 < p)] at hm
  change 667/1000 < (∑ p ∈ U, charge r p) + ∑ p ∈ B, charge r p at hm
  have hd : potential 0 < ∑ t ∈ T, cost (band t) := by linarith only [hm,hb,hv,estimate]
  obtain ⟨i,h1,h2⟩ := concentrate hd
  refine ⟨i,_,h1,h2,fun t th => ?_⟩
  obtain ⟨hT,rfl⟩ := mem_filter.mp th
  obtain ⟨p,ph,rfl⟩ := mem_image.mp hT
  have hw' := hu p ph
  have hs' := band_spec (wieferich_order_lower hw'.1)
  exact ⟨hs'.1,hs'.2,p,hs (hsub ph),hw'.1,hw'.2,rfl⟩

#print axioms Erdos11.Width.band_spec
#print axioms Erdos11.Width.cover_orders

theorem cover_cluster {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun z : ℕ × ℕ => 2^z.1 + 2^z.2) P r) :
    ∃ m : ℕ, 364 ≤ m ∧ ∃ E : Finset ℕ, 5 ≤ E.card ∧
      ∀ t ∈ E, m ≤ t ∧ t < 2*m ∧ ∃ p ∈ P, Wieferich p ∧ 100000 < p ∧ squareOrder p = t := by
  obtain ⟨i,D,hc,_,hd⟩ := cover_orders hp hc
  let A := 364*8^i
  let R : Finset ℕ := {A,2*A,4*A}
  let U := fun m => D.filter fun t => m ≤ t ∧ t < 2*m
  have ha : 364 ≤ A := Nat.le_mul_of_pos_right _ (by positivity)
  have hu : D ⊆ R.biUnion U := by
    intro t th
    obtain ⟨h1,h2,_⟩ := hd t th
    rw [pow_succ,← mul_assoc] at h2
    change A ≤ t at h1
    change t < A*8 at h2
    rcases lt_or_ge t (2*A) with h|h
    · exact mem_biUnion.mpr ⟨A,by simp [R],mem_filter.mpr ⟨th,h1,h⟩⟩
    rcases lt_or_ge t (4*A) with h'|h'
    · exact mem_biUnion.mpr ⟨2*A,by simp [R],mem_filter.mpr ⟨th,h,by omega⟩⟩
    exact mem_biUnion.mpr ⟨4*A,by simp [R],mem_filter.mpr ⟨th,h',by omega⟩⟩
  have hex : ∃ m ∈ R, 5 ≤ (U m).card := by
    by_contra! hn
    have h1 := (card_le_card hu).trans card_biUnion_le
    have h2 : ∑ m ∈ R, (U m).card ≤ ∑ _m ∈ R, 4 := sum_le_sum (fun m mh => by
      have := hn m mh
      omega)
    have h3 : R.card ≤ 3 := by
      unfold R
      have h := card_insert_le A ({2*A,4*A} : Finset ℕ)
      have h' := card_insert_le (2*A) ({4*A} : Finset ℕ)
      rw [card_singleton] at h'
      omega
    rw [sum_const,smul_eq_mul] at h2
    omega
  obtain ⟨m,mh,hm⟩ := hex
  refine ⟨m,?_,U m,hm,fun t th => ?_⟩
  · simp only [R,mem_insert,mem_singleton] at mh
    omega
  obtain ⟨th,ht⟩ := mem_filter.mp th
  exact ⟨ht.1,ht.2,(hd t th).2.2⟩

open Filter in
theorem frequent_grids {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (thin : ∀ m : ℕ, 364 ≤ m → ∀ E : Finset ℕ, (∀ t ∈ E, m ≤ t ∧ t < 2*m ∧
      ∃ p : ℕ, p^2 ∣ d ∧ Wieferich p ∧ 100000 < p ∧ squareOrder p = t) → E.card ≤ 4)
    (K B : ℕ) : ∃ᶠ j : ℕ in atTop, Odd (a+d*j) ∧ powerGrid (a+d*j) K B := by
  apply frequent_from_seed hd ha _ (local_power_grid K B)
  by_contra! h
  obtain ⟨P,hp,hdiv,_,hc⟩ := two_progression_cover (by positivity : 0 < 2*d) ha h
  obtain ⟨m,hm,E,he,hE⟩ := cover_cluster hp hc
  refine (by omega : ¬ E.card ≤ 4) (thin m hm E ?_)
  intro t th
  obtain ⟨h1,h2,p,ph,hp',hx,ht⟩ := hE t th
  have ho : Odd (p^2) := hp'.2.1.pow
  exact ⟨h1,h2,p,ho.coprime_two_right.dvd_of_dvd_mul_left (hdiv p ph),hp',hx,ht⟩

#print axioms Erdos11.Width.cover_cluster
#print axioms Erdos11.Width.frequent_grids
end Erdos11.Width
end

@[expose] public section
open Finset Filter
namespace Erdos11.Width

private theorem grouped {C E : Finset ℕ} {m : ℕ} (hm : 0 < m) (u v : ℕ → ℕ)
    (he : ∀ t ∈ E, m ≤ t ∧ t < 2*m ∧ ∃ c ∈ C, ∃ k : ℕ, t = u c * v c ^ k) :
    E.card ≤ C.card := by
  have hs (t : ℕ) (h : t ∈ E) := (he t h).2.2
  choose! f hf g hg using hs
  refine card_le_card_of_injOn f hf ?_
  intro x hx y hy hxy
  have e : y = u (f x) * v (f x) ^ g y := by rw [hxy]; exact hg y hy
  obtain ⟨a,b,_⟩ := he x hx
  obtain ⟨c,d,_⟩ := he y hy
  rcases le_total (g x) (g y) with hv|hv
  · have hdiv : x ∣ y := by rw [hg x hx,e]; exact mul_dvd_mul_left _ (pow_dvd_pow _ hv)
    exact (Nat.eq_of_dvd_of_lt_two_mul (hm.trans_le c).ne' hdiv (by omega)).symm
  have hdiv : y ∣ x := by rw [hg x hx,e]; exact mul_dvd_mul_left _ (pow_dvd_pow _ hv)
  exact Nat.eq_of_dvd_of_lt_two_mul (hm.trans_le a).ne' hdiv (by omega)
theorem grouped_grids {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (C : Finset ℕ) (u v : ℕ → ℕ) (hc : C.card ≤ 4)
    (he : ∀ p : ℕ, p^2 ∣ d → Wieferich p → 100000 < p →
      ∃ c ∈ C, ∃ j : ℕ, squareOrder p = u c * v c ^ j)
    (K B : ℕ) : ∃ᶠ j : ℕ in atTop, Odd (a+d*j) ∧ powerGrid (a+d*j) K B := by
  apply frequent_grids hd ha _ K B
  intro m hm E hE
  refine (grouped (E := E) (by omega : 0 < m) u v ?_).trans hc
  intro t th
  obtain ⟨h1,h2,p,hp,hw,hx,rfl⟩ := hE t th
  exact ⟨h1,h2,he p hp hw hx⟩

theorem mersenne_grids {a d b q e j : ℕ} (hd : 0 < d) (ha : Odd a)
    (hq : q.Prime) (hb : 0 < b) (hc : b.divisors.card ≤ 4)
    (hm : d ∣ (2^(b*q^j)-1)^e) (K B : ℕ) :
    ∃ᶠ i : ℕ in atTop, Odd (a+d*i) ∧ powerGrid (a+d*i) K B := by
  apply grouped_grids hd ha b.divisors id (fun _ => q) hc _ K B
  intro p hp hw _
  have hf := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hp.trans hm)
  have ht := (order_dvd_mersenne p (b*q^j)).mpr (hw.1.dvd_of_dvd_pow hf)
  rw [wieferich_prime_order_eq hw] at ht
  let t := squareOrder p
  let k := t.factorization q
  let c := t / q^k
  have hcp : q.Coprime c := Nat.coprime_ordCompl hq (squareOrder_pos hw.1 hw.2.1).ne'
  have hct : c ∣ t := Nat.ordCompl_dvd t q
  have hcb : c ∣ b := (hcp.symm.pow_right j).dvd_of_dvd_mul_right (hct.trans ht)
  exact ⟨c,Nat.mem_divisors.mpr ⟨hcb,hb.ne'⟩,k,(Nat.ordProj_mul_ordCompl_eq_self t q).symm.trans
    (Nat.mul_comm _ _)⟩

theorem product_grids {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (Q : Finset ℕ) (j e : ℕ → ℕ) (hq : ∀ q ∈ Q, q.Prime) (hc : Q.card ≤ 4)
    (hm : d ∣ ∏ q ∈ Q, (2^(q^j q)-1)^e q) (K B : ℕ) :
    ∃ᶠ i : ℕ in atTop, Odd (a+d*i) ∧ powerGrid (a+d*i) K B := by
  apply grouped_grids hd ha Q (fun _ => 1) id hc _ K B
  intro p hp hw _
  have hf := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hp.trans hm)
  obtain ⟨q,qh,he⟩ := (hw.1.prime.dvd_finsetProd_iff _).mp hf
  have ht := (order_dvd_mersenne p (q^j q)).mpr (hw.1.dvd_of_dvd_pow he)
  rw [wieferich_prime_order_eq hw] at ht
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (hq q qh)).mp ht
  exact ⟨q,qh,k,by rw [hk,one_mul,id]⟩

#print axioms Erdos11.Width.grouped_grids
#print axioms Erdos11.Width.mersenne_grids
#print axioms Erdos11.Width.product_grids
end Erdos11.Width
end

@[expose] public section
open Finset Filter
namespace Erdos11

theorem LocalPatterns.positive_on_progression {a d M : ℕ} {S G : ℕ → Prop}
    (h : LocalPatterns M S G) (hd : 0 < d)
    (hs : ∃ t : ℕ, Odd (a+d*t) ∧ S (a+d*t)) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => Odd (a+d*i) ∧ G (a+d*i)) N := by
  classical
  obtain ⟨t,ho,hs⟩ := hs
  let Y := 4*M+2
  obtain ⟨_,_,u,v,B,_,hv,hC⟩ := h.on_class hs (by positivity : 0 < 2*d) 0
  let b := t+2*u
  let w := 2*v
  let D := b+w*Y
  have hw : 0 < w := by unfold w; positivity
  have hy : 0 < Y := by unfold Y; omega
  have hD : 0 < D := by unfold D; positivity
  refine ⟨4*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((B+1)*D)] with N hN
  let C := N/D
  have hB : B < C := (Nat.le_div_iff_mul_le hD).mpr hN
  obtain ⟨I,hI,hc,hg⟩ := hC C hB
  change Y*C ≤ 2*I.card at hc
  have hsub : I.card ≤ countBelow (fun i => Odd (a+d*i) ∧ G (a+d*i)) N := by
    unfold countBelow
    refine card_le_card_of_injOn (fun i => b+w*i) ?_ ?_
    · intro i hi
      have hlt : i < Y*C := mem_range.mp (hI hi)
      simp only [Finset.mem_coe,mem_filter]
      constructor
      · apply mem_range.mpr
        calc
          _ < b+w*(Y*C) := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt hw) _
          _ ≤ b*C+w*Y*C := by
            rw [mul_assoc w]
            exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
          _ = D*C := (add_mul ..).symm
          _ ≤ N := Nat.mul_div_le N D
      rw [show a+d*(b+w*i) = (a+d*t)+2*d*(u+v*i) by unfold b w; ring]
      exact ⟨ho.add_even ((even_two.mul_right d).mul_right _),(hg i hi).1⟩
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel he)
  have h1 : C ≤ 2 * countBelow (fun i => Odd (a+d*i) ∧ G (a+d*i)) N :=
    (Nat.le_mul_of_pos_left _ hy).trans (hc.trans (Nat.mul_le_mul_left _ hsub))
  calc
    _ ≤ (C+1)*D := (Nat.lt_mul_div_succ N hD).le.trans_eq (mul_comm _ _)
    _ ≤ (4*countBelow (fun i => Odd (a+d*i) ∧ G (a+d*i)) N)*D :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem grid_density_iff {a d : ℕ} (hd : 0 < d) :
    (∃ t : ℕ, Odd (a+d*t) ∧ Two (a+d*t)) ↔
      ∀ K B : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        N ≤ c * countBelow (fun i => Odd (a+d*i) ∧ powerGrid (a+d*i) K B) N := by
  classical
  constructor
  · rintro ⟨t,ho,hs⟩ K B
    exact (local_power_grid K B).positive_on_progression hd ⟨t,ho,ho,hs⟩
  intro h
  obtain ⟨c,_,hc⟩ := h 1 0
  obtain ⟨N,hN,hpos⟩ := (hc.and (eventually_gt_atTop 0)).exists
  have hcard : 0 < countBelow (fun i => Odd (a+d*i) ∧ powerGrid (a+d*i) 1 0) N :=
    Nat.pos_of_mul_pos_left (hpos.trans_le hN)
  unfold countBelow at hcard
  obtain ⟨t,ht⟩ := card_pos.mp hcard
  simp only [mem_filter] at ht
  obtain ⟨ho,a',b',L,_,_,_,he⟩ := ht.2
  obtain ⟨k,hk,hke⟩ := he 0 (by decide) 0 (by decide)
  exact ⟨t,ho,k,_,_,hk,by rw [add_assoc]; exact hke⟩

theorem Width.product_density {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (Q : Finset ℕ) (j e : ℕ → ℕ) (hq : ∀ q ∈ Q, q.Prime) (hc : Q.card ≤ 4)
    (hm : d ∣ ∏ q ∈ Q, (2^(q^j q)-1)^e q) (K B : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => Odd (a+d*i) ∧ powerGrid (a+d*i) K B) N := by
  obtain ⟨i,ho,a',b',L,_,_,_,he⟩ := (product_grids hd ha Q j e hq hc hm 1 0).exists
  obtain ⟨k,hk,hke⟩ := he 0 (by decide) 0 (by decide)
  exact (grid_density_iff hd).mp ⟨i,ho,k,_,_,hk,by rw [add_assoc]; exact hke⟩ K B

#print axioms Erdos11.Width.product_density
#print axioms Erdos11.LocalPatterns.positive_on_progression
#print axioms Erdos11.grid_density_iff
end Erdos11
end
