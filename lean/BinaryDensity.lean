module

public import FailureDensity
public import Pairs
public import PeriodGrids

@[expose] public section

open Finset Filter Topology
open scoped Classical

namespace Erdos11

variable {n d : ℕ}

private theorem no_one_iff (n : ℕ) : ¬One n ↔ Avoids (fun j : ℕ => 2^j) n := by
  constructor
  · exact fun h j k hk he => h ⟨k,j,hk,he⟩
  · rintro h ⟨k,j,hk,he⟩
    exact h j k hk he

private theorem power_cycle {p : ℕ} (hd : 0 < d) (hp : p.Prime) (ho : Odd p)
    (hpd : p^2 ∣ d) (j : ℕ) :
    2^j ≡ 2^(j+2*d.factorial) [MOD p^2] := by
  rw [pow_two_modEq_iff hp ho,Nat.left_modEq_add_iff]
  have hle : p*(p-1) ≤ d := by
    rw [sq] at hpd
    exact (Nat.mul_le_mul_left p (Nat.sub_le ..)).trans (Nat.le_of_dvd hd hpd)
  exact (squareOrder_dvd hp ho).trans
    ((Nat.dvd_factorial (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)) hle).trans
      (dvd_mul_left ..))

def oneBlocked (n d : ℕ) : Prop :=
  ∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ d ∧ 2^j ≡ n [MOD p^2]

theorem one_blocked_iff (hd : 0 < d) (hn : ¬4 ∣ n) :
    oneBlocked n d ↔ ∀ t : ℕ, ¬One (n+d*t) := by
  simp only [no_one_iff,avoids_progression_iff _ _ hd]
  constructor
  · intro h j
    obtain ⟨p,hp,_,hv,he⟩ := h j
    exact ⟨p,hp,hv,he⟩
  · intro h j
    obtain ⟨p,hp,hv,he⟩ := h (j+2*d.factorial)
    have ho : Odd p := by
      apply hp.odd_of_ne_two
      rintro rfl
      have h2 : 2 ≤ j+2*d.factorial := by have := Nat.factorial_pos d; omega
      exact hn ((he.dvd_iff (dvd_refl _)).mp (pow_dvd_pow 2 h2))
    exact ⟨p,hp,ho,hv,(power_cycle hd hp ho hv j).trans he⟩

theorem oneBlocked.double (hd : 0 < d) : oneBlocked (2*n) d ↔ oneBlocked n d := by
  constructor
  · intro h j
    obtain ⟨p,hp,ho,hv,he⟩ := h (j+1)
    rw [pow_succ' 2 j] at he
    exact ⟨p,hp,ho,hv,Nat.ModEq.cancel_left_of_coprime (ho.pow (n := 2)).coprime_two_right he⟩
  · intro h j
    obtain ⟨p,hp,ho,hv,he⟩ := h (j+2*d.factorial-1)
    have ht := he.mul_left 2
    have hh : 1 ≤ j+2*d.factorial := by have := Nat.factorial_pos d; omega
    rw [← pow_succ',Nat.sub_add_cancel hh] at ht
    exact ⟨p,hp,ho,hv,(power_cycle hd hp ho hv j).trans ht⟩

theorem oneBlocked.double_step : oneBlocked n (2*d) ↔ oneBlocked n d := by
  constructor
  · intro h j
    obtain ⟨p,hp,ho,hv,he⟩ := h j
    have ho2 : Odd (p^2) := ho.pow
    exact ⟨p,hp,ho,ho2.coprime_two_right.dvd_of_dvd_mul_left hv,he⟩
  · intro h j
    obtain ⟨p,hp,ho,hv,he⟩ := h j
    exact ⟨p,hp,ho,hv.trans (dvd_mul_left ..),he⟩

theorem double_progression_iff (hd : 0 < d) (hn : Odd n) :
    (∀ t : ℕ, ¬One (2*n+d*t)) ↔ ∀ t : ℕ, ¬One (n+d*t) := by
  rw [Nat.odd_iff] at hn
  rw [← one_blocked_iff hd (by omega : ¬4 ∣ 2*n), ← one_blocked_iff hd (by omega : ¬4 ∣ n)]
  exact oneBlocked.double hd

theorem double_progression_at_iff (hn : Odd n) :
    ProgressionAt (fun m => ¬One m) (2*n) ↔ ProgressionAt (fun m => ¬One m) n :=
  exists_congr fun _ => and_congr_right fun hd => double_progression_iff hd hn

theorem nonfour_progression_iff :
    (∃ a d : ℕ, 0 < d ∧ ∀ t : ℕ, ¬4 ∣ a+d*t ∧ ¬One (a+d*t)) ↔
      ∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c := by
  rw [← one_progression_iff]
  constructor
  · rintro ⟨a,d,hd,h⟩
    have ha : ¬4 ∣ a := by simpa using (h 0).1
    obtain ⟨m,ho,hm⟩ : ∃ m : ℕ, Odd m ∧ ∀ t : ℕ, ¬One (m+d*t) := by
      by_cases hodd : Odd a
      · exact ⟨a,hodd,fun t => (h t).2⟩
      rw [Nat.odd_iff] at hodd
      have ho : Odd (a/2) := Nat.odd_iff.mpr (by omega)
      refine ⟨a/2,ho,(double_progression_iff hd ho).mp ?_⟩
      rw [show 2*(a/2) = a by omega]
      exact fun t => (h t).2
    refine ⟨m,2*d,by positivity,fun t => ⟨ho.add_even ((even_two.mul_right d).mul_right t),?_⟩⟩
    rw [show m+2*d*t = m+d*(2*t) by ring]
    exact hm (2*t)
  · rintro ⟨a,d,hd,h⟩
    exact ⟨a,d,hd,fun t => ⟨by have := Nat.odd_iff.mp (h t).1; omega,(h t).2⟩⟩

#print axioms Erdos11.double_progression_iff
#print axioms Erdos11.nonfour_progression_iff

end Erdos11
end

@[expose] public section

open Finset Filter Topology
open scoped Classical

namespace Erdos11

private noncomputable def entries (S : ℕ → Prop) (N : ℕ) := (range N).filter S

private theorem entries_mem {S : ℕ → Prop} {N n : ℕ} :
    n ∈ entries S N ↔ n < N ∧ S n := by
  rw [entries,mem_filter,mem_range]

theorem double_mismatch_sparse :
    Sparse (fun m => Odd m ∧ ¬(One m ↔ One (2*m))) := by
  intro k
  obtain ⟨d,hd,_,h⟩ := periodic_approximation (fun j : ℕ => 2^j) (2*k)
  simp only [← no_one_iff] at h
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨B,fun N hN => ?_⟩
  let g (m : ℕ) := if One m then 2*m else m
  have hm : (entries (fun m => Odd m ∧ ¬(One m ↔ One (2*m))) N).card ≤
      (entries (fun n => ¬One n ∧ ¬∀ t, ¬One (n+d*t)) (2*N)).card := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro m hh
      obtain ⟨hl,ho,he⟩ := entries_mem.mp hh
      rw [SetLike.mem_coe,entries_mem]
      unfold g
      split
      next hu =>
        refine ⟨by omega,fun hw => he (iff_of_true hu hw),fun hp => ?_⟩
        have ht := (double_progression_iff hd ho).mp hp 0
        exact ht (by simpa using hu)
      next hu =>
        refine ⟨by omega,hu,fun hp => ?_⟩
        have ht : ¬One (2*m) := by simpa using (double_progression_iff hd ho).mpr hp 0
        exact he (iff_of_false hu ht)
    · intro m hm n hn he
      have ho := Nat.odd_iff.mp (entries_mem.mp hm).2.1
      have hp := Nat.odd_iff.mp (entries_mem.mp hn).2.1
      unfold g at he
      split at he <;> split at he <;> omega
  have ha := (Nat.mul_le_mul_left (2*k) hm).trans (hB (2*N) (by omega))
  rw [mul_assoc] at ha
  exact Nat.le_of_mul_le_mul_left ha (by decide)

private theorem count_cover {S T U : ℕ → Prop}
    (h : ∀ n, S n → T n ∨ U n) (N : ℕ) :
    countBelow S N ≤ countBelow T N + countBelow U N := by
  unfold countBelow
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro n hm
  obtain ⟨hr,hs⟩ := mem_filter.mp hm
  rcases h n hs with ht | hu
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,ht⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,hu⟩)

private theorem frequency_cover {S T U : ℕ → Prop}
    (h : ∀ n, S n → T n ∨ U n) (N : ℕ) :
    frequency S N ≤ frequency T N + frequency U N := by
  have hcnt := count_cover h N
  unfold frequency
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)

private theorem thin_equiv {S T U : ℕ → Prop} {δ : ℝ}
    (h : Tendsto (frequency S) atTop (𝓝 δ)) (hu : Sparse U)
    (hl : ∀ n, S n → T n ∨ U n) (hr : ∀ n, T n → S n ∨ U n) :
    Tendsto (frequency T) atTop (𝓝 δ) := by
  have hs := (sparse_iff_tendsto_zero _).mp hu
  have h1 := h.sub hs
  have h2 := h.add hs
  rw [sub_zero] at h1
  rw [add_zero] at h2
  exact h1.squeeze' h2 (Eventually.of_forall fun N => sub_le_iff_le_add.mpr (frequency_cover hl N))
    (Eventually.of_forall (frequency_cover hr))

theorem double_failure_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ)) :
    Tendsto (frequency fun n => Odd n ∧ ¬One (2*n)) atTop (𝓝 δ) := by
  refine thin_equiv h double_mismatch_sparse ?_ ?_
  · rintro n ⟨ho,hn⟩
    by_cases h : One (2*n)
    · exact .inr ⟨ho,fun hh => hn (hh.mpr h)⟩
    exact .inl ⟨ho,h⟩
  · rintro n ⟨ho,hn⟩
    by_cases h : One n
    · exact .inr ⟨ho,fun hh => hn (hh.mp h)⟩
    exact .inl ⟨ho,h⟩

private theorem binary_count {S T U : ℕ → Prop}
    (ho : ∀ n, Odd n ∧ S n ↔ T n) (he : ∀ n, S (2*n) ↔ U n) (N : ℕ) :
    countBelow S N = countBelow T N + countBelow U ((N+1)/2) := by
  let A := entries S N
  have ha : A.filter Odd = entries T N := by
    ext n
    simp only [A,mem_filter,entries_mem]
    rw [← ho n]
    exact ⟨fun ⟨⟨hr,hf⟩,ho⟩ => ⟨hr,ho,hf⟩,fun ⟨hr,ho,hf⟩ => ⟨⟨hr,hf⟩,ho⟩⟩
  have hb : (A.filter (fun n => ¬Odd n)).card = (entries U ((N+1)/2)).card := by
    symm
    refine card_bij (fun m _ => 2*m) ?_ (fun _ _ _ _ h => by omega) ?_
    · intro m hm
      obtain ⟨hr,hf⟩ := entries_mem.mp hm
      exact mem_filter.mpr ⟨entries_mem.mpr ⟨by omega,(he m).mpr hf⟩,by rw [Nat.odd_iff]; omega⟩
    · intro n hn
      obtain ⟨hh,ho⟩ := mem_filter.mp hn
      obtain ⟨hr,hf⟩ := entries_mem.mp hh
      rw [Nat.odd_iff] at ho
      have heq : 2*(n/2) = n := by omega
      exact ⟨n/2,entries_mem.mpr ⟨by omega,(he _).mp (by rwa [heq])⟩,heq⟩
  have h := card_filter_add_card_filter_not (s:=A) Odd
  rw [ha,hb] at h
  exact h.symm

private theorem nonfour_count (N : ℕ) :
    countBelow (fun n => ¬4 ∣ n ∧ ¬One n) N =
      countBelow (fun n => Odd n ∧ ¬One n) N +
      countBelow (fun n => Odd n ∧ ¬One (2*n)) ((N+1)/2) := by
  apply binary_count
  · intro n
    simp only [Nat.odd_iff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by have := h.1; omega,h.2⟩⟩
  intro n
  simp only [Nat.odd_iff]
  exact and_congr_left fun _ => by omega

private theorem half_density :
    Tendsto (fun N : ℕ => (((N+1)/2 : ℕ) : ℝ) / N) atTop (𝓝 (1/2)) := by
  have hu := (tendsto_const_nhds (x := (1:ℝ)/2)).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hu
  refine tendsto_const_nhds.squeeze' hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hp : (0:ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hp]
    have h : (N:ℝ) ≤ 2*((((N+1)/2 : ℕ) : ℝ)) := by exact_mod_cast (show N ≤ 2*((N+1)/2) by omega)
    linarith only [h]
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hp : (0:ℝ) < N := by exact_mod_cast hN
    have h : 2*((((N+1)/2 : ℕ) : ℝ)) ≤ (N:ℝ)+1 :=
      by exact_mod_cast (show 2*((N+1)/2) ≤ N+1 by omega)
    field_simp
    linarith only [h]

theorem nonfour_failure_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ)) :
    Tendsto (frequency fun n => ¬4 ∣ n ∧ ¬One n) atTop (𝓝 (3*δ/2)) := by
  have ht : Tendsto (fun N : ℕ => (N+1)/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with N hN
    omega
  have hd := (double_failure_density h).comp ht
  have hu := h.add (hd.mul half_density)
  rw [show δ+δ*(1/2) = 3*δ/2 by ring] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply,frequency,nonfour_count,Nat.cast_add,add_div]
  have h2 : (0:ℝ) < (((N+1)/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (N+1)/2 by omega)
  rw [← mul_div_assoc,div_mul_cancel₀ _ h2.ne']

#print axioms Erdos11.double_mismatch_sparse
#print axioms Erdos11.double_failure_density
#print axioms Erdos11.nonfour_failure_density

end Erdos11
end

@[expose] public section

open Finset Filter Topology
open scoped Classical
namespace Erdos11

theorem nonfour_density_iff :
    Tendsto (frequency fun n => ¬4 ∣ n ∧ ¬One n) atTop (𝓝 0) ↔
      Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0) := by
  obtain ⟨δ,h,_⟩ := one_failure_density_upper
  have ht := nonfour_failure_density h
  constructor
  · intro hh
    have hz := tendsto_nhds_unique ht hh
    rwa [show (0:ℝ) = δ by linarith only [hz]]
  · intro hh
    have hz := tendsto_nhds_unique h hh
    simpa only [hz,mul_zero,zero_div] using ht

theorem double_density_iff :
    Tendsto (frequency fun n => Odd n ∧ ¬One (2*n)) atTop (𝓝 0) ↔
      Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0) := by
  obtain ⟨δ,h,_⟩ := one_failure_density_upper
  refine ⟨fun hh => ?_,double_failure_density⟩
  rwa [tendsto_nhds_unique hh (double_failure_density h)]

theorem sparse_nonfour_iff :
    Sparse (fun n => ¬4 ∣ n ∧ ¬One n) ↔
      ¬∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c :=
  (sparse_iff_tendsto_zero _).trans (nonfour_density_iff.trans density_one_power_iff)

theorem sparse_double_iff :
    Sparse (fun n => Odd n ∧ ¬One (2*n)) ↔
      ¬∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c :=
  (sparse_iff_tendsto_zero _).trans (double_density_iff.trans density_one_power_iff)

namespace Capped
variable {p n d : ℕ} {P X : Finset ℕ}

private def active (p n : ℕ) : Prop := ∃ j : ℕ, 2^j ≡ n [MOD p^2]

private noncomputable def score (p n : ℕ) : ℚ :=
  if active p n then min 1 (390 * (1 / (squareOrder p : ℚ))) else 0

private theorem nonneg (p n : ℕ) : 0 ≤ score p n := by
  unfold score
  split
  · exact le_min (by norm_num) (by positivity)
  exact le_rfl

private theorem le_one (_ : Wieferich p) (n : ℕ) : score p n ≤ 1 := by
  unfold score
  split
  · exact min_le_left ..
  norm_num

private theorem congr {r s : ℕ} (he : r ≡ s [MOD p^2]) : score p r = score p s := by
  have ha : active p r ↔ active p s := exists_congr fun _ =>
    ⟨fun h => h.trans he,fun h => h.trans he.symm⟩
  simp only [score,ha]

private theorem residue_sum (hp : Wieferich p) :
    ∑ n ∈ range (p^2), score p n ≤ 390 := by
  let t := squareOrder p
  let A := (range (p^2)).filter (active p)
  have ht : 0 < t := squareOrder_pos hp.1 hp.2.1
  have hc : A.card ≤ t := by
    let f (i : ℕ) := 2^i % (p^2)
    refine le_trans (card_le_card (t:=(range t).image f) ?_) (card_image_le.trans (card_range t).le)
    intro n hn
    obtain ⟨hr,j,he⟩ := mem_filter.mp hn
    have hm := ((pow_two_modEq_iff hp.1 hp.2.1 _ j).mpr (Nat.mod_modEq j t)).trans he
    exact mem_image.mpr ⟨j%t,mem_range.mpr (Nat.mod_lt j ht),
      Eq.trans hm (Nat.mod_eq_of_lt (mem_range.mp hr))⟩
  unfold score
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : (A.card : ℚ) ≤ t := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans ?_
  change (A.card : ℚ) * (390 * (1 / (t:ℚ))) ≤ 390
  field_simp
  linarith only [h]

private theorem capped_weight (hw : ∀ p ∈ P, Wieferich p ∧ 100000 < p)
    (ha : ∀ p ∈ P, active p n) :
    390 * (∑ p ∈ P, 1 / (squareOrder p:ℚ)) ≤ (∑ p ∈ P, score p n) + 351/33 := by
  let S := P.filter (fun p => 1 < 390*(1/(squareOrder p:ℚ)))
  have h := large_fiber_weight S (fun p ph => hw p (mem_filter.mp ph).1)
  have he : (∑ p ∈ P, (390*(1/(squareOrder p:ℚ)) - score p n)) =
      ∑ p ∈ S, (390*(1/(squareOrder p:ℚ)) - 1) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p ph
    rw [score,ite_eq_left (ha p ph)]
    split
    next hl => rw [min_eq_left hl.le]
    next hl => rw [min_eq_right (not_lt.mp hl),sub_self]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at he
  linarith only [h,he]

private theorem threshold (hd : 0 < d) (hn : oneBlocked n d) :
    let P := d.primeFactors.filter (fun p => Wieferich p ∧ 100000 < p ∧ p^2 ∣ d)
    248 ≤ ∑ p ∈ P, score p n := by
  intro P
  let A := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d ∧ active p n)
  let W := A.filter Wieferich
  let S := (W.erase 1093).erase 3511
  have hp : OddPrimes A := fun _ ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1,(mem_filter.mp ph).2.1⟩
  have hs : S ⊆ P := by
    intro p ph
    obtain ⟨h1,ph⟩ := mem_erase.mp ph
    obtain ⟨h2,ph⟩ := mem_erase.mp ph
    obtain ⟨ph,hw⟩ := mem_filter.mp ph
    exact mem_filter.mpr ⟨(mem_filter.mp ph).1,hw,wieferich_gt hw h2 h1,(mem_filter.mp ph).2.2.1⟩
  have hc : SquareCover (fun j : ℕ => 2^j) A (fun _ => n) := by
    intro j
    obtain ⟨p,hp,ho,hv,he⟩ := hn j
    refine ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,?_,hd.ne'⟩,ho,hv,⟨j,he⟩⟩,he⟩
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hv
  obtain ⟨c,hc⟩ := (square_cover_iff_exponent_cover hp).mp ⟨_,hc⟩
  have h0 := (mass_needed_for_cover hp hc).trans_le (weight_erase W 1093)
  have h1 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h0
  rw [known_square_orders.2] at h1
  have hw (p) (ph : p ∈ S) : Wieferich p ∧ 100000 < p :=
    ⟨(mem_filter.mp (hs ph)).2.1,(mem_filter.mp (hs ph)).2.2.1⟩
  have ha (p) (ph : p ∈ S) : active p n :=
    (mem_filter.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase ph))).1).2.2.2
  have h2 := capped_weight hw ha
  have h3 := sum_le_sum_of_subset_of_nonneg (f:=fun p => score p n) hs (fun _ _ _ => nonneg ..)
  unfold S at h2 h3
  norm_num only [Nat.cast_ofNat] at h0 h1
  linarith only [h0,h1,h2,h3]

theorem obstruction_moment (hd : 0 < d) (hx : X ⊆ range d)
    (hf : ∀ n ∈ X, oneBlocked n d) :
    100000^248 * Nat.factorial 248 * X.card ≤ 390^248 * d := by
  let P := d.primeFactors.filter (fun p => Wieferich p ∧ 100000 < p ∧ p^2 ∣ d)
  refine Diagonal.score_moment (b := 390) (P:=P) nonneg congr residue_sum le_one _ hx ?_ ?_
  · exact fun _ ph => (mem_filter.mp ph).2
  intro n nh
  rw [Nat.cast_ofNat]
  exact threshold hd (hf n nh)

#print axioms Erdos11.Capped.obstruction_moment
end Capped
end Erdos11
end

@[expose] public section

open Finset Filter Topology
open scoped Classical
namespace Erdos11

variable {d : ℕ} {X : Finset ℕ}

theorem oneBlocked.odd_step {m n k : ℕ} :
    oneBlocked n (2^k*m) ↔ oneBlocked n m := by
  induction k with
  | zero => rw [pow_zero,one_mul]
  | succ k ih => rwa [pow_succ',mul_assoc,oneBlocked.double_step]

theorem oneBlocked.of_modEq {n m : ℕ} (hn : oneBlocked n d) (he : n ≡ m [MOD d]) :
    oneBlocked m d := by
  intro j
  obtain ⟨p,hp,ho,hv,hr⟩ := hn j
  exact ⟨p,hp,ho,hv,hr.trans (he.of_dvd hv)⟩

set_option exponentiation.threshold 2048 in
theorem obstruction_rarity (hd : 0 < d) (hx : X ⊆ range d)
    (hf : ∀ n ∈ X, oneBlocked n d) :
    10^1085 * X.card ≤ d := by
  have h : 10^1085 * 390^248 ≤ 100000^248 * Nat.factorial 248 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 390^248)
  rw [← mul_assoc,mul_comm (390^248)]
  exact (Nat.mul_le_mul_right _ h).trans (Capped.obstruction_moment hd hx hf)

theorem nonfour_residue_rarity (hd : 0 < d) (hx : X ⊆ range d)
    (hf : ∀ n ∈ X, ¬4 ∣ n ∧ ∀ t, ¬One (n+d*t)) :
    10^1085 * X.card ≤ d :=
  obstruction_rarity hd hx (fun n nh => (one_blocked_iff hd (hf n nh).1).mpr (hf n nh).2)

theorem odd_residue_rarity (hd : 0 < d) (he : Even d) (hx : X ⊆ range d)
    (hf : ∀ n ∈ X, Odd n ∧ ∀ t, ¬One (n+d*t)) :
    10^1085 * (2*X.card) ≤ d := by
  obtain ⟨k,m,hm,hk⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  let g (x : ℕ) := (x+m)%d
  have hi : Set.InjOn g X := by
    intro a ha b hb hab
    have h : a ≡ b [MOD d] := Nat.ModEq.add_right_cancel' m hab
    exact h.eq_of_lt_of_lt (mem_range.mp (hx ha)) (mem_range.mp (hx hb))
  have hdis : Disjoint X (X.image g) := by
    rw [disjoint_left]
    intro a ha h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have h2 : 2 ∣ g b :=
      ((Nat.mod_modEq (b+m) d).dvd_iff he.two_dvd).mpr ((hf b hb).1.add_odd hm).two_dvd
    exact (hf (g b) ha).1.not_two_dvd_nat h2
  have hc : (X ∪ X.image g).card = 2*X.card := by
    rw [card_union_of_disjoint hdis,card_image_of_injOn hi,two_mul]
  have hX (n) (nh : n ∈ X) : oneBlocked n d := by
    have ho := Nat.odd_iff.mp (hf n nh).1
    exact (one_blocked_iff hd (by omega : ¬4 ∣ n)).mpr (hf n nh).2
  rw [← hc]
  apply obstruction_rarity hd
  · intro a ha
    rcases mem_union.mp ha with h | h
    · exact hx h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hd)
  intro a ha
  rcases mem_union.mp ha with h | h
  · exact hX a h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  have hu := hX b hb
  have hv : oneBlocked b m := oneBlocked.odd_step.mp (hk ▸ hu)
  have hmod : g b ≡ b [MOD m] :=
    ((Nat.mod_modEq (b+m) d).of_dvd (by rw [hk]; exact dvd_mul_left ..)).trans
      (Nat.add_modEq_left_iff.mpr (dvd_refl m))
  have hh : oneBlocked (g b) (2^k*m) := oneBlocked.odd_step.mpr (hv.of_modEq hmod.symm)
  exact hk.symm ▸ hh

theorem odd_failure_density_upper :
    ∃ δ : ℝ, Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ) ∧
      δ ≤ 1 / (2*10^1085) := by
  have ht := failure_density (fun j : ℕ => 2^j)
  simp only [← no_one_iff] at ht
  refine ⟨_,ht,csSup_le ⟨0,1,by decide,∅,empty_subset _,by simp,by simp⟩ ?_⟩
  rintro x ⟨d,hd,X,hX,hs,rfl⟩
  have hf (n) (nh : n ∈ X) : Odd n ∧ ∀ t, ¬One (n+d*t) := by
    have he := Nat.mod_eq_of_lt (mem_range.mp (hX nh))
    exact ⟨(hs n (by rwa [he])).1,fun t => (hs _ (by rwa [Nat.add_mul_mod_self_left,he])).2⟩
  rcases X.eq_empty_or_nonempty with h | ⟨n,nh⟩
  · rw [h,card_empty,Nat.cast_zero,zero_div]
    positivity
  have he : Even d := by
    have hr := Nat.mod_eq_of_lt (mem_range.mp (hX nh))
    have ho := Nat.odd_iff.mp (hf n nh).1
    have ha := Nat.odd_iff.mp (hs (n+d) (by rwa [Nat.add_mod_right,hr])).1
    exact even_iff_two_dvd.mpr (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm, mul_comm 2,mul_assoc]
  exact_mod_cast odd_residue_rarity hd he hX hf

theorem nonfour_failure_density_upper :
    ∃ δ : ℝ, Tendsto (frequency fun n => ¬4 ∣ n ∧ ¬One n) atTop (𝓝 δ) ∧
      δ ≤ 3 / (4*10^1085) := by
  obtain ⟨δ,h,hu⟩ := odd_failure_density_upper
  refine ⟨_,nonfour_failure_density h,?_⟩
  exact (show 3*δ/2 ≤ 3*(1/(2*10^1085))/2 from
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (by norm_num)).trans_eq
    (by generalize (10:ℝ)^1085 = x; ring)

#print axioms Erdos11.nonfour_density_iff
#print axioms Erdos11.double_density_iff
#print axioms Erdos11.sparse_nonfour_iff
#print axioms Erdos11.sparse_double_iff
#print axioms Erdos11.obstruction_rarity
#print axioms Erdos11.nonfour_residue_rarity
#print axioms Erdos11.odd_residue_rarity
#print axioms Erdos11.odd_failure_density_upper
#print axioms Erdos11.nonfour_failure_density_upper

end Erdos11
end

@[expose] public section
open Filter Finset Topology
open scoped Classical
namespace Erdos11

variable {n d : ℕ}

def reflectedRun (n K B : ℕ) : Prop :=
  ∃ a L : ℕ, B < a ∧ B < L ∧ ∀ i < K, Squarefree (2^(a+i*L)*n - 1)

def reflectedPower (n : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ Squarefree (2^j*n - 1)

theorem reflected_one_iff (n : ℕ) : reflectedRun n 1 0 ↔ reflectedPower n := by
  constructor
  · rintro ⟨a,L,ha,_,h⟩
    exact ⟨a,ha,by simpa using h 0 (by decide)⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,1,ha,by decide,fun i hi => by simpa [show i = 0 by omega]⟩

theorem oneBlocked.scale (hd : 0 < d) (j : ℕ) : oneBlocked (2^j*n) d ↔ oneBlocked n d := by
  induction j with
  | zero => rw [pow_zero,one_mul]
  | succ k ih => rwa [pow_succ',mul_assoc,oneBlocked.double hd]

theorem oneBlocked.no_reflection (hd : 0 < d) (hn : oneBlocked n d) (j : ℕ) :
    ¬Squarefree (2^j*n - 1) := by
  intro h
  obtain ⟨p,hp,_,_,he⟩ := (oneBlocked.scale hd j).mpr hn 0
  rw [pow_zero] at he
  apply Nat.squarefree_iff_prime_squarefree.mp h p hp
  by_cases h0 : n = 0
  · simp [h0]
  have ht : 1 ≤ 2^j*n := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero h0)
  rw [← sq]
  exact (Nat.modEq_iff_dvd' ht).mp he

private theorem reflected_local (hd : 0 < d) (hn : ¬oneBlocked n d) (B : ℕ) :
    ∃ a L : ℕ, B < a ∧ B < L ∧ ∀ i p : ℕ, p.Prime → p^2 ∣ d →
      ¬2^(a+i*L)*n ≡ 1 [MOD p^2] := by
  unfold oneBlocked at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  let L := (B+1)*d.factorial
  let a := (B+j+1)*L-j
  have hl : B < L := Nat.le_mul_of_pos_right _ (Nat.factorial_pos d)
  have hu : B+j+1 ≤ (B+j+1)*L := Nat.le_mul_of_pos_right _ (by omega)
  have ha : B < a := by unfold a; omega
  refine ⟨a,L,ha,hl,fun i p hp hv he => ?_⟩
  have ho : Odd p := by
    apply hp.odd_of_ne_two
    rintro rfl
    exact Nat.prime_two.not_dvd_one ((he.dvd_iff (by decide : 2 ∣ 2^2)).mp
      (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _))
  have hle : p*(p-1) ≤ d := by
    rw [sq] at hv
    exact (Nat.mul_le_mul_left p (Nat.sub_le ..)).trans (Nat.le_of_dvd hd hv)
  have ht : squareOrder p ∣ L := (squareOrder_dvd hp ho).trans
    ((Nat.dvd_factorial (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)) hle).trans
      (dvd_mul_left ..))
  have hmod : 2^(a+i*L+j) ≡ 1 [MOD p^2] := by
    rw [show a+i*L+j = (B+j+1+i)*L by rw [add_mul]; unfold a; omega]
    conv_rhs => rw [← pow_zero (2:ℕ)]
    exact (pow_two_modEq_iff hp ho _ _).mpr
      (Nat.modEq_zero_iff_dvd.mpr (ht.trans (dvd_mul_left ..)))
  have hf := he.mul_left (2^j)
  rw [← mul_assoc,← pow_add,add_comm j,mul_one] at hf
  have hg := (hmod.mul_right n).symm.trans hf
  rw [one_mul] at hg
  exact hj p hp ho hv hg.symm

theorem reflected_progression_iff (hd : 0 < d) :
    oneBlocked n d ↔ ∀ t, ¬reflectedPower (n+d*t) := by
  constructor
  · rintro hn t ⟨j,_,hj⟩
    exact (hn.of_modEq (Nat.left_modEq_add_iff.mpr (dvd_mul_right d t))).no_reflection hd j hj
  intro hf
  by_contra hn
  obtain ⟨a,L,ha,_,hs⟩ := reflected_local hd hn 0
  have ht : ∀ t : ℕ, Avoids (fun _ : Unit => 1) (2^a*n+(2^a*d)*t) := by
    intro t _ k hk he
    rw [mul_assoc,← mul_add] at he
    exact hf t ⟨a,ha,by rw [he,Nat.add_sub_cancel]; exact hk⟩
  obtain ⟨p,hp,hv,he⟩ :=
    (avoids_progression_iff _ _ (by positivity : 0 < 2^a*d)).mp ht ()
  have ho : Odd p := by
    apply hp.odd_of_ne_two
    rintro rfl
    exact Nat.prime_two.not_dvd_one ((he.dvd_iff (by decide : 2 ∣ 2^2)).mpr
      (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _))
  have hv' := ((ho.coprime_two_right.pow_left 2).pow_right a).dvd_of_dvd_mul_left hv
  exact hs 0 p hp hv' (by simpa using he.symm)

theorem reflected_iff_one_progression (hd : 0 < d) (hn : ¬4 ∣ n) :
    (∃ t, reflectedPower (n+d*t)) ↔ ∃ t, One (n+d*t) := by
  rw [← not_iff_not,not_exists,not_exists,← reflected_progression_iff hd,one_blocked_iff hd hn]

#print axioms Erdos11.reflected_progression_iff
#print axioms Erdos11.reflected_iff_one_progression
end Erdos11
end

@[expose] public section
open Filter Finset Topology
open scoped Classical
namespace Erdos11

private theorem reflected_tail (K B Y : ℕ) (hy : 2 ≤ Y) :
    ∃ d M : ℕ, 0 < d ∧ ∀ C N : ℕ, M*(d*Y) < C → N ≤ d*Y*C →
      countBelow (fun n => (∀ d, 0 < d → ¬oneBlocked n d) ∧ ¬reflectedRun n K B) N ≤
        1 + d*(K*(2*C)) := by
  let P := (range (Y+1)).filter Nat.Prime
  let d := ∏ p ∈ P, p^2
  have hd : 0 < d := prod_pos fun p ph => pow_pos (mem_filter.mp ph).2.pos 2
  have hp (p) (ph : p ∈ P) : p.Prime := (mem_filter.mp ph).2
  have hv (p) (ph : p ∈ P) : p^2 ∣ d := dvd_prod_of_mem (fun q => q^2) ph
  have h (b : ℕ) : ∃ a L, ¬oneBlocked b d → B < a ∧ B < L ∧
      ∀ i p : ℕ, p.Prime → p^2 ∣ d → ¬2^(a+i*L)*b ≡ 1 [MOD p^2] := by
    by_cases hb : oneBlocked b d
    · exact ⟨0,0,fun hn => (hn hb).elim⟩
    obtain ⟨a,L,hh⟩ := reflected_local hd hb B
    exact ⟨a,L,fun _ => hh⟩
  choose a L ha using h
  let f (b i : ℕ) := 2^(a b+i*L b)
  let M := (range d).sup fun b => (range K).sup (f b)
  refine ⟨d,M,hd,fun C N hC hN => ?_⟩
  let Q := (range C).filter fun p => Y < p ∧ Nat.Coprime p (2*d)
  let bad (b i : ℕ) := Q.biUnion fun p =>
    (range (Y*C)).filter fun t => f b i*b + f b i*d*t ≡ 1 [MOD p^2]
  let points (b : ℕ) := ((range K).biUnion (bad b)).image fun t => b + d*t
  have hb (b i : ℕ) : (bad b i).card ≤ 2*C := by
    apply one_shift_hits (f b i*b) (f b i*d) 1 Y C (by omega) Q
      ((card_filter_le ..).trans_eq (card_range C))
    intro p ph
    obtain ⟨_,hl,hc⟩ := mem_filter.mp ph
    exact ⟨hl,((hc.of_dvd_right (dvd_mul_right ..)).pow_right _).mul_right
      (hc.of_dvd_right (dvd_mul_left ..))⟩
  have hpoints (b : ℕ) : (points b).card ≤ K*(2*C) := by
    refine card_image_le.trans (card_biUnion_le.trans ((sum_le_sum (fun i _ => hb b i)).trans ?_))
    rw [sum_const,card_range,smul_eq_mul]
  have hcard : (({0} : Finset ℕ) ∪ (range d).biUnion points).card ≤ 1 + d*(K*(2*C)) := by
    refine (card_union_le ..).trans (Nat.add_le_add (card_singleton 0).le ?_)
    refine card_biUnion_le.trans ((sum_le_sum (fun b _ => hpoints b)).trans ?_)
    rw [sum_const,card_range,smul_eq_mul]
  have hh {S : ℕ → Prop} {n : ℕ} (hn : n ∈ (range N).filter S) : n < N ∧ S n := by
    simpa only [mem_filter,mem_range] using hn
  refine le_trans (card_le_card ?_) hcard
  intro n nh
  by_cases hn : n = 0
  · exact mem_union_left _ (mem_singleton.mpr hn)
  obtain ⟨hnN,hu,hr⟩ := hh nh
  let b := n%d
  let t := n/d
  have heq : b+d*t = n := Nat.mod_add_div ..
  have hbr : b ∈ range d := mem_range.mpr (Nat.mod_lt n hd)
  have hn' : ¬oneBlocked b d := fun h => hu d hd (h.of_modEq (Nat.mod_modEq n d))
  obtain ⟨ha',hL,hs⟩ := ha b hn'
  obtain ⟨i,hi,hns⟩ : ∃ i < K, ¬Squarefree (f b i*n-1) := by
    by_contra! h
    exact hr ⟨a b,L b,ha',hL,h⟩
  have hpos : 1 < f b i*n :=
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : a b+i*L b ≠ 0)).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p,hpr,hdiv⟩ := hns
  rw [← sq] at hdiv
  have hmod := ((Nat.modEq_iff_dvd' hpos.le).mpr hdiv).symm
  have hnp : p ∉ P := by
    intro ph
    have hm := ((Nat.mod_modEq n d).of_dvd (hv p ph)).mul_left (f b i)
    exact hs i p hpr (hv p ph) (hm.trans hmod)
  have hl : Y < p :=
    lt_of_not_ge fun h => hnp (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr⟩)
  have hc : p.Coprime (2*d) :=
    ((Nat.coprime_primes hpr Nat.prime_two).mpr (by omega)).mul_right
      (Nat.Coprime.prod_right fun q qh =>
        ((Nat.coprime_primes hpr (hp q qh)).mpr (fun he => hnp (he ▸ qh))).pow_right 2)
  have hm : f b i ≤ M := (le_sup (f:=f b) (mem_range.mpr hi)).trans
    (le_sup (f:=fun u => (range K).sup (f u)) hbr)
  have hpc : p < C := by
    have h1 : p^2 < C^2 := by
      calc
        _ ≤ f b i*n-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hpos) hdiv
        _ ≤ f b i*n := Nat.sub_le ..
        _ ≤ M*(d*Y*C) := Nat.mul_le_mul hm (hnN.le.trans hN)
        _ = M*(d*Y)*C := (mul_assoc ..).symm
        _ < C^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hC (by omega)
    exact lt_of_not_ge fun hle => (Nat.pow_le_pow_left hle 2).not_gt h1
  have hq : p ∈ Q := mem_filter.mpr ⟨mem_range.mpr hpc,hl,hc⟩
  have ht : t < Y*C := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [show Y*C*d = d*Y*C by ring]
    exact hnN.trans_le hN)
  refine mem_union_right _ (mem_biUnion.mpr ⟨b,hbr,mem_image.mpr ⟨t,?_,heq⟩⟩)
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨p,hq,mem_filter.mpr
    ⟨mem_range.mpr ht,?_⟩⟩⟩
  rw [mul_assoc,← mul_add,heq]
  exact hmod

theorem reflected_sparse (K B : ℕ) :
    Sparse (fun n => (∀ d, 0 < d → ¬oneBlocked n d) ∧ ¬reflectedRun n K B) := by
  intro k
  let Y := 8*k*K+2
  obtain ⟨d,M,hd,h⟩ := reflected_tail K B Y (by unfold Y; omega)
  let H := d*Y
  have hH : 0 < H := Nat.mul_pos hd (by unfold Y; omega)
  filter_upwards [eventually_ge_atTop (M*H*H+H+2*k)] with N hN
  let C := N/H+1
  have hC : M*H < C := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hH).mpr (by omega))
  have hu : N ≤ H*C := (Nat.lt_mul_div_succ N hH).le
  have hv : H*C ≤ 2*N := by
    unfold C
    rw [mul_add,mul_one]
    have hm := Nat.mul_div_le N H
    omega
  have hmul : 4*k*(d*(K*(2*C))) ≤ H*C := by
    calc
      _ = d*(8*k*K)*C := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold Y; omega))
  refine (Nat.mul_le_mul_left k (h C N hC hu)).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  nlinarith only [hv,hmul,show 2*k ≤ N by omega]

#print axioms Erdos11.reflected_sparse
end Erdos11
end

@[expose] public section
open Filter Finset Topology
open scoped Classical
namespace Erdos11

theorem reflected_run_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ))
    {K : ℕ} (hK : 0 < K) (B : ℕ) :
    Tendsto (frequency fun n => Odd n ∧ ¬reflectedRun n K B) atTop (𝓝 δ) := by
  have h1 := sparse_nonperiodic (fun j : ℕ => 2^j)
  simp only [← no_one_iff] at h1
  have hl := h.sub ((sparse_iff_tendsto_zero _).mp h1)
  have hu := h.add ((sparse_iff_tendsto_zero _).mp (reflected_sparse K B))
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine hl.squeeze' hu (Eventually.of_forall fun N => sub_le_iff_le_add.mpr ?_)
    (Eventually.of_forall fun N => ?_)
  · refine frequency_cover ?_ N
    rintro n ⟨ho,hn⟩
    by_cases hr : reflectedRun n K B
    · obtain ⟨a,L,_,_,hs⟩ := hr
      refine .inr ⟨ho,hn,?_⟩
      rintro ⟨d,hd,hp⟩
      have hm := Nat.odd_iff.mp ho
      have hh := (one_blocked_iff hd (by omega : ¬4 ∣ n)).mpr (fun t => (hp t).2)
      exact hh.no_reflection hd _ (hs 0 hK)
    exact .inl ⟨ho,hr⟩
  · refine frequency_cover ?_ N
    rintro n ⟨ho,hn⟩
    by_cases he : One n
    · refine .inr ⟨fun d hd hh => ?_,hn⟩
      have hm := Nat.odd_iff.mp ho
      exact (one_blocked_iff hd (by omega : ¬4 ∣ n)).mp hh 0 (by simpa using he)
    exact .inl ⟨ho,he⟩

theorem reflected_failure_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ)) :
    Tendsto (frequency fun n => Odd n ∧ ¬reflectedPower n) atTop (𝓝 δ) := by
  simpa only [reflected_one_iff] using reflected_run_density h Nat.one_pos 0

theorem reflected_failure_iff :
    Tendsto (frequency fun n => Odd n ∧ ¬reflectedPower n) atTop (𝓝 0) ↔
      ¬∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c := by
  rw [← density_one_power_iff]
  obtain ⟨δ,h,_⟩ := odd_failure_density_upper
  refine ⟨fun hh => ?_,reflected_failure_density⟩
  rwa [tendsto_nhds_unique hh (reflected_failure_density h)]

theorem reflected_failure_upper {K : ℕ} (hK : 0 < K) (B : ℕ) :
    ∃ δ : ℝ, Tendsto (frequency fun n => Odd n ∧ ¬reflectedRun n K B) atTop (𝓝 δ) ∧
      δ ≤ 1 / (2*10^1085) := by
  obtain ⟨δ,h,hu⟩ := odd_failure_density_upper
  exact ⟨δ,reflected_run_density h hK B,hu⟩

#print axioms Erdos11.reflected_run_density
#print axioms Erdos11.reflected_failure_density
#print axioms Erdos11.reflected_failure_iff
#print axioms Erdos11.reflected_failure_upper

end Erdos11
end

@[expose] public section

open Filter Finset Topology
open scoped Classical
namespace Erdos11

def finiteBlock (n : ℕ) : Prop := ∃ d, 0 < d ∧ oneBlocked n d

theorem finiteBlock_double (n : ℕ) : finiteBlock (2*n) ↔ finiteBlock n :=
  exists_congr fun _ => and_congr_right fun hd => oneBlocked.double hd

theorem finiteBlock_nonfour_iff {n : ℕ} (hn : ¬4 ∣ n) :
    finiteBlock n ↔ ProgressionAt (fun m => ¬One m) n :=
  exists_congr fun _ => and_congr_right fun hd => one_blocked_iff hd hn

theorem odd_finiteBlock_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ)) :
    Tendsto (frequency fun n => Odd n ∧ finiteBlock n) atTop (𝓝 δ) := by
  have hu := sparse_nonperiodic (fun j : ℕ => 2^j)
  simp only [← no_one_iff] at hu
  refine thin_equiv h hu ?_ ?_
  · rintro n ⟨ho,hn⟩
    by_cases ht : finiteBlock n
    · exact .inl ⟨ho,ht⟩
    refine .inr ⟨ho,hn,?_⟩
    rintro ⟨d,hd,hp⟩
    have := Nat.odd_iff.mp ho
    exact ht ⟨d,hd,(one_blocked_iff hd (by omega : ¬4 ∣ n)).mpr fun t => (hp t).2⟩
  rintro n ⟨ho,d,hd,hp⟩
  have := Nat.odd_iff.mp ho
  exact .inl ⟨ho,by simpa using (one_blocked_iff hd (by omega : ¬4 ∣ n)).mp hp 0⟩

theorem density_from_odd_part {S : ℕ → Prop} {δ : ℝ} (he : ∀ n, S (2*n) ↔ S n)
    (h : Tendsto (frequency fun n => Odd n ∧ S n) atTop (𝓝 δ)) :
    Tendsto (frequency S) atTop (𝓝 (2*δ)) := by
  let m (N : ℕ) := (N+1)/2
  let r (N : ℕ) : ℝ := (m N : ℝ) / N
  let g := frequency fun n => Odd n ∧ S n
  let f := frequency S
  have ht : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with N hN
    unfold m
    omega
  have hh (N : ℕ) (hn : 0 < N) : f N = g N + r N * f (m N) := by
    have hp : (0 : ℝ) < m N := by exact_mod_cast (show 0 < m N by unfold m; omega)
    have hN : (0 : ℝ) < N := by exact_mod_cast hn
    change (countBelow S N : ℝ)/N = (countBelow (fun n => Odd n ∧ S n) N : ℝ)/N +
      (m N:ℝ)/N * ((countBelow S (m N):ℝ)/m N)
    rw [binary_count (fun _ => Iff.rfl) he N,Nat.cast_add]
    change ((countBelow (fun n => Odd n ∧ S n) N : ℝ)+countBelow S (m N))/N = _
    field_simp
  let E (k : ℕ) : ℝ := (3/4)^k * (1+|2*δ|)
  have hE (k : ℕ) : 0 < E k := by unfold E; positivity
  have hbound (k : ℕ) :
      ∀ᶠ N in atTop, 2*δ-E k ≤ f N ∧ f N ≤ 2*δ+E k := by
    induction k with
    | zero =>
      filter_upwards [eventually_gt_atTop 0] with N hn
      have hp : (0 : ℝ) < N := by exact_mod_cast hn
      have h0 : 0 ≤ f N := by unfold f frequency; positivity
      have h1 : f N ≤ 1 := by
        unfold f frequency
        rw [div_le_iff₀ hp,one_mul]
        exact_mod_cast (card_filter_le (range N) S).trans_eq (card_range N)
      simp only [E,pow_zero,one_mul]
      constructor
      · linarith only [h0,le_abs_self (2*δ)]
      · linarith only [h1,neg_le_abs (2*δ)]
    | succ k ih =>
      have hstep : E (k+1) = 3/4*E k := by unfold E; rw [pow_succ]; ring
      have ht' (c : ℝ) : Tendsto (fun N => g N + r N*c) atTop (𝓝 (δ+1/2*c)) :=
        h.add (half_density.mul_const c)
      have hl : 2*δ-E (k+1) < δ + 1/2*(2*δ-E k) := by linarith only [hstep,hE k]
      have hu : δ + 1/2*(2*δ+E k) < 2*δ+E (k+1) := by linarith only [hstep,hE k]
      filter_upwards [eventually_gt_atTop 0,ht.eventually ih,
        (ht' _).eventually_const_lt hl,(ht' _).eventually_lt_const hu] with N hn hi hlo hup
      have hr : 0 ≤ r N := by unfold r; positivity
      rw [hh N hn]
      exact ⟨hlo.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hi.1 hr) _),
        (add_le_add_right (mul_le_mul_of_nonneg_left hi.2 hr) _).trans hup.le⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx : Tendsto E atTop (𝓝 0) := by
    simpa only [E,zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const
        (1+|2*δ|)
  obtain ⟨k,hk⟩ := (hx.eventually_lt_const hε).exists
  filter_upwards [hbound k] with N hN
  change dist (f N) (2*δ) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hk,hN.1,hN.2]

theorem finiteBlock_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ)) :
    Tendsto (frequency finiteBlock) atTop (𝓝 (2*δ)) :=
  density_from_odd_part finiteBlock_double (odd_finiteBlock_density h)

theorem reflected_all_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ))
    {K : ℕ} (hK : 0 < K) (B : ℕ) :
    Tendsto (frequency fun n => ¬reflectedRun n K B) atTop (𝓝 (2*δ)) := by
  refine thin_equiv (finiteBlock_density h) (reflected_sparse K B) ?_ ?_
  · rintro n ⟨d,hd,hn⟩
    left
    rintro ⟨_,_,_,_,hs⟩
    exact hn.no_reflection hd _ (hs 0 hK)
  intro n hn
  exact or_iff_not_imp_left.mpr fun h => ⟨fun d hd hh => h ⟨d,hd,hh⟩,hn⟩

theorem reflected_all_upper {K : ℕ} (hK : 0 < K) (B : ℕ) :
    ∃ δ : ℝ, Tendsto (frequency fun n => ¬reflectedRun n K B) atTop (𝓝 δ) ∧
      δ ≤ 1 / 10^1085 := by
  obtain ⟨δ,h,hu⟩ := odd_failure_density_upper
  refine ⟨_,reflected_all_density h hK B,?_⟩
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by generalize (10:ℝ)^1085 = x; ring)

#print axioms Erdos11.density_from_odd_part
#print axioms Erdos11.finiteBlock_density
#print axioms Erdos11.reflected_all_density
#print axioms Erdos11.reflected_all_upper
end Erdos11
end

@[expose] public section

open Filter Finset Topology
open scoped Classical
namespace Erdos11

variable {d n K B : ℕ}

theorem powerRun.double (hn : Odd n) (h : powerRun n K B) : powerRun (2*n) K B := by
  obtain ⟨a,L,ha,hL,hs⟩ := h
  refine ⟨a+1,L,by omega,hL,fun i hi => ?_⟩
  obtain ⟨k,hk,he⟩ := hs i hi
  have ho : Odd k := by
    have hv : 2 ∣ 2^(a+i*L) := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff] at hn ⊢
    omega
  refine ⟨2*k,(Nat.squarefree_mul ho.coprime_two_left).mpr ⟨Nat.squarefree_two,hk⟩,?_⟩
  rw [show a+1+i*L = a+i*L+1 by omega,pow_succ',he,mul_add]

private theorem odd_run_class (hd : 0 < d) (hn : Odd n) (hf : ¬oneBlocked n d) (K B : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => Odd (n+d*i) ∧ powerRun (n+d*i) K B) N := by
  apply (local_power_run K B).positive_on_progression hd
  have h := mt oneBlocked.double_step.mp hf
  have hodd := Nat.odd_iff.mp hn
  rw [one_blocked_iff (by positivity : 0 < 2*d) (by omega : ¬4 ∣ n)] at h
  push Not at h
  obtain ⟨t,ht⟩ := h
  have ho := hn.add_even ((even_two.mul_right d).mul_right t)
  refine ⟨2*t,?_⟩
  rw [show n+d*(2*t) = n+2*d*t by ring]
  exact ⟨ho,ho,ht⟩

private theorem nonfour_run_class (hd : 0 < d) (hn : ¬4 ∣ n) (hf : ¬oneBlocked n d) (K B : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => ¬4 ∣ n+2*d*i ∧ powerRun (n+2*d*i) K B) N := by
  by_cases ho : Odd n
  · obtain ⟨c,hc,h⟩ := odd_run_class (by positivity : 0 < 2*d) ho
      (mt oneBlocked.double_step.mp hf) K B
    refine ⟨c,hc,h.mono fun N hN => hN.trans (Nat.mul_le_mul_left c (card_le_card ?_))⟩
    intro i hi
    obtain ⟨hr,hodd,hs⟩ := entries_mem.mp hi
    exact entries_mem.mpr ⟨hr,by have := Nat.odd_iff.mp hodd; omega,hs⟩
  rw [Nat.odd_iff] at ho
  have hm : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  have hn2 : 2*(n/2) = n := by omega
  have hf' : ¬oneBlocked (n/2) d := by rwa [← oneBlocked.double hd,hn2]
  obtain ⟨c,hc,h⟩ := odd_run_class hd hm hf' K B
  refine ⟨c,hc,h.mono fun N hN => hN.trans (Nat.mul_le_mul_left c (card_le_card ?_))⟩
  intro i hi
  obtain ⟨hr,ho,hs⟩ := entries_mem.mp hi
  have hh := powerRun.double ho hs
  rw [mul_add,hn2,← mul_assoc] at hh
  refine entries_mem.mpr ⟨hr,?_,hh⟩
  have heq : 2*(n/2+d*i) = n+2*d*i := by rw [mul_add,hn2,← mul_assoc]
  rw [← heq]
  rw [Nat.odd_iff] at ho
  omega

theorem Sparse.affine {S : ℕ → Prop} (h : Sparse S) (n : ℕ) (hd : 0 < d) :
    Sparse (fun i => S (n+d*i)) := by
  intro k
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h ((n+d)*k))
  filter_upwards [eventually_gt_atTop B] with N hN
  have hnd : 0 < n+d := by omega
  have hh : countBelow (fun i => S (n+d*i)) N ≤ countBelow S ((n+d)*N) := by
    refine card_le_card_of_injOn (fun i => n+d*i) ?_ ?_
    · intro i hi
      obtain ⟨hr,hs⟩ := entries_mem.mp hi
      refine entries_mem.mpr ⟨?_,hs⟩
      rw [add_mul]
      exact Nat.add_lt_add_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.mul_lt_mul_of_pos_left hr hd)
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  have ht := (Nat.mul_le_mul_left ((n+d)*k) hh).trans (hB _
    (hN.le.trans (Nat.le_mul_of_pos_left _ hnd)))
  rw [mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left ht hnd

private theorem positive_diff {S T U : ℕ → Prop} (h : ∀ i, S i → T i ∨ U i)
    (hu : Sparse U) (hs : ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, N ≤ c*countBelow S N) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, N ≤ c*countBelow T N := by
  obtain ⟨c,hc,hh⟩ := hs
  refine ⟨2*c,by positivity,?_⟩
  filter_upwards [hh,hu (2*c)] with N hN hb
  have hh' := count_cover h N
  have hmul := hN.trans (Nat.mul_le_mul_left c hh')
  linarith only [hb,hmul]

def jointBinaryRuns (n K B : ℕ) : Prop := ¬4 ∣ n ∧ powerRun n K B ∧ reflectedRun n K B

theorem joint_binary_density_iff (hd : 0 < d) (hn : ¬4 ∣ n) :
    (∃ t, One (n+d*t)) ↔
    ∀ K B : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => jointBinaryRuns (n+2*d*i) K B) N := by
  constructor
  · rintro ⟨t,ht⟩ K B
    have hf : ¬oneBlocked n d := fun h => (one_blocked_iff hd hn).mp h t ht
    have hk := nonfour_run_class hd hn hf (K+1) B
    refine positive_diff ?_ ((reflected_sparse K B).affine n (by positivity : 0 < 2*d)) hk
    rintro i ⟨h4,a,L,ha,hL,hs⟩
    by_cases hr : reflectedRun (n+2*d*i) K B
    · exact .inl ⟨h4,⟨a,L,ha,hL,fun j hj => hs j (by omega)⟩,hr⟩
    refine .inr ⟨fun q hq hb => ?_,hr⟩
    obtain ⟨k,hsq,he⟩ := hs 0 (Nat.succ_pos _)
    exact (one_blocked_iff hq h4).mp hb 0 ⟨k,a,hsq,by simpa using he⟩
  intro h
  obtain ⟨_,_,hh⟩ := h 1 0
  obtain ⟨N,hN,hpos⟩ := (hh.and (eventually_gt_atTop 0)).exists
  have hc : 0 < countBelow (fun i => jointBinaryRuns (n+2*d*i) 1 0) N :=
    Nat.pos_of_mul_pos_left (hpos.trans_le hN)
  obtain ⟨i,hi⟩ := card_pos.mp hc
  obtain ⟨_,_,⟨a,_,_,_,hs⟩,_⟩ := entries_mem.mp hi
  obtain ⟨k,hk,he⟩ := hs 0 (by decide)
  refine ⟨2*i,k,a,hk,?_⟩
  rw [show n+d*(2*i) = n+2*d*i by ring]
  simpa using he

#print axioms Erdos11.joint_binary_density_iff
end Erdos11
end

@[expose] public section
open Filter
namespace Erdos11

theorem joint_binary_density_step {k q n : ℕ} (hq : 0 < q) (hb : q ≤ 10^2490)
    (hn : ¬4 ∣ n) (K B : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => jointBinaryRuns (n+2*(2^k*q)*i) K B) N := by
  have hd : 0 < 2^k*q := by positivity
  suffices h : ∃ t, One (n+2^k*q*t) from (joint_binary_density_iff hd hn).mp h K B
  by_contra! hf
  have h := oneBlocked.odd_step.mp ((one_blocked_iff hd hn).mpr hf)
  by_cases ho : Odd n
  · exact hb.not_gt (one_step_fiber hq ho ((one_blocked_iff hq hn).mp h))
  rw [Nat.odd_iff] at ho
  have hm : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  have he : oneBlocked (n/2) q := (oneBlocked.double hq).mp (by rwa [show 2*(n/2) = n by omega])
  exact hb.not_gt (one_step_fiber hq hm ((one_blocked_iff hq
    (by omega : ¬4 ∣ n/2)).mp he))

#print axioms Erdos11.joint_binary_density_step
end Erdos11
end

@[expose] public section

open Filter Finset Topology
open scoped Classical
namespace Erdos11

theorem local_nonfour_run (K B : ℕ) :
    LocalPatterns K (fun n => ¬4 ∣ n ∧ One n) (fun n => powerRun n K B) := by
  rintro n ⟨hn,k,e,hk,he⟩ P hp
  let Q := P.filter Odd
  have hq : OddPrimes Q := fun _ ph =>
    ⟨hp _ (mem_filter.mp ph).1,(mem_filter.mp ph).2⟩
  have hd : 0 < coverPeriod Q := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p ph => (squareOrder_pos (hq p ph).1 (hq p ph).2).ne')
  let L := (B+2)*coverPeriod Q
  let a := e+L
  have hl : B+2 ≤ L := Nat.le_mul_of_pos_right _ hd
  have ha : B+2 ≤ a := hl.trans (Nat.le_add_left ..)
  let f (i : ℕ) := 2^(a+i*L)
  refine ⟨(range K).image f,card_image_le.trans (card_range K).le,?_,?_⟩
  · intro s hs p ph hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    by_cases h : p = 2
    · subst p
      exact hn ((hm.dvd_iff (dvd_refl _)).mp (pow_dvd_pow 2 (by omega : 2 ≤ a+i*L)))
    have ho := (hp p ph).odd_of_ne_two h
    have ht : squareOrder p ∣ L :=
      (dvd_lcm (s := Q) (f := squareOrder) (mem_filter.mpr ⟨ph,ho⟩)).trans (dvd_mul_left ..)
    have hu : 2^e ≡ f i [MOD p^2] := by
      apply (pow_two_modEq_iff (hp p ph) ho _ _).mpr
      unfold a
      rw [add_assoc,Nat.left_modEq_add_iff]
      exact dvd_add ht (ht.trans (dvd_mul_left ..))
    have hh := hu.trans hm
    rw [he,Nat.right_modEq_add_iff,sq] at hh
    exact Nat.squarefree_iff_prime_squarefree.mp hk p (hp p ph) hh
  intro m hh
  exact ⟨a,L,by omega,by omega,fun i hi => hh _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)⟩

theorem joint_binary_failure_density {δ : ℝ}
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 δ))
    {K : ℕ} (hK : 0 < K) (B : ℕ) :
    Tendsto (frequency fun n => ¬4 ∣ n ∧ ¬jointBinaryRuns n K B) atTop (𝓝 (3*δ/2)) := by
  have hr : Tendsto (frequency fun n => ¬4 ∣ n ∧ ¬powerRun n K B) atTop (𝓝 (3*δ/2)) := by
    refine thin_equiv (nonfour_failure_density h) (local_nonfour_run K B).sparse ?_ ?_
    · rintro n ⟨hn,hf⟩
      left
      refine ⟨hn,?_⟩
      rintro ⟨a,L,_,_,hs⟩
      obtain ⟨k,hk,he⟩ := hs 0 hK
      exact hf ⟨k,_,hk,he⟩
    · rintro n ⟨hn,hf⟩
      by_cases ho : One n
      · exact .inr ⟨⟨hn,ho⟩,hf⟩
      exact .inl ⟨hn,ho⟩
  refine thin_equiv hr (reflected_sparse K B) ?_ ?_
  · rintro n ⟨hn,hf⟩
    exact .inl ⟨hn,fun hs => hf hs.2.1⟩
  rintro n ⟨hn,hf⟩
  by_cases hs : powerRun n K B
  · refine .inr ⟨fun d hd hb => ?_,fun hh => hf ⟨hn,hs,hh⟩⟩
    obtain ⟨a,L,_,_,hu⟩ := hs
    obtain ⟨k,hk,he⟩ := hu 0 hK
    exact (one_blocked_iff hd hn).mp hb 0 ⟨k,a,hk,by simpa using he⟩
  exact .inl ⟨hn,hs⟩

theorem joint_binary_failure_upper {K : ℕ} (hK : 0 < K) (B : ℕ) :
    ∃ δ : ℝ, Tendsto (frequency fun n => ¬4 ∣ n ∧ ¬jointBinaryRuns n K B) atTop (𝓝 δ) ∧
      δ ≤ 3 / (4*10^1085) := by
  obtain ⟨δ,h,_⟩ := odd_failure_density_upper
  obtain ⟨x,hx,hu⟩ := nonfour_failure_density_upper
  rw [tendsto_nhds_unique hx (nonfour_failure_density h)] at hu
  exact ⟨_,joint_binary_failure_density h hK B,hu⟩

#print axioms Erdos11.local_nonfour_run
#print axioms Erdos11.joint_binary_failure_density
#print axioms Erdos11.joint_binary_failure_upper

end Erdos11
end

#print axioms Erdos11.one_blocked_iff
#print axioms Erdos11.oneBlocked.double
#print axioms Erdos11.oneBlocked.double_step
#print axioms Erdos11.double_progression_at_iff
#print axioms Erdos11.oneBlocked.odd_step
#print axioms Erdos11.oneBlocked.of_modEq
#print axioms Erdos11.reflected_one_iff
#print axioms Erdos11.oneBlocked.scale
#print axioms Erdos11.oneBlocked.no_reflection
#print axioms Erdos11.finiteBlock_double
#print axioms Erdos11.finiteBlock_nonfour_iff
#print axioms Erdos11.odd_finiteBlock_density
#print axioms Erdos11.powerRun.double
#print axioms Erdos11.Sparse.affine
