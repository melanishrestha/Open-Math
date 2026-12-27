module

public import Flex

/-!
# A bound on the number of large Wieferich primes with a common order

Use 2^33 < 100001^2 to cap the multiplicity of each order. For all
orders at least 390 use 1/390. For smaller orders sum just the excess,
which can only arise between 364 and 389 inclusive.
-/

@[expose] public section

namespace Erdos11
open Finset

private theorem large_fiber_card (S : Finset ℕ) (t : ℕ) (ht : 0 < t)
    (hw : ∀ p ∈ S, Wieferich p ∧ 100000 < p)
    (he : ∀ p ∈ S, squareOrder p = t) : 33 * S.card ≤ t := by
  have h2 : 1 < (2:ℕ)^t := one_lt_pow₀ (by decide) ht.ne'
  have hp : ∀ p ∈ S, p.Prime := fun _ h => (hw _ h).1.1
  have hd : (∏ p ∈ S, p^2) ∣ 2^t - 1 := by
    apply prime_sq_product S hp
    intro p h
    apply (Nat.modEq_iff_dvd' h2.le).mp
    rw [← he p h, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one,
        Nat.cast_pow, Nat.cast_ofNat]
    exact (pow_orderOf_eq_one _).symm
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ S, (2:ℕ)^33 := by rw [pow_mul, prod_const]
    _ ≤ ∏ p ∈ S, p^2 := by
      apply prod_le_prod
      intro p hm
      exact le_trans (by decide : 2^33 ≤ (100001:ℕ)^2) (Nat.pow_le_pow_left (hw p hm).2 _)
    _ ≤ 2^t - 1 := Nat.le_of_dvd (by omega) hd
    _ ≤ _ := Nat.sub_le _ _

/-- A reciprocal weight estimate after excluding both small Wieferich primes. -/
theorem large_fiber_weight (S : Finset ℕ) (hw : ∀ p ∈ S, Wieferich p ∧ 100000 < p) :
    (∑ p ∈ S, 1 / (squareOrder p : ℚ)) ≤ ((S.card : ℚ) + 351/33)/390 := by
  let L := S.filter (fun p => squareOrder p < 390)
  let F := fun p => 390 * (1 / (squareOrder p : ℚ)) - 1
  have hl : ∀ p ∈ L, squareOrder p ∈ Ico 364 390 := by
    intro p h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    exact mem_Ico.mpr ⟨wieferich_order_lower (hw p hm).1, he⟩
  have hs : (∑ p ∈ L, F p) ≤ 351/33 := by
    rw [← sum_fiberwise_of_maps_to (s := L) (t := Ico 364 390) (g := squareOrder) hl]
    calc
      _ ≤ ∑ t ∈ Ico (364:ℕ) 390, (390-(t:ℚ))/33 := by
        apply sum_le_sum
        intro t ht
        obtain ⟨lo,hi⟩ := mem_Ico.mp ht
        let A := L.filter (fun p => squareOrder p = t)
        have he : ∀ p ∈ A, squareOrder p = t := fun _ h => (mem_filter.mp h).2
        have hcard := large_fiber_card A t (by omega)
          (fun p h => hw p (mem_filter.mp (mem_filter.mp h).1).1) he
        have hc : 33 * (A.card : ℚ) ≤ t := by exact_mod_cast hcard
        have hpos : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
        have hmax : (t:ℚ) ≤ 390 := by exact_mod_cast hi.le
        calc
          _ = ∑ _p ∈ A, (390 * (1 / (t:ℚ)) - 1) := by
            apply sum_congr rfl
            intro p h
            dsimp only [F]
            rw [he p h]
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            have h := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hmax)
            field_simp
            linarith
      _ = _ := by
        simp only [div_eq_mul_inv]
        rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico, ← Nat.cast_sum]
        have h : (∑ t ∈ Ico (364:ℕ) 390, t : ℕ) = 9789 := by decide +kernel
        rw [h]
        norm_num
  have hf : (∑ p ∈ S, F p) ≤ 351/33 := by
    rw [← sum_filter_add_sum_filter_not S (fun p => squareOrder p < 390)]
    refine add_le_of_nonpos_right ?_ |>.trans hs
    apply sum_nonpos
    intro p h
    have hi : 390 ≤ (squareOrder p : ℚ) := by
      exact_mod_cast (not_lt.mp (mem_filter.mp h).2)
    dsimp only [F]
    rw [← mul_div_assoc, mul_one, sub_nonpos, div_le_iff₀ (by linarith)]
    linarith
  dsimp only [F] at hf
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hf
  linarith

/-- Recover the original mass after deleting the two known orders. -/
theorem mass_fiber_bound (P : Finset ℕ) :
    ∃ S ⊆ P, (∀ p ∈ S, Wieferich p ∧ 100000 < p) ∧
      wieferichMass P ≤ ((S.card : ℚ) + 351/33)/390 + 1/364 + 1/1755 := by
  classical
  let W := P.filter Wieferich
  let S := (W.erase 1093).erase 3511
  have sub : S ⊆ P := fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1
  have hw (p : ℕ) (h : p ∈ S) : Wieferich p ∧ 100000 < p := by
    obtain ⟨h2, h'⟩ := mem_erase.mp h
    obtain ⟨h1, h''⟩ := mem_erase.mp h'
    have hw' : Wieferich p := (mem_filter.mp h'').2
    exact ⟨hw', wieferich_gt hw' h1 h2⟩
  refine ⟨S,sub,hw,?_⟩
  have h0 := weight_erase W 1093
  have h1 := weight_erase (W.erase 1093) 3511
  have h2 := large_fiber_weight S hw
  rw [known_square_orders.1] at h0
  rw [known_square_orders.2] at h1
  norm_num only [Nat.cast_ofNat] at h0 h1
  unfold wieferichMass
  dsimp only [S,W] at h0 h1 h2 ⊢
  linarith

theorem cover_fiber_count {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (he : ExponentCover P c) :
    ∃ S ⊆ P, 249 ≤ S.card ∧ ∀ p ∈ S, Wieferich p ∧ 100000 < p := by
  obtain ⟨S,hsub,hw,hh⟩ := mass_fiber_bound P
  refine ⟨S,hsub,?_,hw⟩
  have hc := mass_needed_for_cover hp he
  by_contra! h
  have hi : (S.card : ℚ) ≤ 248 := by exact_mod_cast (by omega : S.card ≤ 248)
  linarith

theorem cover_without_three_fiber_count {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hne : 3 ∉ P) (he : ExponentCover P c) :
    ∃ S ⊆ P, 314 ≤ S.card ∧ ∀ p ∈ S, Wieferich p ∧ 100000 < p := by
  obtain ⟨S,hsub,hw,hh⟩ := mass_fiber_bound P
  refine ⟨S,hsub,?_,hw⟩
  have hc := mass_without_three hp hne he
  by_contra! h
  have hi : (S.card : ℚ) ≤ 313 := by exact_mod_cast (by omega : S.card ≤ 313)
  linarith

theorem two_cover_fiber_count {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ S ⊆ P, 314 ≤ S.card ∧ ∀ p ∈ S, Wieferich p ∧ 100000 < p := by
  obtain ⟨_,he⟩ := two_cover_erase_three hp hc
  obtain ⟨S,hS,hh⟩ := cover_without_three_fiber_count
    (fun p hm => hp p (mem_erase.mp hm).2) (notMem_erase _ _) he
  exact ⟨S, fun _ h => (mem_erase.mp (hS h)).2, hh⟩


private theorem fiber_step_aux {d k : ℕ} (hd : 0 < d)
    (S : Finset ℕ) (hc : k ≤ S.card) (hw : ∀ p ∈ S, Wieferich p ∧ 100000 < p)
    (hs : ∀ p ∈ S, p^2 ∣ d) : ((100001:ℕ)^2)^k ≤ d := by
  calc
    _ ≤ ((100001:ℕ)^2)^S.card := Nat.pow_le_pow_right (by decide) hc
    _ = ∏ _p ∈ S, (100001:ℕ)^2 := (prod_const _).symm
    _ ≤ ∏ p ∈ S, p^2 := by
      apply prod_le_prod
      exact fun p h => Nat.pow_le_pow_left (hw _ h).2 _
    _ ≤ d := Nat.le_of_dvd hd (prime_sq_product S (fun p h => (hw p h).1.1) hs)

/-- A positive representative rules out the prime 2 even at exponent zero. -/
theorem one_step_fiber {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ One (a + d*t)) : 10^2490 < d := by
  let P := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d)
  have hp : OddPrimes P := fun _ h =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have hl : 0 < coverPeriod P := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')
  have hh := (avoids_progression_iff (fun i : ℕ => 2^i) a hd).mp
    (fun t i s hs he => h t ⟨s,i,hs,he⟩)
  have hc : SquareCover (fun i : ℕ => 2^i) P (fun _ => a) := by
    intro i
    obtain ⟨p,hprime,hdiv,hm⟩ := hh (i + coverPeriod P)
    have ho : Odd p := by
      apply hprime.odd_of_ne_two
      rintro rfl
      exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
        ((hm.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp (dvd_pow_self 2 (by omega)))
    have hP : p ∈ P := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hprime,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv,
        hd.ne'⟩,ho,hdiv⟩
    have he : i ≡ i + coverPeriod P [MOD coverPeriod P] :=
      Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)
    have ht : squareOrder p ∣ coverPeriod P := dvd_lcm (f := squareOrder) hP
    exact ⟨p,hP,((pow_two_modEq_iff hprime ho _ _).mpr (he.of_dvd ht)).trans hm⟩
  obtain ⟨_,he⟩ := (square_cover_iff_exponent_cover hp).mp ⟨_,hc⟩
  obtain ⟨S,hs,hc',hw⟩ := cover_fiber_count hp he
  exact lt_of_lt_of_le (by decide +kernel : 10^2490 < ((100001:ℕ)^2)^249)
    (fiber_step_aux hd S hc' hw (fun _ h => (mem_filter.mp (hs h)).2.2))

theorem two_step_fiber {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) : 10^3140 < d := by
  obtain ⟨P,hp,hne,hdiv,_,he⟩ := two_progression_erase_three hd ha h
  obtain ⟨S,hs,hc,hw⟩ := cover_without_three_fiber_count hp hne he
  exact lt_of_lt_of_le (by decide +kernel : 10^3140 < ((100001:ℕ)^2)^314)
    (fiber_step_aux hd S hc hw (fun _ h => hdiv _ (hs h)))

#print axioms one_step_fiber
#print axioms two_step_fiber
#print axioms large_fiber_weight
#print axioms mass_fiber_bound
#print axioms cover_fiber_count
#print axioms cover_without_three_fiber_count
#print axioms two_cover_fiber_count

end Erdos11
