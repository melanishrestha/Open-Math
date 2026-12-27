import Flex

open Erdos11 Finset
namespace FlexCheck

variable (P W : Finset ℕ) (r c : ℕ → ℕ) (a d s i j q : ℕ)

abbrev oddPrimes (S : Finset ℕ) := ∀ p ∈ S, p.Prime ∧ Odd p
abbrev wf (p : ℕ) := p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]
noncomputable abbrev period (p : ℕ) := orderOf (2 : ZMod (p^2))
abbrev classes (S : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ j : ℕ, ∃ p ∈ S, j ≡ e p [MOD period p]
abbrev pairHits (S : Finset ℕ) (t : ℕ → ℕ) :=
  ∀ i j : ℕ, ∃ p ∈ S, 2^i + 2^j ≡ t p [MOD p^2]
abbrev fails (a d : ℕ) :=
  ∀ t : ℕ, ¬ ∃ m i j : ℕ, Squarefree m ∧ a + d*t = m + 2^i + 2^j
abbrev stepGap (n : ℕ) := if 3 ∣ n ∧ ¬9 ∣ n then 3 else 1
abbrev many (S : Finset ℕ) :=
  ∃ T ⊆ S, 303 ≤ T.card ∧ ∀ p ∈ T, wf p ∧ 100000 < p
open scoped Classical in
noncomputable abbrev mass (S : Finset ℕ) := ∑ p ∈ S.filter wf, 1 / (period p : ℚ)
noncomputable abbrev missing (S : Finset ℕ) (e : ℕ → ℕ) :=
  let L := S.lcm period
  (((range L \ S.biUnion (fun p => (range L).filter
    fun j => j ≡ e p [MOD period p])).card : ℚ) / (L : ℚ))

-- Pin the public definitions and all the new statements to explicit formulas.
example : oddGap a = stepGap a := rfl
example : squareOrder q = period q := rfl
example : gap P c = missing P c := rfl
theorem mass_eq : wieferichMass P = mass P := by
  classical
  unfold wieferichMass mass
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  rw [mem_filter, mem_filter]
  exact Iff.rfl
example : Two a ↔ ∃ m i j : ℕ, Squarefree m ∧ a = m + 2^i + 2^j := Iff.rfl
example : ¬ (2^i + 2^(i + stepGap a) ≡ a [MOD 9]) := oddGap_avoids_three a i
example (hp : oddPrimes P)
    (h : ∀ j : ℕ, ∃ p ∈ P, 2^(j+s) + 2^(j+s + stepGap (r 3)) ≡ r p [MOD p^2]) :
    ∃ e, classes (P.erase 3) e := diagonal_erase_three (r := r) hp s h
example (hp : oddPrimes P) (h : pairHits P r) : ∃ e, classes (P.erase 3) e :=
  two_cover_erase_three (r := r) hp (fun z => h z.1 z.2)
example (hd : 0 < d) (ha : Odd a) (h : fails a d) :
    ∃ S, oddPrimes S ∧ 3 ∉ S ∧ (∀ p ∈ S, p^2 ∣ d) ∧ ∃ e, classes S e :=
  two_progression_erase_three hd ha h
example (hp : oddPrimes P) (hne : 3 ∉ P) :
    2501 / 3000 - mass P < missing P c := by
  rw [← mass_eq]
  exact gap_without_three hp hne c
example (hp : oddPrimes P) (hne : 3 ∉ P) (h : classes P c) :
    2501 / 3000 < mass P := by
  rw [← mass_eq]
  exact mass_without_three hp hne h
example (hp : oddPrimes P) (hne : 3 ∉ P) (h : classes P c) : many P :=
  cover_without_three_further hp hne h
example (hp : oddPrimes P) (h : pairHits P r) : many P :=
  two_cover_three_hundred_three (r := r) hp (fun z => h z.1 z.2)
example (hd : 0 < d) (ha : Odd a) (h : fails a d) : 10^3030 < d :=
  two_step_three_thousand hd ha h

-- Also pin the newly exposed helper declarations.
example (hp : oddPrimes P) : 1 - (∑ p ∈ P, 1 / (period p : ℚ)) ≤ missing P c :=
  missing_weight P c hp
example (hp : oddPrimes P) (hn : ∀ p ∈ P, ¬ wf p) :
    (∑ p ∈ P, 1 / (period p : ℚ)) < 333 / 1000 := ordinary_mass hp hn
example (hw : ∀ p ∈ W, wf p) :
    (∑ p ∈ W, 1 / (period p : ℚ)) ≤ (W.card : ℚ) * (1/364) := count_weight W hw
example : (∑ p ∈ W, 1 / (period p : ℚ)) ≤
    (∑ p ∈ W.erase q, 1 / (period p : ℚ)) + 1 / (period q : ℚ) := weight_erase W q
example (hp : ∀ p ∈ W, p.Prime) (hd : ∀ p ∈ W, p^2 ∣ d) : (∏ p ∈ W, p^2) ∣ d :=
  prime_sq_product W hp hd

-- Positive exponents, distinct powers, optional absence of 3, full periods.
example (hp : oddPrimes P) (h : ∀ i j : ℕ, 0 < i → i < j →
    ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) : ∃ e, classes (P.erase 3) e := by
  apply diagonal_erase_three (r := r) hp 1
  intro n
  exact h (n+1) _ (by omega) (by unfold oddGap; split <;> omega)
example (hp : oddPrimes P) (h : ∀ i j : ℕ, 1 ≤ i → i ≤ P.lcm period →
    1 ≤ j → j ≤ P.lcm period → ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) :
    ∃ e, classes (P.erase 3) e :=
  two_cover_erase_three hp ((two_cover_iff_period hp r).mpr h)
example (hp : oddPrimes P) (hn : 3 ∉ P) (h : pairHits P r) : ∃ e, classes P e := by
  have hh := two_cover_erase_three (r := r) hp (fun z => h z.1 z.2)
  rwa [erase_eq_of_notMem hn] at hh
example (hp : oddPrimes P) (h : pairHits P r) :
    ∃ t : ℕ → ℕ, ∀ i : ℕ, ∃ p ∈ P.erase 3, 2^i ≡ t p [MOD p^2] :=
  (square_cover_iff_exponent_cover (P := P.erase 3)
    (fun p hm => hp p (mem_erase.mp hm).2)).mpr
      (two_cover_erase_three (r := r) hp (fun z => h z.1 z.2))

-- Directly extract the large square divisor and an unconditional contrapositive.
theorem many_factor (hd : 0 < d) (ha : Odd a) (h : fails a d) :
    ∃ T : Finset ℕ, 303 ≤ T.card ∧ (∀ p ∈ T, wf p ∧ 100000 < p) ∧ (∏ p ∈ T, p^2) ∣ d := by
  obtain ⟨S,hp,hn,hdv,e,hc⟩ := two_progression_erase_three hd ha h
  obtain ⟨T,hs,hc',hw⟩ := cover_without_three_further hp hn hc
  exact ⟨T, hc', hw, prime_sq_product T (fun p h => (hp p (hs h)).1)
    (fun p h => hdv p (hs h))⟩
example (hd : 0 < d) (hle : d ≤ 10^3030) (ha : Odd a) :
    ∃ t m i j : ℕ, Squarefree m ∧ a + d*t = m + 2^i + 2^j := by
  by_contra h
  exact (not_lt_of_ge hle) (two_step_three_thousand hd ha (fun t hk => h ⟨t,hk⟩))

-- Independent total count from the stronger mass bound, before erasing known primes.
theorem total_count (hp : oddPrimes P) (h : pairHits P r) :
    ∃ T ⊆ P, 304 ≤ T.card ∧ ∀ p ∈ T, wf p := by
  classical
  obtain ⟨e,hc⟩ := two_cover_erase_three (r := r) hp (fun z => h z.1 z.2)
  have hw := mass_without_three (fun p hm => hp p (mem_erase.mp hm).2) (notMem_erase _ _) hc
  let T := (P.erase 3).filter Wieferich
  have ht : ∀ p ∈ T, Wieferich p := fun _ h => (mem_filter.mp h).2
  have hb : 2501 / 3000 < (T.card : ℚ) * (1/364) := lt_of_lt_of_le hw (count_weight T ht)
  refine ⟨T, fun _ h => (mem_erase.mp (mem_filter.mp h).1).2, ?_, ht⟩
  by_contra! hh
  have hi : (T.card : ℚ) ≤ 303 := by exact_mod_cast (by omega : T.card ≤ 303)
  linarith

-- Zero, noncanonical targets, and both known orders.
example : (List.range 9).map oddGap = [1,1,1,3,1,1,3,1,1] := by decide
example : oddGap 0 = 1 ∧ oddGap 9 = 1 ∧ oddGap 12 = 3 ∧ oddGap 18 = 1 := by decide
example : gap ∅ c = 1 := by simp [gap, missed, coverPeriod]
example : ¬ pairHits {3} r := by
  intro h
  obtain ⟨p, hp, hm⟩ := h 0 (0 + oddGap (r 3))
  rw [mem_singleton.mp hp] at hm
  exact oddGap_avoids_three (r 3) 0 hm
example : period 1093 = 364 ∧ period 3511 = 1755 := known_square_orders
example : (1 : ℚ) - 333/1000 + 1/6 = 2501/3000 := by norm_num
example : (2501 : ℚ)/3000 - 1/364 - 1/1755 - 302/364 = 1669/2457000 := by norm_num
example : (2501 : ℚ)/3000 < 1/364 + 1/1755 + 303/364 := by norm_num
example : (10 : ℕ)^3030 = 100000^(2*303) ∧ 100000^(2*303) < 100001^(2*303) := by
  decide +kernel
-- Cancellation fails if the multiplying factor shares a prime with the modulus.
example : 9 * 2^0 ≡ 9 * 2^1 [MOD 9] ∧ ¬ (2^0 ≡ 2^1 [MOD 9]) := by decide
-- An unshifted probe can be odd and match an odd target at 2.
example : (2^0 + 2^1) ≡ 3 [MOD 4] ∧ ¬ (2^1 + 2^2 ≡ 3 [MOD 4]) := by decide

#print axioms Erdos11.oddGap_avoids_three
#print axioms Erdos11.diagonal_erase_three
#print axioms Erdos11.two_cover_erase_three
#print axioms Erdos11.two_progression_erase_three
#print axioms Erdos11.gap_without_three
#print axioms Erdos11.mass_without_three
#print axioms Erdos11.cover_without_three_further
#print axioms Erdos11.two_cover_three_hundred_three
#print axioms Erdos11.two_step_three_thousand
#print axioms Erdos11.missing_weight
#print axioms Erdos11.ordinary_mass
#print axioms Erdos11.count_weight
#print axioms Erdos11.weight_erase
#print axioms Erdos11.prime_sq_product
#print axioms Erdos11.pow_two_modEq_iff
#print axioms Erdos11.avoids_progression_iff
#print axioms Erdos11.known_square_orders
#print axioms Erdos11.wieferich_order_lower
#print axioms Erdos11.wieferich_gt
#print axioms mass_eq
#print axioms many_factor
#print axioms total_count

end FlexCheck
