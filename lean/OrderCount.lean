module

public import SmallOrders
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# How large would an entire progression of exceptions have to be?

This file counts distinct Wieferich primes required by a finite cover and
bounds the step in a progression consisting entirely of odd exceptions.
It gives no bound on individual exceptions.
-/

@[expose] public section

namespace Erdos11
open Finset

/-- Check a block of length 2^j, skipping multiples of the first six primes.
We will already know that every prime under consideration is at least 365. -/
private def smallCheck (a : ℕ) : ℕ → Bool
  | 0 => a == 1093 || a == 3511 || (Nat.gcd a 30030 != 1) || (2^(a-1) % (a^2) != 1)
  | j+1 => smallCheck a j && smallCheck (a + 2^j) j

private theorem smallCheck_sound (a j : ℕ) (hc : smallCheck a j = true)
    (p : ℕ) (lo : a ≤ p) (hi : p < a + 2^j) (hw : Wieferich p)
    (hcop : Nat.gcd p 30030 = 1) : p = 1093 ∨ p = 3511 := by
  induction j generalizing a with
  | zero =>
    have he : p = a := by simp only [pow_zero] at hi; omega
    subst a
    have pp : 1 < p^2 := one_lt_pow₀ hw.1.one_lt (by decide)
    have he' : 2^(p-1) % (p^2) = 1 := by
      exact (show 2^(p-1) % (p^2) = 1 % (p^2) from hw.2.2).trans (Nat.mod_eq_of_lt pp)
    simpa [smallCheck, hcop, he'] using hc
  | succ j ih =>
    rw [smallCheck, Bool.and_eq_true] at hc
    rw [pow_succ] at hi
    by_cases hl : p < a + 2^j
    · exact ih a hc.1 lo hl
    · exact ih (a + 2^j) hc.2 (by omega) (by omega)

private theorem new_size_aux (hc : smallCheck 365 17 = true) {p : ℕ}
    (hw : Wieferich p) (h1 : p ≠ 1093) (h2 : p ≠ 3511) : 100000 < p := by
  have hcop := hw.1.coprime_iff_not_dvd.mpr ((wieferich_iff hw.1 hw.2.1).mp hw)
  have hdiv := hcop.symm.dvd_of_dvd_mul_left (squareOrder_dvd hw.1 hw.2.1)
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hw.1.one_lt) hdiv
  have hlo := wieferich_order_lower hw
  have hq : Nat.gcd p 30030 = 1 := by
    apply hw.1.coprime_iff_not_dvd.mpr
    intro hd
    have hc' : 30030 = 2*3*5*7*11*13 := by decide
    rw [hc'] at hd
    simp only [hw.1.dvd_mul] at hd
    rcases hd with ((((hd|hd)|hd)|hd)|hd)|hd
    all_goals have := Nat.le_of_dvd (by decide) hd; omega
  by_contra! hn
  exact (smallCheck_sound 365 17 hc p (by omega) (by norm_num; omega) hw hq).elim h1 h2

theorem count_weight (W : Finset ℕ) (hw : ∀ p ∈ W, Wieferich p) :
    (∑ p ∈ W, 1 / (squareOrder p : ℚ)) ≤ (W.card : ℚ) * (1/364) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p h
  have h1 : 364 ≤ squareOrder p := wieferich_order_lower (hw p h)
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1)

/-- Counting all Wieferich primes in a finite one-power cover. -/
theorem cover_many_wieferich {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (he : ExponentCover P c) :
    ∃ W ⊆ P, 243 ≤ W.card ∧ ∀ p ∈ W, Wieferich p := by
  classical
  let W := P.filter Wieferich
  have hw : ∀ p ∈ W, Wieferich p := fun _ h => (mem_filter.mp h).2
  have hc := lt_of_lt_of_le (mass_needed_for_cover hp he) (count_weight W hw)
  refine ⟨W, filter_subset _ _, ?_, hw⟩
  by_contra! h
  have hi : (W.card : ℚ) ≤ 242 := by exact_mod_cast (by omega : W.card ≤ 242)
  linarith

theorem weight_erase (W : Finset ℕ) (q : ℕ) :
    (∑ p ∈ W, 1 / (squareOrder p : ℚ)) ≤
      (∑ p ∈ W.erase q, 1 / (squareOrder p : ℚ)) + 1 / (squareOrder q : ℚ) := by
  by_cases h : q ∈ W
  · exact (sum_erase_add _ (fun p => 1 / (squareOrder p : ℚ)) h).symm.le
  · rw [erase_eq_of_notMem h]
    exact le_add_of_nonneg_right (by positivity)

private theorem cover_further_aux (hc : smallCheck 365 17 = true) {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (he : ExponentCover P c) :
    ∃ W ⊆ P, 242 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  classical
  let W := P.filter Wieferich
  let T := (W.erase 1093).erase 3511
  have sub : T ⊆ P := fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1
  have hw (p : ℕ) (h : p ∈ T) : Wieferich p ∧ 100000 < p := by
    obtain ⟨h2, h'⟩ := mem_erase.mp h
    obtain ⟨h1, h''⟩ := mem_erase.mp h'
    have hw' : Wieferich p := (mem_filter.mp h'').2
    exact ⟨hw', new_size_aux hc hw' h1 h2⟩
  refine ⟨T, sub, ?_, hw⟩
  have h0 := lt_of_lt_of_le (mass_needed_for_cover hp he) (weight_erase W 1093)
  have h1 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h0
  rw [known_square_orders.2] at h1
  have h2 := count_weight T (fun p h => (hw p h).1)
  by_contra! h
  have hi : (T.card : ℚ) ≤ 241 := by exact_mod_cast (by omega : T.card ≤ 241)
  dsimp only [T] at hi h2
  norm_num at h0 h1 h2
  linarith


private theorem progression_cover {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t, Avoids (fun i => 2^(i+1)) (a + d*t)) :
    ∃ P, OddPrimes P ∧ (∀ p ∈ P, p^2 ∣ d) ∧ ∃ c, ExponentCover P c := by
  classical
  have hh := (avoids_progression_iff _ a hd).mp h
  let P := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d)
  have hp : OddPrimes P := fun _ h =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  let c := fun p : ℕ =>
    if h : ∃ j : ℕ, 2^(j+1) ≡ a [MOD p^2] then h.choose else 0
  refine ⟨P, hp, (fun _ h => (mem_filter.mp h).2.2), c, ?_⟩
  intro i
  obtain ⟨p, hprime, hdiv, hm⟩ := hh i
  have ho : Odd p := by
    apply hprime.odd_of_ne_two
    rintro rfl
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
      ((hm.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp (dvd_pow_self 2 (Nat.succ_ne_zero i)))
  have hm' : p ∈ P := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv,
      hd.ne'⟩, ho, hdiv⟩
  have hex : ∃ j : ℕ, 2^(j+1) ≡ a [MOD p^2] := ⟨i, hm⟩
  have hch : 2^(c p+1) ≡ a [MOD p^2] := by
    dsimp [c]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨p, hm', ?_⟩
  exact Nat.ModEq.add_right_cancel' 1 ((pow_two_modEq_iff hprime ho _ _).mp (hm.trans hch.symm))

theorem prime_sq_product {d : ℕ} (W : Finset ℕ) (hp : ∀ p ∈ W, p.Prime)
    (hd : ∀ p ∈ W, p^2 ∣ d) : (∏ p ∈ W, p^2) ∣ d := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert p W hn ih =>
    rw [prod_insert hn]
    have hp' := hp p (mem_insert_self _ _)
    have hw (q : ℕ) (h : q ∈ W) := hp q (mem_insert_of_mem h)
    have cop : Nat.Coprime (p^2) (∏ q ∈ W, q^2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q h
      exact Nat.coprime_pow_primes _ _ hp' (hw q h) (fun e => hn (e.symm ▸ h))
    exact cop.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih hw fun q h => hd q (mem_insert_of_mem h))

private theorem large_step_aux (hc : smallCheck 365 17 = true)
    {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t, Avoids (fun i => 2^(i+1)) (a + d*t)) : 10^2420 < d := by
  obtain ⟨P, hp, hdiv, c, he⟩ := progression_cover hd ha h
  obtain ⟨W, sub, hw, hb⟩ := cover_further_aux hc hp he
  have hp' : ∀ p ∈ W, p.Prime := fun p ph => (hp p (sub ph)).1
  have hd' : ∀ p ∈ W, p^2 ∣ d := fun p ph => hdiv p (sub ph)
  calc
    _ < ((100001:ℕ)^2)^242 := by decide +kernel
    _ ≤ ((100001:ℕ)^2)^W.card := Nat.pow_le_pow_right (by decide) hw
    _ = ∏ _p ∈ W, (100001:ℕ)^2 := (prod_const _).symm
    _ ≤ ∏ p ∈ W, p^2 := by
      apply prod_le_prod
      intro p ph
      exact Nat.pow_le_pow_left (hb _ ph).2 _
    _ ≤ d := Nat.le_of_dvd hd (prime_sq_product W hp' hd')


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem smallCheck_ok : smallCheck 365 17 = true := by
  decide +kernel

theorem wieferich_gt {p : ℕ} (hw : Wieferich p) (h1 : p ≠ 1093) (h2 : p ≠ 3511) :
    100000 < p := new_size_aux smallCheck_ok hw h1 h2

/-- Finite one-power covers require at least 242 further Wieferich primes. -/
theorem cover_further_wieferich {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (he : ExponentCover P c) :
    ∃ W ⊆ P, 242 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p :=
  cover_further_aux smallCheck_ok hp he

theorem two_power_cover_further {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (he : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ W ⊆ P, 242 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  obtain ⟨_, hh⟩ := exponent_cover_of_two_cover hp he
  exact cover_further_wieferich hp hh

/-- Every term of the progression fails. No restriction on the exponent. -/
theorem one_step_gt
    {a d : ℕ} (hd : 0 < d) (ha : Odd a) (h : ∀ t : ℕ, ¬ One (a + d*t)) :
    10^2420 < d := by
  apply large_step_aux smallCheck_ok hd ha
  exact fun t i k hk he => h t ⟨k, i+1, hk, he⟩

theorem two_step_gt
    {a d : ℕ} (hd : 0 < d) (ha : Odd a) (h : ∀ t : ℕ, ¬ Two (a + d*t)) :
    10^2420 < d := by
  apply large_step_aux smallCheck_ok hd ha
  intro t i k hk he
  apply h t
  refine ⟨k, i, i, hk, ?_⟩
  dsimp only at he
  rw [he, pow_succ, mul_two, add_assoc]

#print axioms count_weight
#print axioms weight_erase
#print axioms prime_sq_product
#print axioms wieferich_gt
#print axioms cover_many_wieferich
#print axioms cover_further_wieferich
#print axioms two_power_cover_further
#print axioms one_step_gt
#print axioms two_step_gt

end Erdos11
