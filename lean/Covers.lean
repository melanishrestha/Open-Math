module

public import Erdos11
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import SmallOrders

@[expose] public section

namespace Erdos11
open Finset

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

theorem cover_further_wieferich {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (he : ExponentCover P c) :
    ∃ W ⊆ P, 242 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p :=
  cover_further_aux smallCheck_ok hp he

theorem two_power_cover_further {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (he : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ W ⊆ P, 242 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  obtain ⟨_, hh⟩ := exponent_cover_of_two_cover hp he
  exact cover_further_wieferich hp hh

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
end

@[expose] public section

namespace Erdos11
open Finset

def oddGap (r : ℕ) : ℕ := if 3 ∣ r ∧ ¬9 ∣ r then 3 else 1

private theorem oddGap_cases (r : ℕ) : oddGap r = 1 ∨ oddGap r = 3 := by
  unfold oddGap
  split <;> simp

private theorem three_avoided (r i : ℕ) :
    ¬(1 + 2 ^ oddGap r) * 2 ^ i ≡ r [MOD 3^2] := by
  unfold oddGap
  split
  · intro h
    rename_i h₃
    exact h₃.2 ((h.dvd_iff (dvd_refl 9)).mp (Nat.dvd_mul_right 9 _))
  · intro h
    rename_i h₃
    apply h₃
    refine ⟨(h.dvd_iff (by decide : 3 ∣ 3^2)).mp (Nat.dvd_mul_right 3 _), ?_⟩
    intro h₉
    have hd : 3 * 3 ∣ 3 * 2 ^ i := (h.dvd_iff (dvd_refl 9)).mpr h₉
    have hf := Nat.prime_three.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd)
    exact (by decide : ¬3 ∣ 2) hf

theorem oddGap_avoids_three (r i : ℕ) :
    ¬2^i + 2^(i + oddGap r) ≡ r [MOD 3^2] := by
  rw [pow_add, mul_comm (2^i), ← one_add_mul]
  exact three_avoided r i

private theorem multiplier_unit (r : ℕ) {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    (p^2).Coprime (1 + 2 ^ oddGap r) := by
  obtain he | he := oddGap_cases r
  · rw [he]
    exact Nat.coprime_pow_primes 2 1 hp Nat.prime_three hne
  · rw [he]
    exact Nat.coprime_pow_primes 2 2 hp Nat.prime_three hne

theorem diagonal_erase_three {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P) (s : ℕ)
    (hc : ∀ i : ℕ, ∃ p ∈ P, 2^(i+s) + 2^(i+s + oddGap (r 3)) ≡ r p [MOD p^2]) :
    ∃ c, ExponentCover (P.erase 3) c := by
  classical
  let f (j : ℕ) := (1 + 2^oddGap (r 3)) * 2^(j+s)
  let c (p : ℕ) := if h : ∃ j : ℕ, f j ≡ r p [MOD p^2] then h.choose else 0
  refine ⟨c, fun j => ?_⟩
  obtain ⟨p, hm, h⟩ := hc j
  have hne : p ≠ 3 := by
    rintro rfl
    exact oddGap_avoids_three (r 3) _ h
  rw [pow_add (2:ℕ) (j+s), mul_comm (2^(j+s)), ← one_add_mul] at h
  have hex : ∃ i : ℕ, f i ≡ r p [MOD p^2] := ⟨j, h⟩
  have hch : f (c p) ≡ r p [MOD p^2] := by
    dsimp only [c]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨p, mem_erase.mpr ⟨hne,hm⟩, ?_⟩
  have hh : 2^(j+s) ≡ 2^(c p+s) [MOD p^2] :=
    Nat.ModEq.cancel_left_of_coprime (multiplier_unit (r 3) (hp p hm).1 hne) (h.trans hch.symm)
  exact Nat.ModEq.add_right_cancel' s ((pow_two_modEq_iff (hp p hm).1 (hp p hm).2 _ _).mp hh)

theorem two_cover_erase_three {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ c, ExponentCover (P.erase 3) c :=
  diagonal_erase_three (r := r) hp 0 (fun i => hc (i, i + oddGap (r 3)))

theorem two_progression_erase_three {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) :
    ∃ P, OddPrimes P ∧ 3 ∉ P ∧ (∀ p ∈ P, p^2 ∣ d) ∧ ∃ c, ExponentCover P c := by
  let P := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d)
  let f (i : ℕ) := 2^(i+1) + 2^(i+1 + oddGap a)
  have hp : OddPrimes P := fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2.1⟩
  have hh := (avoids_progression_iff f a hd).mp (fun t i s hs he =>
    h t ⟨s,i+1,i+1 + oddGap a,hs, by simpa only [f,add_assoc] using he⟩)
  refine ⟨P.erase 3, (fun p hm => hp p (mem_erase.mp hm).2), notMem_erase _ _,
    (fun p hm => (mem_filter.mp (mem_erase.mp hm).2).2.2), ?_⟩
  apply diagonal_erase_three (r := fun _ => a) hp 1
  intro i
  obtain ⟨p,hprime,hdiv,hm⟩ := hh i
  have ho : Odd p := by
    apply hprime.odd_of_ne_two
    rintro rfl
    have hev : 2 ∣ f i := dvd_add (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
      ((hm.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp hev)
  exact ⟨p, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv,
      hd.ne'⟩, ho, hdiv⟩, hm⟩

theorem gap_without_three {P : Finset ℕ} (hp : OddPrimes P) (hne : 3 ∉ P) (c : ℕ → ℕ) :
    2501 / 3000 - wieferichMass P < gap P c := by
  classical
  let O := P.filter (fun p => ¬ Wieferich p)
  have no : 3 ∉ O := fun h => hne (mem_filter.mp h).1
  have ho : OddPrimes (insert 3 O) := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨Nat.prime_three, by decide⟩
    exact hp _ (mem_filter.mp h).1
  have hw : ∀ p ∈ insert 3 O, ¬ Wieferich p := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · intro h3
      exact (by decide : ¬(2^(3-1) ≡ 1 [MOD 3^2])) h3.2.2
    exact (mem_filter.mp h).2
  have hs : squareOrder 3 = 6 := by
    have eq : orderOf (2 : ZMod (3^2)) ∣ 6 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      decide
    have hm : ∀ i : ℕ, i < 6 → 0 < i → (2 : ZMod (3^2))^i ≠ 1 := by
      intro i hi h0
      have hi' : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases hi' with rfl|rfl|rfl|rfl|rfl <;> decide
    have hpos : 0 < squareOrder 3 := squareOrder_pos Nat.prime_three (by decide)
    apply le_antisymm (Nat.le_of_dvd (by decide) eq)
    exact le_of_not_gt fun ht => hm (squareOrder 3) ht hpos (pow_orderOf_eq_one _)
  have h := ordinary_mass ho hw
  rw [sum_insert no, hs] at h
  rw [show ((6:ℕ) : ℚ) = (6:ℚ) by norm_num] at h
  apply lt_of_lt_of_le _ (missing_weight P c hp)
  unfold wieferichMass
  rw [← sum_filter_add_sum_filter_not P Wieferich]
  dsimp only [O] at h
  linarith

theorem mass_without_three {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hne : 3 ∉ P) (he : ExponentCover P c) :
    2501 / 3000 < wieferichMass P := by
  have h := gap_without_three hp hne c
  rw [gap_eq_zero_of_cover he] at h
  linarith

theorem cover_without_three_further {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hne : 3 ∉ P) (he : ExponentCover P c) :
    ∃ W ⊆ P, 303 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  classical
  let W := P.filter Wieferich
  let T := (W.erase 1093).erase 3511
  have sub : T ⊆ P := fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1
  have hw (p : ℕ) (h : p ∈ T) : Wieferich p ∧ 100000 < p := by
    obtain ⟨h2, h'⟩ := mem_erase.mp h
    obtain ⟨h1, h''⟩ := mem_erase.mp h'
    have hw' : Wieferich p := (mem_filter.mp h'').2
    exact ⟨hw', wieferich_gt hw' h1 h2⟩
  refine ⟨T, sub, ?_, hw⟩
  have h0 := lt_of_lt_of_le (mass_without_three hp hne he) (weight_erase W 1093)
  have h1 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h0
  rw [known_square_orders.2] at h1
  have h2 := count_weight T (fun p h => (hw p h).1)
  by_contra! h
  have hi : (T.card : ℚ) ≤ 302 := by exact_mod_cast (by omega : T.card ≤ 302)
  dsimp only [T] at hi h2
  norm_num at h0 h1 h2
  linarith

theorem two_cover_three_hundred_three {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ W ⊆ P, 303 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  obtain ⟨_,he⟩ := two_cover_erase_three hp hc
  obtain ⟨W,hW,hh⟩ := cover_without_three_further
    (fun p hm => hp p (mem_erase.mp hm).2) (notMem_erase _ _) he
  exact ⟨W, fun _ h => (mem_erase.mp (hW h)).2, hh⟩

theorem two_step_three_thousand {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) :
    10^3030 < d := by
  obtain ⟨P, hp, hne, hdiv, c, he⟩ := two_progression_erase_three hd ha h
  obtain ⟨W, sub, hw, hb⟩ := cover_without_three_further hp hne he
  have hp' : ∀ p ∈ W, p.Prime := fun p ph => (hp p (sub ph)).1
  have hd' : ∀ p ∈ W, p^2 ∣ d := fun p ph => hdiv p (sub ph)
  calc
    _ < ((100001:ℕ)^2)^303 := by decide +kernel
    _ ≤ ((100001:ℕ)^2)^W.card := Nat.pow_le_pow_right (by decide) hw
    _ = ∏ _p ∈ W, (100001:ℕ)^2 := (prod_const _).symm
    _ ≤ ∏ p ∈ W, p^2 := by
      apply prod_le_prod
      intro p ph
      exact Nat.pow_le_pow_left (hb _ ph).2 _
    _ ≤ d := Nat.le_of_dvd hd (prime_sq_product W hp' hd')

#print axioms gap_without_three
#print axioms mass_without_three
#print axioms cover_without_three_further
#print axioms two_cover_three_hundred_three
#print axioms two_step_three_thousand

#print axioms oddGap_avoids_three
#print axioms diagonal_erase_three
#print axioms two_cover_erase_three
#print axioms two_progression_erase_three

end Erdos11
end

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
end

@[expose] public section

open Finset
namespace Erdos11

def powerSum {k : ℕ} (e : Fin k → ℕ) : ℕ := ∑ i, 2 ^ e i

def tupleCover (k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  SquareCover (@powerSum k) P r

def minimalTupleCover (k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  tupleCover k P r ∧ ∀ p ∈ P, ¬tupleCover k (P.erase p) r

def gapThreshold (B : ℕ) : Prop :=
  ∀ T : ℕ, B < T → ∀ Q : Finset ℕ, OddPrimes Q →
  (∀ q ∈ Q, squareOrder q ≤ T) → ∀ c, 0 < gap Q c → 1 / (T : ℚ) < gap Q c

private theorem period_positive {Q : Finset ℕ} (hp : OddPrimes Q) :
    0 < coverPeriod Q :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun _ h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')

private theorem missed_iff {Q : Finset ℕ} {c : ℕ → ℕ} {i : ℕ} :
    i ∈ missed Q c ↔
      i < coverPeriod Q ∧ ¬∃ q ∈ Q, i ≡ c q [MOD squareOrder q] := by
  rw [missed, mem_sdiff, mem_range]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    rintro ⟨q, hq, he⟩
    exact h (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨mem_range.mpr hi, he⟩⟩)
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    intro hm
    obtain ⟨q, hq, he⟩ := mem_biUnion.mp hm
    exact h ⟨q, hq, (mem_filter.mp he).2⟩

private theorem row_period {Q : Finset ℕ} {c : ℕ → ℕ} {i j : ℕ}
    (he : i ≡ j [MOD coverPeriod Q])
    (h : ∃ q ∈ Q, i ≡ c q [MOD squareOrder q]) :
    ∃ q ∈ Q, j ≡ c q [MOD squareOrder q] := by
  obtain ⟨q, hq, hr⟩ := h
  exact ⟨q, hq, (he.symm.of_dvd (dvd_lcm (f := squareOrder) hq)).trans hr⟩

theorem completes_gap {Q : Finset ℕ} {c : ℕ → ℕ} {p a : ℕ}
    (hp : p.Prime) (ho : Odd p) (hq : OddPrimes Q) (hn : ¬ExponentCover Q c)
    (hc : ∀ j : ℕ, (∃ q ∈ Q, j ≡ c q [MOD squareOrder q]) ∨
      j ≡ a [MOD squareOrder p]) :
    squareOrder p ∣ coverPeriod Q ∧ 0 < gap Q c ∧ gap Q c ≤ 1 / (squareOrder p : ℚ) := by
  have hl := period_positive hq
  unfold ExponentCover at hn
  obtain ⟨j, hj⟩ := not_forall.mp hn
  have he := (hc j).resolve_left hj
  have hj' : j + coverPeriod Q ≡ j [MOD coverPeriod Q] :=
    Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl j)
  have hx := (hc (j + coverPeriod Q)).resolve_left (fun h => hj (row_period hj' h))
  have hd : squareOrder p ∣ coverPeriod Q := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl j) (by simpa only [add_zero] using hx.trans he.symm)
  have hm : j % coverPeriod Q ∈ missed Q c :=
    missed_iff.mpr ⟨Nat.mod_lt _ hl, fun h => hj (row_period (Nat.mod_modEq j _) h)⟩
  have hsub : missed Q c ⊆ hitClass (coverPeriod Q) p a := by
    intro i hi
    obtain ⟨hil, hn⟩ := missed_iff.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hil, (hc i).resolve_left hn⟩
  have hpos : 0 < (coverPeriod Q : ℚ) := by exact_mod_cast hl
  refine ⟨hd, div_pos (by exact_mod_cast card_pos.mpr ⟨_, hm⟩) hpos, ?_⟩
  unfold gap
  rw [div_le_iff₀ hpos, mul_comm]
  exact le_trans (by exact_mod_cast card_le_card hsub)
    (hitClass_bound (squareOrder_pos hp ho) a hd)

private theorem sum_head {k : ℕ} (j : ℕ) (e : Fin k → ℕ) :
    powerSum (Fin.cons j e : Fin (k+1) → ℕ) = 2^j + powerSum e := by
  rw [powerSum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, powerSum]

theorem indispensable_gap {k p : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hm : p ∈ P) (hc : tupleCover (k+1) P r)
    (hn : ¬tupleCover (k+1) (P.erase p) r) :
    ∃ Q ⊆ P.erase p, ∃ c : ℕ → ℕ, squareOrder p ∣ coverPeriod Q ∧
      0 < gap Q c ∧ gap Q c ≤ 1 / (squareOrder p : ℚ) := by
  classical
  unfold tupleCover SquareCover at hn
  obtain ⟨e, he⟩ := not_forall.mp hn
  let tail (i : Fin k) := e i.succ
  let s := powerSum tail
  have hs : powerSum e = 2 ^ e 0 + s := by rw [powerSum, Fin.sum_univ_succ]; rfl
  let active (q : ℕ) := ∃ j : ℕ, 2^j + s ≡ r q [MOD q^2]
  let Q := (P.erase p).filter active
  let c (q : ℕ) := if h : active q then h.choose else 0
  have hsQ : Q ⊆ P.erase p := filter_subset _ _
  have hq : OddPrimes Q := fun q h => hp q (mem_erase.mp (hsQ h)).2
  have hmatch (q : ℕ) (hqP : q ∈ P) (ha : active q) (j : ℕ) :
      j ≡ c q [MOD squareOrder q] ↔ 2^j + s ≡ r q [MOD q^2] := by
    have hcr : 2^(c q) + s ≡ r q [MOD q^2] := by
      simpa only [c, dite_eq_left ha] using ha.choose_spec
    have hpow := pow_two_modEq_iff (hp q hqP).1 (hp q hqP).2 j (c q)
    refine ⟨fun h => ((hpow.mpr h).add_right s).trans hcr, fun h => ?_⟩
    exact hpow.mp (Nat.ModEq.add_right_cancel' s (h.trans hcr.symm))
  refine ⟨Q, hsQ, c, completes_gap (a := c p) (hp p hm).1 (hp p hm).2 hq ?_ ?_⟩
  · intro hall
    obtain ⟨q, h, hh⟩ := hall (e 0)
    exact he ⟨q, hsQ h, hs.symm ▸ (hmatch q (mem_erase.mp (hsQ h)).2
      (mem_filter.mp h).2 (e 0)).mp hh⟩
  · intro j
    obtain ⟨q, h, hh⟩ := hc (Fin.cons j tail)
    rw [sum_head] at hh
    have ha : active q := ⟨j, hh⟩
    have hrow := (hmatch q h ha j).mpr hh
    by_cases heq : q = p
    · subst q
      exact Or.inr hrow
    exact Or.inl ⟨q, mem_filter.mpr ⟨mem_erase.mpr ⟨heq, h⟩, ha⟩, hrow⟩

theorem max_order_of_threshold {k B : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hb : gapThreshold B) (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r) :
    ∀ p ∈ P, squareOrder p ≤ B := by
  intro p hm
  obtain ⟨q, hq, hmax⟩ := P.exists_max_image squareOrder ⟨p, hm⟩
  refine le_trans (hmax p hm) (le_of_not_gt ?_)
  intro hgt
  obtain ⟨Q, hs, c, _, hpos, hle⟩ := indispensable_gap hp hq hc.1 (hc.2 q hq)
  have hs' : Q ⊆ P := Subset.trans hs (erase_subset _ _)
  exact (not_lt.mpr hle) (hb _ hgt Q (fun i h => hp i (hs' h))
    (fun i h => hmax i (hs' h)) c hpos)

theorem finite_support_of_threshold {B : ℕ} (hb : gapThreshold B) :
    ∃ S : Finset ℕ, OddPrimes S ∧
      ∀ k : ℕ, ∀ P : Finset ℕ, ∀ r, OddPrimes P → minimalTupleCover (k+1) P r → P ⊆ S := by
  classical
  let S := (range (2^B)).filter (fun p => p.Prime ∧ Odd p)
  refine ⟨S, fun _ h => (mem_filter.mp h).2, ?_⟩
  intro k P r hp hc p h
  have ho := squareOrder_pos (hp p h).1 (hp p h).2
  have hpow : 1 < (2:ℕ)^squareOrder p := Nat.one_lt_pow ho.ne' (by decide)
  have hd : p^2 ∣ 2^squareOrder p - 1 := by
    apply (Nat.modEq_iff_dvd' hpow.le).mp
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    exact (pow_orderOf_eq_one _).symm
  have hl := Nat.le_of_dvd (by omega : 0 < 2^squareOrder p - 1) hd
  have hpp : p ≤ p^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right p (hp p h).1.pos
  have hright : (2:ℕ)^squareOrder p ≤ 2^B :=
    Nat.pow_le_pow_right (by decide) (max_order_of_threshold hb hp hc p h)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp p h⟩

theorem minimal_subcover {k : ℕ} {P : Finset ℕ} {r : ℕ → ℕ} (hc : tupleCover k P r) :
    ∃ Q ⊆ P, minimalTupleCover k Q r := by
  classical
  let C := P.powerset.filter (fun S => tupleCover k S r)
  have hn : C.Nonempty := ⟨P, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hc⟩⟩
  obtain ⟨Q, hq, hmin⟩ := C.exists_min_image Finset.card hn
  have hs := mem_powerset.mp (mem_filter.mp hq).1
  refine ⟨Q, hs, (mem_filter.mp hq).2, ?_⟩
  intro q h he
  have hm : Q.erase q ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) hs), he⟩
  exact (not_lt.mpr (hmin _ hm)) (card_lt_card (erase_ssubset h))

theorem powerSum_interval (k n : ℕ) (lo : k ≤ n) (hi : n + 2 ≤ 2^(k+1)) :
    ∃ e : Fin k → ℕ, powerSum e = n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by norm_num at hi; omega
    exact ⟨fun _ => 0, by simp [powerSum, hn]⟩
  | succ k ih =>
    have hpow : k + 1 ≤ 2^k := Nat.lt_two_pow_self
    have h : ∃ j : ℕ, k + 2^j ≤ n ∧ n + 2 ≤ 2^(k+1) + 2^j := by
      rw [pow_succ, pow_succ] at hi
      rw [pow_succ]
      by_cases h1 : n < 2 * 2^k
      · exact ⟨0, by rw [pow_zero]; omega, by rw [pow_zero]; omega⟩
      by_cases h2 : n < k + 2 * 2^k
      · exact ⟨k, by omega, by omega⟩
      exact ⟨k+1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
    obtain ⟨j, hj, hj'⟩ := h
    obtain ⟨e, he⟩ := ih (n-2^j) (by omega) (by omega)
    exact ⟨Fin.cons j e, by rw [sum_head, he]; omega⟩

theorem tuple_cover_product {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ} (hp : OddPrimes P)
    (hc : tupleCover k P r) : 2^(k+1) ≤ (∏ p ∈ P, p^2) + k := by
  let M := ∏ p ∈ P, p^2
  have hm : 0 < M := prod_pos fun p h => pow_pos (hp p h).1.pos _
  have hne (p : ℕ) (h : p ∈ P) : p^2 ≠ 0 := pow_ne_zero _ (hp p h).1.ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (fun p q => (p ^ 2).Coprime (q ^ 2)) :=
    fun p h q h' ne => Nat.coprime_pow_primes 2 2 (hp p h).1 (hp q h').1 ne
  let a := fun p => (p^2-1)*k + (r p + 1)
  let x := Nat.chineseRemainderOfFinset a (fun p => p ^ 2) P hne hcop
  let n := k + x.val % M
  have hx : x.val % M < M := Nat.mod_lt _ hm
  by_contra! h
  change M + k < 2^(k+1) at h
  obtain ⟨e, he⟩ := powerSum_interval k n (Nat.le_add_right ..) (by dsimp [n]; omega)
  obtain ⟨p, ph, eh⟩ := hc e
  have hh := (Nat.mod_modEq x.val M).of_dvd (dvd_prod_of_mem (fun p => p^2) ph)
  have hr := hh.trans (x.prop p ph)
  rw [he] at eh
  have hpp : 1 < p^2 := Nat.one_lt_pow (by decide) (hp p ph).1.one_lt
  have hx1 : k + a p = (r p + 1) + p^2*k := by
    have hid : (p^2-1)*k + k = p^2*k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpp.le]
    dsimp [a]
    omega
  have hx2 : k + a p ≡ r p [MOD p^2] := (hr.add_left k).symm.trans eh
  rw [hx1] at hx2
  have hc' := Nat.add_modulus_mul_modEq_iff.mp hx2
  have hq : 1 ≡ 0 [MOD p^2] := by
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (r p))
      (by simpa only [add_zero] using hc')
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1)
    (Nat.one_lt_pow (by decide : (2:ℕ) ≠ 0) (hp p ph).1.one_lt) (Nat.modEq_zero_iff_dvd.mp hq)

theorem no_large_arity_of_threshold {B : ℕ} (hb : gapThreshold B) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ P : Finset ℕ, OddPrimes P → ∀ r, ¬tupleCover k P r := by
  obtain ⟨S, hs, h⟩ := finite_support_of_threshold hb
  let M := ∏ p ∈ S, p^2
  have hM : 0 < M := prod_pos fun p hm => pow_pos (hs p hm).1.pos _
  refine ⟨M, ?_⟩
  intro k hk P hp r hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨Q, hQ, hmin⟩ := minimal_subcover hc
  have hq : OddPrimes Q := fun p hm => hp p (hQ hm)
  have hd := prod_dvd_prod_of_subset Q S (fun p => p^2) (h m Q r hq hmin)
  have hle := Nat.le_of_dvd hM hd
  have bound := tuple_cover_product hq hmin.1
  have hpow : m+1 < 2^(m+1) := Nat.lt_two_pow_self
  rw [pow_succ] at bound
  omega

#print axioms completes_gap
#print axioms indispensable_gap
#print axioms max_order_of_threshold
#print axioms finite_support_of_threshold
#print axioms minimal_subcover
#print axioms powerSum_interval
#print axioms tuple_cover_product
#print axioms no_large_arity_of_threshold

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

noncomputable def touching (P : Finset ℕ) (Z : Finset (ℕ × ℕ)) : Finset ℕ :=
  P.filter fun p => ∃ z ∈ Z, z.1 ^ (z.2+1) ∣ squareOrder p

private theorem fresh_digit {ι : Type} {q : ℕ} (hq : q.Prime) (k a D : ℕ)
    (hD : q.Coprime D) (A : Finset ι) (ha : A.card < q) (b : ι → ℕ) :
    ∃ j, ∀ i ∈ A, ¬a + q^k * D * j ≡ b i [MOD q^(k+1)] := by
  classical
  let H (i : ι) := (range q).filter fun j => a + q^k * D * j ≡ b i [MOD q^(k+1)]
  have hc (i : ι) : (H i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have h := Nat.ModEq.add_left_cancel' a
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rw [pow_succ, mul_assoc, mul_assoc] at h
    have hxy : x ≡ y [MOD q] := Nat.ModEq.cancel_left_of_coprime hD
      (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hq.ne_zero) h)
    exact hxy.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  have hh : (A.biUnion H).card < (range q).card := by
    rw [card_range]
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun i _ => hc i))
    simpa using ha
  obtain ⟨j,hj,he⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨j,fun i hi h => he (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,h⟩⟩)⟩

private theorem change_digits {ι : Type} (B : Finset ℕ) (hb : OddPrimes B)
    (a : ℕ) (b : ι → ℕ) (A : ℕ × ℕ → Finset ι) (Z : Finset (ℕ × ℕ))
    (hz : ∀ z ∈ Z, z.1.Prime)
    (hcap : ∀ z ∈ Z, (A z).card < z.1)
    (hfree : ∀ p ∈ B, ∀ z ∈ Z, ¬z.1^(z.2+1) ∣ squareOrder p) :
    ∃ n, (∀ p ∈ B, a ≡ n [MOD squareOrder p]) ∧
      ∀ z ∈ Z, ∀ i ∈ A z, ¬n ≡ b i [MOD z.1^(z.2+1)] := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases hd : Z.Nonempty
    · obtain ⟨⟨q,k⟩,hm,hmax⟩ := Z.exists_max_image Prod.snd hd
      have hq : q.Prime := hz _ hm
      let R := Z.erase (q,k)
      have hr : R ⊂ Z := erase_ssubset hm
      obtain ⟨y,hya,hy⟩ := ih R hr (fun z h => hz z (hr.1 h))
        (fun z h => hcap z (hr.1 h)) (fun p h z hz' => hfree p h z (hr.1 hz'))
      let part (p : ℕ) := squareOrder p / q ^ (squareOrder p).factorization q
      let D₁ := ∏ p ∈ B, part p
      let D₂ := ∏ z ∈ R with z.1 ≠ q, z.1 ^ (z.2+1)
      have hd1 : q.Coprime D₁ := by
        exact Nat.Coprime.prod_right fun p h =>
          Nat.coprime_ordCompl hq (squareOrder_pos (hb p h).1 (hb p h).2).ne'
      have hd2 : q.Coprime D₂ := by
        refine Nat.Coprime.prod_right fun z h => ?_
        obtain ⟨hm',hne⟩ := mem_filter.mp h
        exact ((Nat.coprime_primes hq (hz z (hr.1 hm'))).mpr (Ne.symm hne)).pow_right _
      let D := D₁ * D₂
      obtain ⟨j,hj⟩ := fresh_digit hq k y D (hd1.mul_right hd2) (A (q,k)) (hcap _ hm) b
      have hmj : y ≡ y + q ^ k * D * j [MOD q ^ k * D] :=
        Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
      refine ⟨_, fun p h => (hya p h).trans (hmj.of_dvd ?_), ?_⟩
      · have hv : (squareOrder p).factorization q ≤ k := by
          apply Nat.le_of_not_gt
          exact fun he => hfree p h _ hm
            ((hq.pow_dvd_iff_le_factorization (squareOrder_pos (hb p h).1 (hb p h).2).ne').mpr he)
        have hpart : part p ∣ D := (dvd_prod_of_mem part h).trans (dvd_mul_right D₁ D₂)
        exact (Nat.ordProj_mul_ordCompl_eq_self (squareOrder p) q) ▸
          Nat.mul_dvd_mul (pow_dvd_pow q hv) hpart
      · rintro ⟨r,l⟩ hrz i hi hmatch
        by_cases he : (r,l) = (q,k)
        · cases he
          exact hj i hi hmatch
        have hrl : (r,l) ∈ R := mem_erase.mpr ⟨he,hrz⟩
        apply hy _ hrl i hi
        refine (hmj.of_dvd ?_).trans hmatch
        change r^(l+1) ∣ q^k * D
        by_cases heq : r = q
        · subst r
          have hl : l ≤ k := hmax _ hrz
          have hne : l ≠ k := fun h => he (by rw [h])
          exact (pow_dvd_pow q (show l+1 ≤ k by omega)).trans (dvd_mul_right ..)
        · have hdiv : r^(l+1) ∣ D₂ :=
            dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 ^ (z.2+1)) (mem_filter.mpr ⟨hrl,heq⟩)
          exact hdiv.trans ((dvd_mul_left D₂ D₁).trans (dvd_mul_left ..))
    · exact ⟨a,fun _ _ => Nat.ModEq.refl _,fun z h => (hd ⟨z,h⟩).elim⟩

private abbrev Site := ℕ × ℕ
private abbrev Ticket := Σ _ : Site, ℕ

private theorem assign_sites {P : Finset ℕ} {Z : Finset Site}
    (hsmall : (touching P Z).card ≤ ∑ z ∈ Z, (z.1-1))
    (hmin : ∀ R ⊂ Z, (∑ z ∈ R, (z.1-1)) ≤ (touching P R).card) :
    ∃ f : ↥(touching P Z) → Ticket, Function.Injective f ∧
      ∀ p, (f p).1 ∈ Z ∧ (f p).2 < (f p).1.1-1 ∧
        (f p).1.1 ^ ((f p).1.2+1) ∣ squareOrder p.val := by
  classical
  let L := touching P Z
  let edge (z : Site) (p : ℕ) := z.1 ^ (z.2+1) ∣ squareOrder p
  let slots (z : Site) := range (z.1-1)
  let T (p : ↥L) : Finset Ticket := (Z.filter (fun z => edge z p)).sigma slots
  have cond (S : Finset ↥L) : S.card ≤ (S.biUnion T).card := by
    by_cases hS : S.Nonempty
    · let W := Z.filter fun z => ∃ p ∈ S, edge z p
      have hw : W ⊆ Z := filter_subset ..
      have hw' : W.Nonempty := by
        obtain ⟨p,hp⟩ := hS
        obtain ⟨z,hz,h⟩ := (mem_filter.mp p.property).2
        exact ⟨z,mem_filter.mpr ⟨hz,p,hp,h⟩⟩
      have hsum := hmin (Z \ W) (sdiff_ssubset hw hw')
      let R := S.image Subtype.val
      have hr : R.card = S.card := card_image_of_injective _ Subtype.val_injective
      have hd : Disjoint R (touching P (Z \ W)) := by
        apply disjoint_left.mpr
        intro i hi hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        obtain ⟨z,hz,h⟩ := (mem_filter.mp hj).2
        exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,p,hp,h⟩)
      have hu : R ∪ touching P (Z \ W) ⊆ touching P Z := by
        intro i hi
        rcases mem_union.mp hi with h|h
        · obtain ⟨p,_,rfl⟩ := mem_image.mp h
          exact p.property
        · obtain ⟨hp,z,hz,he⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hp,z,(mem_sdiff.mp hz).1,he⟩
      have hb := (card_le_card hu).trans hsmall
      rw [card_union_of_disjoint hd,hr,← sum_sdiff hw] at hb
      have hsub : W.sigma slots ⊆ S.biUnion T := by
        rintro ⟨z,k⟩ h
        obtain ⟨hz,hk⟩ := mem_sigma.mp h
        obtain ⟨hz',p,hp,he⟩ := mem_filter.mp hz
        exact mem_biUnion.mpr ⟨p,hp,mem_sigma.mpr ⟨mem_filter.mpr ⟨hz',he⟩,hk⟩⟩
      refine le_trans ?_ (card_le_card hsub)
      rw [card_sigma]
      simp only [slots,card_range]
      omega
    · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
      exact Nat.zero_le _
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp cond
  refine ⟨f,hf,fun p => ?_⟩
  obtain ⟨h,h'⟩ := mem_sigma.mp (hm p)
  exact ⟨(mem_filter.mp h).1,mem_range.mp h',(mem_filter.mp h).2⟩

private def linesAt (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∃ (a : ℕ) (c : ℕ → ℕ), ∀ j, ∃ q ∈ P, j ≡ c q [MOD squareOrder q] ∧
    (a ≡ j [MOD squareOrder q] → q = p)

private theorem saturation_lines {P : Finset ℕ} (hp : OddPrimes P)
    (hc : linesAt P) (Z : Finset (ℕ × ℕ)) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p) :
    (∑ z ∈ Z, (z.1-1)) < (touching P Z).card := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_contra! hsmall
    have hmin (R : Finset Site) (hr : R ⊂ Z) :
        (∑ z ∈ R, (z.1-1)) ≤ (touching P R).card := by
      by_cases he : R.Nonempty
      · exact (ih R hr he (fun z h => hz z (hr.1 h))).le
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
        exact Nat.zero_le _
    obtain ⟨f,hf,he⟩ := assign_sites hsmall hmin
    let L := touching P Z
    let B := P \ L
    have hne' : L.Nonempty := by
      obtain ⟨z,hz'⟩ := hne
      obtain ⟨p,hp',hd⟩ := (hz z hz').2
      exact ⟨p,mem_filter.mpr ⟨hp',z,hz',hd⟩⟩
    have hB : B ⊂ P := sdiff_ssubset (filter_subset ..) hne'
    obtain ⟨r,hr⟩ := hne'
    obtain ⟨a,c,ha⟩ := hc r (mem_filter.mp hr).1
    let F (z : Site) := (univ : Finset ↥L).filter fun p => (f p).1 = z
    have hcap (z : Site) (hm : z ∈ Z) : (F z).card < z.1 := by
      have hle : (F z).card ≤ (range (z.1-1)).card := by
        apply card_le_card_of_injOn fun i => (f i).2
        · intro p h
          apply mem_range.mpr
          rw [← (mem_filter.mp h).2]
          exact (he p).2.1
        · intro p h q h' heq
          apply hf
          exact Sigma.ext ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
            (heq_of_eq heq)
      rw [card_range] at hle
      exact hle.trans_lt (Nat.sub_lt (hz z hm).1.pos Nat.one_pos)
    have hfree (p : ℕ) (h : p ∈ B) (z : Site) (hm : z ∈ Z) :
        ¬z.1^(z.2+1) ∣ squareOrder p :=
      fun hd => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hB.1 h,z,hm,hd⟩)
    obtain ⟨n,hn,hn'⟩ := change_digits B (fun p h => hp p (hB.1 h)) a
      (fun i : ↥L => c i.val) F Z (fun z h => (hz z h).1) hcap hfree
    obtain ⟨p,hm,hmatch,hprivate⟩ := ha n
    by_cases hl : p ∈ L
    · let i : ↥L := ⟨p,hl⟩
      exact hn' _ (he i).1 i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
        (hmatch.of_dvd (he i).2.2)
    · have hb : p ∈ B := mem_sdiff.mpr ⟨hm,hl⟩
      exact hl ((hprivate (hn p hb)).symm ▸ hr)

private theorem lines_single {P : Finset ℕ} {c : ℕ → ℕ}
    (hc : MinimalExponentCover P c) : linesAt P := by
  intro p h
  obtain ⟨a,ha⟩ := not_forall.mp (hc.2 _ (erase_ssubset h))
  refine ⟨a,c,fun j => ?_⟩
  obtain ⟨q,hq,he⟩ := hc.1 j
  exact ⟨q,hq,he,fun h' => by_contra fun hn =>
    ha ⟨q,mem_erase.mpr ⟨hn,hq⟩,h'.trans he⟩⟩

private theorem lines_tuple {P : Finset ℕ} {k : ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r) : linesAt P := by
  classical
  intro p h
  obtain ⟨e,he⟩ := not_forall.mp (hc.2 p h)
  let tail (i : Fin k) := e i.succ
  let s := powerSum tail
  have hs : powerSum e = 2 ^ e 0 + s := by rw [powerSum,Fin.sum_univ_succ]; rfl
  let active (q : ℕ) := ∃ j : ℕ, 2^j + s ≡ r q [MOD q^2]
  let c (q : ℕ) := if h : active q then h.choose else 0
  refine ⟨e 0,c,fun j => ?_⟩
  obtain ⟨q,hq,ha⟩ := hc.1 (Fin.cons j tail)
  rw [powerSum,Fin.sum_univ_succ] at ha
  simp only [Fin.cons_zero,Fin.cons_succ] at ha
  change 2^j + s ≡ r q [MOD q^2] at ha
  have hi : active q := ⟨j,ha⟩
  have hcr : 2^(c q) + s ≡ r q [MOD q^2] := by
    simpa only [c,dite_eq_left hi] using hi.choose_spec
  have hpow := pow_two_modEq_iff (hp q hq).1 (hp q hq).2
  refine ⟨q,hq,(hpow _ _).mp (Nat.ModEq.add_right_cancel' s (ha.trans hcr.symm)),?_⟩
  intro h'
  by_contra hn
  exact he ⟨q,mem_erase.mpr ⟨hn,hq⟩,hs.symm ▸ (((hpow _ _).mpr h').add_right s).trans ha⟩

theorem simultaneous_saturation {P : Finset ℕ} {c : ℕ → ℕ} (hp : OddPrimes P)
    (hc : MinimalExponentCover P c) (Z : Finset (ℕ × ℕ)) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p) :
    (∑ z ∈ Z, (z.1-1)) < (touching P Z).card :=
  saturation_lines hp (lines_single hc) Z hne hz

theorem tuple_saturation {P : Finset ℕ} {k : ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : minimalTupleCover (k+1) P r) (Z : Finset (ℕ × ℕ)) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p) :
    (∑ z ∈ Z, (z.1-1)) < (touching P Z).card :=
  saturation_lines hp (lines_tuple hp hc) Z hne hz

open scoped Classical in
private theorem mass_lines {P : Finset ℕ} (hp : OddPrimes P) (hc : linesAt P)
    (hne : P.Nonempty) :
    (∑ p ∈ P with ¬Wieferich p, (p-2)) < (P.filter Wieferich).card := by
  classical
  let S := P.filter fun p => ¬Wieferich p
  have hmass : (∑ p ∈ S, (p-1)) < P.card := by
    by_cases he : S.Nonempty
    · let Z := S.image fun p => (p,0)
      have hz (z : ℕ × ℕ) (h : z ∈ Z) :
          z.1.Prime ∧ ∃ p ∈ P, z.1 ^ (z.2+1) ∣ squareOrder p := by
        obtain ⟨p,hp',rfl⟩ := mem_image.mp h
        obtain ⟨hm,hw⟩ := mem_filter.mp hp'
        refine ⟨(hp p hm).1,p,hm,?_⟩
        rw [Nat.zero_add,pow_one]
        exact by_contra fun h => hw ((wieferich_iff (hp p hm).1 (hp p hm).2).mpr h)
      have hlt := (saturation_lines hp hc Z (he.image _) hz).trans_le
        (card_le_card (filter_subset _ _ : touching P Z ⊆ P))
      dsimp only [Z] at hlt
      rw [sum_image (fun x _ y _ heq => congrArg Prod.fst heq)] at hlt
      exact hlt
    · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
      exact card_pos.mpr hne
  have he : (∑ p ∈ S, (p-1)) = (∑ p ∈ S, (p-2)) + S.card := by
    rw [← show ∑ _p ∈ S, 1 = S.card by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro p h
    have := (hp p (mem_filter.mp h).1).1.one_lt
    omega
  have hcard : (P.filter Wieferich).card + S.card = P.card :=
    card_filter_add_card_filter_not _
  rw [he,← hcard] at hmass
  exact Nat.lt_of_add_lt_add_right hmass

open scoped Classical in

theorem ordinary_budget {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) :
    (∑ p ∈ P with ¬Wieferich p, (p-2)) < (P.filter Wieferich).card := by
  obtain ⟨p,h,_⟩ := hc.1 0
  exact mass_lines hp (lines_single hc) ⟨p,h⟩

open scoped Classical in

theorem tuple_ordinary_budget {P : Finset ℕ} {k : ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r) :
    (∑ p ∈ P with ¬Wieferich p, (p-2)) < (P.filter Wieferich).card := by
  obtain ⟨p,h,_⟩ := hc.1 (fun _ => 0)
  exact mass_lines hp (lines_tuple hp hc) ⟨p,h⟩

end Erdos11

#print axioms Erdos11.simultaneous_saturation
#print axioms Erdos11.tuple_saturation
#print axioms Erdos11.ordinary_budget
#print axioms Erdos11.tuple_ordinary_budget
end

@[expose] public section

open Finset
namespace Erdos11

def sparseShift (k s : ℕ) : Prop :=
  ∃ j ≤ k, ∃ e : Fin j → ℕ, powerSum e = s

open scoped Classical in
noncomputable def moreW (P : Finset ℕ) : Finset ℕ :=
  ((P.filter Wieferich).erase 1093).erase 3511

private theorem head_sum {k : ℕ} (e : Fin k → ℕ) (j : ℕ) :
    powerSum (Fin.cons j e : Fin (k+1) → ℕ) = 2^j + powerSum e := by
  rw [powerSum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, powerSum]

private theorem split_bits (d s : ℕ) (h : s < 2^d) :
    ∃ i j : ℕ, i + j = d ∧ (∃ e : Fin i → ℕ, powerSum e = s) ∧
      ∃ f : Fin j → ℕ, s + powerSum f + 1 = 2^d := by
  induction d generalizing s with
  | zero =>
    have hs : s = 0 := by rw [pow_zero] at h; omega
    exact ⟨0, 0, rfl, ⟨fun _ => 0, by simp [powerSum, hs]⟩, fun _ => 0,
      by simp [powerSum, hs]⟩
  | succ d ih =>
    rw [pow_succ] at h ⊢
    by_cases hl : s < 2^d
    · obtain ⟨i, j, hij, ⟨e, he⟩, f, hf⟩ := ih s hl
      exact ⟨i, j+1, by omega, ⟨e, he⟩, Fin.cons d f, by rw [head_sum]; omega⟩
    obtain ⟨i, j, hij, ⟨e, he⟩, f, hf⟩ := ih (s-2^d) (by omega)
    exact ⟨i+1, j, by omega, ⟨Fin.cons d e, by rw [head_sum]; omega⟩, f, by omega⟩

theorem complementary_shifts (k s : ℕ) (h : s < 2^(2*k+1)) :
    sparseShift k s ∨ sparseShift k (2^(2*k+1)-1-s) := by
  obtain ⟨i, j, hij, ⟨e, he⟩, f, hf⟩ := split_bits _ _ h
  by_cases hi : i ≤ k
  · exact Or.inl ⟨i, hi, e, he⟩
  exact Or.inr ⟨j, by omega, f, by omega⟩

theorem tuple_cover_mono {m k : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) (hm : m ≤ k) :
    tupleCover (m+1) P r := by
  induction k generalizing m with
  | zero =>
    have he : m = 0 := by omega
    rwa [he]
  | succ k ih =>
    by_cases he : m = k+1
    · rwa [he]
    refine ih ?_ (by omega)
    intro e
    have hL : 0 < coverPeriod P := Nat.pos_of_ne_zero
      (lcm_ne_zero_iff.mpr fun _ h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')
    let j := e 0 + coverPeriod P - 1
    let f (i : Fin k) := e i.succ
    obtain ⟨p, h, hr⟩ := hc (Fin.cons j (Fin.cons j f))
    have hpow : 2^(j+1) ≡ 2^(e 0) [MOD p^2] := by
      apply (pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr
      have heq : j+1 = e 0 + coverPeriod P := by dsimp [j]; omega
      rw [heq]
      apply Nat.ModEq.of_dvd (dvd_lcm (f := squareOrder) h)
      exact Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    rw [head_sum, head_sum, ← add_assoc, ← Nat.mul_two, ← pow_succ] at hr
    have hs : powerSum e = 2^(e 0) + powerSum f := by rw [powerSum, Fin.sum_univ_succ]; rfl
    refine ⟨p, h, ?_⟩
    rw [hs]
    exact (hpow.symm.add_right _).trans hr

private def activeShift (r : ℕ → ℕ) (p s : ℕ) : Prop :=
  ∃ i : ℕ, 2^i + s ≡ r p [MOD p^2]

open scoped Classical in
private noncomputable def sliceMass (P : Finset ℕ) (r : ℕ → ℕ) (s : ℕ) : ℚ :=
  ∑ p ∈ (moreW P).filter (fun p => activeShift r p s), 1 / (squareOrder p : ℚ)

private theorem slice_lower {P : Finset ℕ} {r : ℕ → ℕ} {k s : ℕ} (hp : OddPrimes P)
    (hc : tupleCover (k+1) P r) (hs : sparseShift k s) :
    66368 / 100000 < sliceMass P r s := by
  classical
  obtain ⟨j, hj, e, rfl⟩ := hs
  let A (p : ℕ) := activeShift r p (powerSum e)
  let Q := P.filter A
  let c (p : ℕ) := if h : A p then h.choose else 0
  have hq : OddPrimes Q := fun _ h => hp _ (mem_filter.mp h).1
  have he : ExponentCover Q c := by
    intro i
    obtain ⟨p, hm, hr⟩ := tuple_cover_mono hp hc hj (Fin.cons i e)
    rw [head_sum] at hr
    have ha : A p := ⟨i, hr⟩
    have hh : 2^(c p) + powerSum e ≡ r p [MOD p^2] := by
      simpa only [c, dite_eq_left ha] using ha.choose_spec
    exact ⟨p, mem_filter.mpr ⟨hm, ha⟩, (pow_two_modEq_iff (hp p hm).1 (hp p hm).2 _ _).mp
      (Nat.ModEq.add_right_cancel' _ (hr.trans hh.symm))⟩
  have hmass := mass_needed_for_cover hq he
  let W := Q.filter Wieferich
  have hw : (W.erase 1093).erase 3511 = (moreW P).filter A := by
    ext p
    simp only [W, Q, moreW, mem_erase, mem_filter]
    tauto
  have h1 := weight_erase W 1093
  have h2 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h1
  rw [known_square_orders.2, hw] at h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  change 667 / 1000 < ∑ p ∈ W, 1 / (squareOrder p : ℚ) at hmass
  change 66368 / 100000 < ∑ p ∈ (moreW P).filter A, 1 / (squareOrder p : ℚ)
  linarith

private theorem large_moreW {p : ℕ} {P : Finset ℕ} (hm : p ∈ moreW P) :
    Wieferich p ∧ 100000 < p := by
  classical
  obtain ⟨h2, hm'⟩ := mem_erase.mp hm
  obtain ⟨h1, hm''⟩ := mem_erase.mp hm'
  have hw := (mem_filter.mp hm'').2
  exact ⟨hw, wieferich_gt hw h1 h2⟩

open scoped Classical in
private theorem active_card {p H : ℕ} (hp : Wieferich p) (r : ℕ → ℕ)
    {S : Finset ℕ} (hs : S ⊆ range H) :
    (S.filter (activeShift r p)).card ≤ squareOrder p * (H / p^2 + 1) := by
  classical
  let A := S.filter (activeShift r p)
  let B := range (squareOrder p) ×ˢ range (H / p^2 + 1)
  let i (s : ℕ) := if h : activeShift r p s then h.choose else 0
  have hi (s : ℕ) (h : s ∈ A) : 2^(i s) + s ≡ r p [MOD p^2] := by
    have ha := (mem_filter.mp h).2
    simpa only [i, dite_eq_left ha] using ha.choose_spec
  let F (s : ℕ) := (i s % squareOrder p, s / p^2)
  have hiB : A.card ≤ B.card := by
    refine card_le_card_of_injOn F ?_ ?_
    · intro s h
      have hl := mem_range.mp (hs (mem_filter.mp h).1)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (squareOrder_pos hp.1 hp.2.1)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le))⟩
    · intro s h t ht he
      have heq : i s ≡ i t [MOD squareOrder p] := congrArg Prod.fst he
      have he2 : s / p^2 = t / p^2 := congrArg Prod.snd he
      have hpow := (pow_two_modEq_iff hp.1 hp.2.1 _ _).mpr heq
      have he1 : s % (p^2) = t % (p^2) :=
        Nat.ModEq.add_left_cancel hpow ((hi s h).trans (hi t ht).symm)
      have hd := Nat.mod_add_div s (p^2)
      rw [he1, he2, Nat.mod_add_div] at hd
      exact hd.symm
  simpa only [B, card_product, card_range] using hiB

private theorem slice_upper (P : Finset ℕ) (r : ℕ → ℕ)
    {S : Finset ℕ} {H Y : ℕ} (hs : S ⊆ range H)
    (hy : ∀ p : ℕ, 100000 < p → H / p^2 * p^2 ≤ Y) :
    (∑ s ∈ S, sliceMass P r s) ≤ ((moreW P).card : ℚ) + (Y : ℚ) / 100000 := by
  classical
  have ht := reciprocal_squares (moreW P) 100000 (by decide)
    (fun _ h => (large_moreW h).2)
  norm_num only [Nat.cast_ofNat] at ht
  calc
    _ = ∑ p ∈ moreW P, ∑ _s ∈ S.filter (activeShift r p), 1 / (squareOrder p : ℚ) := by
      simp only [sliceMass, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ p ∈ moreW P, (1 + (Y : ℚ) * (1 / (p : ℚ)^2)) := by
      apply sum_le_sum
      intro p hm
      obtain ⟨hp, hx⟩ := large_moreW hm
      have ho : (0 : ℚ) < squareOrder p := by exact_mod_cast squareOrder_pos hp.1 hp.2.1
      have hpos : (0 : ℚ) < p := by exact_mod_cast hp.1.pos
      have hc := active_card hp r hs
      have hd : ((H / p^2 : ℕ) : ℚ) * (p : ℚ)^2 ≤ (Y : ℚ) := by
        exact_mod_cast hy p hx
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      have hcr : ((S.filter (activeShift r p)).card : ℚ) ≤
          (squareOrder p : ℚ) * (((H / p^2 : ℕ) : ℚ) + 1) := by exact_mod_cast hc
      rw [div_le_iff₀ ho, mul_comm _ (squareOrder p : ℚ)]
      refine hcr.trans (mul_le_mul_of_nonneg_left ?_ ho.le)
      rw [add_comm, ← mul_div_assoc, mul_one]
      exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr hd) _
    _ = ((moreW P).card : ℚ) + (Y : ℚ) * (∑ p ∈ moreW P, 1 / (p : ℚ)^2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg Y)
      linarith

theorem sparse_shift_count {P : Finset ℕ} {r : ℕ → ℕ} {k H : ℕ} {S : Finset ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) (hn : S.Nonempty)
    (hs : S ⊆ range H) (hw : ∀ s ∈ S, sparseShift k s) :
    (66368 : ℚ) * S.card < 100000 * ((moreW P).card : ℚ) + H := by
  have hl : (∑ _s ∈ S, (66368 : ℚ) / 100000) < ∑ s ∈ S, sliceMass P r s :=
    sum_lt_sum_of_nonempty hn fun s h => slice_lower hp hc (hw s h)
  rw [sum_const, nsmul_eq_mul] at hl
  linarith [slice_upper P r hs (Y := H) (fun p _ => Nat.div_mul_le_self H (p^2))]

theorem exponential_coverage_cost {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p) ∧
      66366 * 4^k < 100000 * W.card := by
  classical
  let H := 2^(2*k+1)
  let S := (range H).filter (sparseShift k)
  let f (s : ℕ) := H-1-s
  have hsub : range H ⊆ S ∪ S.image f := by
    intro s h
    have hs : s < H := mem_range.mp h
    rcases complementary_shifts k s hs with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨h, h1⟩)
    exact mem_union_right _ (mem_image.mpr ⟨f s,
      mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega), h2⟩, by dsimp [f]; omega⟩)
  have hH : H = 4^k * 2 := by
    dsimp [H]
    rw [pow_succ, pow_mul, show (2:ℕ)^2 = 4 by decide]
  have hS : 4^k ≤ S.card := by
    have h1 := card_le_card hsub
    rw [card_range] at h1
    have h2 := card_union_le S (S.image f)
    have h3 : (S.image f).card ≤ S.card := card_image_le
    omega
  have hn : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hS)
  have hl := sparse_shift_count hp hc hn (filter_subset _ _) (fun s h => (mem_filter.mp h).2)
  have hs : (4 : ℚ)^k ≤ S.card := by exact_mod_cast hS
  have hh : (H : ℚ) = 4^k * 2 := by exact_mod_cast hH
  refine ⟨moreW P, fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1, fun _ h => large_moreW h, ?_⟩
  have he : (66366 : ℚ) * 4^k < 100000 * ((moreW P).card : ℚ) := by linarith
  exact_mod_cast he

theorem sparse_block_count (d k : ℕ) : ∃ S : Finset ℕ,
    S ⊆ range (2^d) ∧ (∀ s ∈ S, sparseShift k s) ∧
    S.card = ∑ j ∈ range (k+1), d.choose j := by
  have hzero (u : ℕ) : sparseShift u 0 :=
    ⟨0, Nat.zero_le u, fun _ => 0, by simp [powerSum]⟩
  induction d generalizing k with
  | zero =>
    refine ⟨{0}, by simp, by simpa using hzero k, ?_⟩
    simp [sum_range_succ', Nat.choose_zero_succ]
  | succ d ih =>
    cases k with
    | zero =>
      refine ⟨{0}, ?_, by simpa using hzero 0, by simp⟩
      exact singleton_subset_iff.mpr (mem_range.mpr (by positivity))
    | succ k =>
      obtain ⟨S, hs, hw, hn⟩ := ih (k+1)
      obtain ⟨T, ht, hv, hm⟩ := ih k
      let f (z : ℕ) := 2^d + z
      have hd : Disjoint S (T.image f) := by
        refine disjoint_left.mpr ?_
        intro z hz hz'
        obtain ⟨y, _, rfl⟩ := mem_image.mp hz'
        have h := mem_range.mp (hs hz)
        dsimp [f] at h
        omega
      refine ⟨S ∪ T.image f, ?_, ?_, ?_⟩
      · intro s h
        apply mem_range.mpr
        rw [pow_succ]
        rcases mem_union.mp h with h | h
        · have := mem_range.mp (hs h)
          omega
        obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        have := mem_range.mp (ht hz)
        dsimp [f]
        omega
      · intro s h
        rcases mem_union.mp h with h | h
        · exact hw s h
        obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        obtain ⟨i, hi, e, he⟩ := hv z hz
        exact ⟨i+1, by omega, Fin.cons d e, by rw [head_sum, he]⟩
      · have hf : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
        rw [card_union_of_disjoint hd, card_image_of_injective _ hf, hn, hm]
        rw [sum_range_succ' (fun j => (d+1).choose j)]
        simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
        rw [sum_range_succ' (fun j => d.choose j) (k+1)]
        simp only [Nat.choose_zero_right]
        omega

theorem binomial_coverage_cost {P : Finset ℕ} {r : ℕ → ℕ} {k d : ℕ} (hd : d ≤ 33)
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p) ∧
      66368 * (∑ j ∈ range (k+1), d.choose j) < 100000 * W.card := by
  classical
  obtain ⟨S, hs, hw, hn⟩ := sparse_block_count d k
  have hne : S.Nonempty := by
    apply card_pos.mp
    rw [hn, sum_range_succ', Nat.choose_zero_right]
    omega
  have hl : (∑ _s ∈ S, (66368 : ℚ) / 100000) < ∑ s ∈ S, sliceMass P r s :=
    sum_lt_sum_of_nonempty hne fun s h => slice_lower hp hc (hw s h)
  rw [sum_const, nsmul_eq_mul] at hl
  have hun (p : ℕ) (h : 100000 < p) : (2^d / p^2)*p^2 ≤ 0 := by
    have hl' : 2^d < p^2 := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
      (lt_of_lt_of_le (by decide : 2^33 < (100001 : ℕ)^2) (Nat.pow_le_pow_left h _))
    rw [Nat.div_eq_of_lt hl', zero_mul]
  have hle := slice_upper P r hs hun
  refine ⟨moreW P, fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1, fun _ h => large_moreW h, ?_⟩
  rw [← hn]
  have he : (66368 : ℚ) * S.card < 100000 * ((moreW P).card : ℚ) := by
    norm_num at hle
    linarith
  exact_mod_cast he

#print axioms complementary_shifts
#print axioms tuple_cover_mono
#print axioms sparse_shift_count
#print axioms exponential_coverage_cost
#print axioms sparse_block_count
#print axioms binomial_coverage_cost

end Erdos11
end

@[expose] public section

open Filter
namespace Erdos11

def RunCover (P : Finset ℕ) (c : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ L → ∃ p ∈ P, j ≡ c p [MOD squareOrder p]

theorem exceptions_of_run {P : Finset ℕ} {c : ℕ → ℕ} {L r : ℕ}
    (hp : OddPrimes P) (hc : RunCover P c L) (hr : 1 ≤ r)
    (hs : (4 * ∏ p ∈ P, p ^ 2) * r ≤ 2 ^ L) :
    let d := 4 * ∏ p ∈ P, p ^ 2
    ∃ n : ℕ, 2 ^ L < n ∧ 0 < d ∧ ∀ i < r, n + d*i < 2 ^ (L+1) ∧
      Odd (n + d*i) ∧ ¬One (n + d*i) := by
  let f (i : Fin L) := 2 ^ (i.val + 1)
  have hcover : SquareCover f P (fun p => 2 ^ c p) := by
    intro i
    obtain ⟨p,h,he⟩ := hc (i.val+1) (by omega) i.isLt
    exact ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr he⟩
  let d := 4 * ∏ p ∈ P, p ^ 2
  obtain ⟨a,ha,ha4,H⟩ := square_cover_progression hp hcover
  change a < d at ha
  have hd := Nat.zero_lt_of_lt ha
  have hle : d ≤ 2 ^ L := (Nat.le_mul_of_pos_right d hr).trans hs
  let w := (2 ^ L-a) / d + 1
  let n := a+d*w
  have hn : 2 ^ L < n ∧ n ≤ 2 ^ L + d := by
    have hm := Nat.mod_add_div (2^L-a) d
    have hlt := Nat.mod_lt (2^L-a) hd
    unfold n w
    rw [Nat.mul_add, mul_one]
    omega
  refine ⟨n,hn.1,hd,?_⟩
  intro i hi
  have he : n + d*i = a + d*(w+i) := by rw [Nat.mul_add, ← add_assoc]
  obtain ⟨ho,hf⟩ := H (w+i)
  change Odd (a + d*(w+i)) at ho
  change Avoids f (a + d*(w+i)) at hf
  rw [← he] at ho hf
  have hb : n + d*i < 2 ^ (L+1) := by
    have hdi : d*i+d ≤ 2^L := by
      rw [← Nat.mul_succ]
      exact (Nat.mul_le_mul_left d hi).trans hs
    rw [Nat.odd_iff] at ho
    rw [pow_succ]
    omega
  refine ⟨hb,ho,?_⟩
  rintro ⟨k,j,hk,hk'⟩
  cases j with
  | zero =>
    have h4 : 4 ∣ d := dvd_mul_right ..
    have hm : a + d*(w+i) ≡ a [MOD d] :=
      Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    have he4 := (hm.of_dvd h4).trans ha4
    rw [← he, hk', pow_zero] at he4
    exact Nat.squarefree_iff_prime_squarefree.mp hk 2 Nat.prime_two
      (Nat.right_modEq_add_iff.mp he4.symm)
  | succ j =>
    have hj : j+1 < L+1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
        (lt_of_le_of_lt (Nat.le_add_left _ k) (hk' ▸ hb))
    exact hf ⟨j, by omega⟩ k hk hk'

theorem run_cost_of_erdos_11 (h : erdos_11) :
    ∀ᶠ L : ℕ in atTop, ∀ P c, OddPrimes P → RunCover P c L →
      2 ^ L < 4 * ∏ p ∈ P, p ^ 2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro L hL P c hp hc
  by_contra! hs
  obtain ⟨n,hn,_,H⟩ := exceptions_of_run (r := 1) hp hc le_rfl (by simpa)
  have ho := H 0 (by decide)
  rw [mul_zero, add_zero] at ho
  have : L < 2 ^ L := Nat.lt_two_pow_self
  exact ho.2.2 (hN n (by omega) ho.2.1)

theorem free_after_run {P : Finset ℕ} {c : ℕ → ℕ} {L : ℕ} (hp : OddPrimes P)
    (hc : RunCover P c L) (hn : ¬ExponentCover P c) :
    ∃ b : ℕ → ℕ, RunCover P b L ∧
      ¬∃ p ∈ P, L+1 ≡ b p [MOD squareOrder p] := by
  classical
  let Hit (j : ℕ) := ∃ p ∈ P, j ≡ c p [MOD squareOrder p]
  have hmiss : ∃ j, 1 ≤ j ∧ ¬Hit j := by
    by_contra! h
    exact hn ((exponent_cover_iff_period hp c).mpr fun i hi _ => h i hi)
  let z := Nat.find hmiss
  have hz := Nat.find_spec hmiss
  change 1 ≤ z ∧ ¬Hit z at hz
  have hzL : L+1 ≤ z := by
    by_contra! h
    exact hz.2 (hc z hz.1 (by omega))
  let k := z - (L+1)
  let b (p : ℕ) := c p + squareOrder p*k - k
  have shift (p : ℕ) (h : p ∈ P) (j : ℕ) :
      j ≡ b p [MOD squareOrder p] ↔ k+j ≡ c p [MOD squareOrder p] := by
    have hk := Nat.le_mul_of_pos_left k (squareOrder_pos (hp p h).1 (hp p h).2)
    have hb : k + b p ≡ c p [MOD squareOrder p] := by
      rw [show k + b p = c p + squareOrder p*k by unfold b; omega]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    exact ⟨fun hj => ((Nat.ModEq.refl k).add hj).trans hb,
      fun hj => Nat.ModEq.add_left_cancel (Nat.ModEq.refl k) (hj.trans hb.symm)⟩
  refine ⟨b, ?_, ?_⟩
  · intro j hj hL
    have hh : Hit (k+j) := by
      by_contra h
      have hz' : z ≤ k+j := Nat.find_min' hmiss ⟨by omega, h⟩
      unfold k at hz'
      omega
    obtain ⟨p,h,he⟩ := hh
    exact ⟨p,h,(shift p h j).mpr he⟩
  · rintro ⟨p,h,he⟩
    have hh := (shift p h _).mp he
    rw [show k + (L + 1) = z by unfold k; omega] at hh
    exact hz.2 ⟨p,h,hh⟩

end Erdos11

#print axioms Erdos11.exceptions_of_run
#print axioms Erdos11.run_cost_of_erdos_11
#print axioms Erdos11.free_after_run
end

@[expose] public section
open Finset
open scoped Classical
namespace Erdos11

def blockSize (d j : ℕ) : ℕ := ∑ i ∈ range (j+1), (2*d).choose i

namespace TupleGrowth

private noncomputable def hit (r : ℕ → ℕ) (p s : ℕ) : ℚ :=
  if activeShift r p s then 1/(squareOrder p : ℚ) else 0

private theorem hit_nonneg (r : ℕ → ℕ) (p s : ℕ) : 0 ≤ hit r p s := by
  unfold hit
  split <;> positivity

private theorem interval_cap {p X : ℕ} (r : ℕ → ℕ) (a : ℕ)
    (hp : Wieferich p) (hx : X ≤ p) :
    (∑ s ∈ range (X^2), hit r p (a+s)) ≤ 1 := by
  let A := (range (X^2)).filter fun s => activeShift r p (a+s)
  have hh (s : ℕ) (hs : s ∈ A) : ∃ i : ℕ, 2^i+(a+s) ≡ r p [MOD p^2] :=
    (mem_filter.mp hs).2
  choose! i hi using hh
  have ht := squareOrder_pos hp.1 hp.2.1
  have hm (s : ℕ) (hs : s ∈ A) : s < p^2 :=
    (mem_range.mp (mem_filter.mp hs).1).trans_le (Nat.pow_le_pow_left hx 2)
  have hc : A.card ≤ squareOrder p := by
    rw [← card_range (squareOrder p)]
    refine card_le_card_of_injOn (fun s => i s % squareOrder p)
      (fun s _ => mem_range.mpr (Nat.mod_lt _ ht)) ?_
    intro s hs t ht he
    have hpow := (pow_two_modEq_iff hp.1 hp.2.1 (i s) (i t)).mpr he
    exact (Nat.ModEq.add_left_cancel' a
      (Nat.ModEq.add_left_cancel hpow ((hi s hs).trans (hi t ht).symm))).eq_of_lt_of_lt
        (hm _ hs) (hm _ ht)
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_le_one (by positivity : (0:ℚ) < squareOrder p)).mpr (by exact_mod_cast hc)

private noncomputable def total (P : Finset ℕ) (r : ℕ → ℕ) (X a : ℕ) : ℚ :=
  ∑ p ∈ (moreW P).filter (X ≤ ·), ∑ s ∈ range (X^2), hit r p (a+s)

private theorem total_bound (P : Finset ℕ) (r : ℕ → ℕ) (X a : ℕ) :
    total P r X a ≤ ((moreW P).filter (X ≤ ·)).card := by
  unfold total
  simpa using (sum_le_sum (s:=(moreW P).filter (X ≤ ·))
    (fun p ph => interval_cap r a (large_moreW (mem_filter.mp ph).1).1 (mem_filter.mp ph).2))

private def Demand (P : Finset ℕ) (r : ℕ → ℕ) (X k : ℕ) (c : ℚ) : Prop :=
  ∀ a : ℕ, sparseShift k a → c < total P r X a

private theorem initial {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    Demand P r 1 k (66368/100000) := by
  intro a ha
  have hf : (moreW P).filter (1 ≤ ·) = moreW P :=
    filter_true_of_mem (fun _ h => (large_moreW h).1.1.pos)
  simpa [total,hf,hit,sliceMass,sum_filter] using slice_lower hp hc ha

private theorem shift_join {k j a b : ℕ} (ha : sparseShift k a)
    (hb : sparseShift j b) (d : ℕ) : sparseShift (k+j) (a+2^d*b) := by
  obtain ⟨m,hm,e,rfl⟩ := ha
  obtain ⟨n,hn,f,rfl⟩ := hb
  refine ⟨m+n,Nat.add_le_add hm hn,Fin.append e (fun i => d+f i),?_⟩
  rw [powerSum,Fin.sum_univ_add,powerSum,powerSum,mul_sum]
  simp only [Fin.append_left,Fin.append_right,pow_add]

private theorem join_intervals {T : Finset ℕ} {X q : ℕ}
    (hX : 0 < X) (ht : T ⊆ range (q^2)) (r : ℕ → ℕ) (a p : ℕ) :
    (∑ t ∈ T, ∑ s ∈ range (X^2), hit r p (a+X^2*t+s)) ≤
      ∑ s ∈ range ((X*q)^2), hit r p (a+s) := by
  let f (z : ℕ × ℕ) := X^2*z.1+z.2
  have hx : 0 < X^2 := by positivity
  have h1 (z : ℕ × ℕ) (hz : z ∈ T ×ˢ range (X^2)) : z.2 < X^2 :=
    mem_range.mp (mem_product.mp hz).2
  have hd (z : ℕ × ℕ) (hz : z ∈ T ×ˢ range (X^2)) : f z%(X^2) = z.2 := by
    unfold f
    rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h1 z hz)]
  have he : Set.InjOn f ↑(T ×ˢ range (X^2)) := by
    intro z hz y hy h
    have hs := (hd z hz).symm.trans ((congrArg (·%(X^2)) h).trans (hd y hy))
    unfold f at h
    rw [hs] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hx (Nat.add_right_cancel h)) hs
  have hu : (T ×ˢ range (X^2)).image f ⊆ range ((X*q)^2) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hl := mem_range.mp (ht (mem_product.mp hz).1)
    rw [mem_range,mul_pow]
    exact (Nat.add_lt_add_left (h1 z hz) _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl)
  rw [← sum_product']
  exact sum_le_sum_of_injOn f he hu (fun z _ => by simp [f,add_assoc])
    (fun _ _ _ => hit_nonneg ..)

private theorem restrict_mass {P : Finset ℕ} {r : ℕ → ℕ} {X Y a : ℕ} (h : X ≤ Y)
    {l : ℚ} (hl : (((moreW P).filter (X ≤ ·) \ (moreW P).filter (Y ≤ ·)).card : ℚ) ≤ l) :
    total P r X a ≤ l + ∑ p ∈ (moreW P).filter (Y ≤ ·),
      ∑ s ∈ range (X^2), hit r p (a+s) := by
  let U := (moreW P).filter (X ≤ ·)
  let V := (moreW P).filter (Y ≤ ·)
  have hs : V ⊆ U := fun _ ph => mem_filter.mpr
    ⟨(mem_filter.mp ph).1,h.trans (mem_filter.mp ph).2⟩
  unfold total
  rw [← sum_sdiff hs]
  refine add_le_add_left (le_trans ?_ hl) _
  have hu (p : ℕ) (ph : p ∈ U \ V) := mem_filter.mp (mem_sdiff.mp ph).1
  simpa using (sum_le_sum (s:=U \ V)
    (fun p ph => interval_cap r a (large_moreW (hu p ph).1).1 (hu p ph).2))

private theorem amplify {P : Finset ℕ} {r : ℕ → ℕ} {e d j k : ℕ} {c l : ℚ}
    (h : Demand P r (2^e) (k+j) c)
    (hl : (((moreW P).filter (2^e ≤ ·) \ (moreW P).filter (2^(e+d) ≤ ·)).card : ℚ) ≤ l) :
    Demand P r (2^(e+d)) k (blockSize d j*(c-l)) := by
  obtain ⟨T,ht,hh,hc⟩ := sparse_block_count (2*d) j
  change T.card = blockSize d j at hc
  have hn : T.Nonempty := by
    apply card_pos.mp
    rw [hc,blockSize,sum_range_succ',Nat.choose_zero_right]
    omega
  have hT : T ⊆ range ((2^d)^2) := by rwa [← pow_mul,mul_comm d]
  have hsub : 2^e ≤ (2:ℕ)^(e+d) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  intro a ha
  let X := (2:ℕ)^e
  let V := (moreW P).filter (2^(e+d) ≤ ·)
  have h1 (t : ℕ) (th : t ∈ T) : c-l <
      ∑ p ∈ V, ∑ s ∈ range (X^2), hit r p (a+X^2*t+s) := by
    have hi := shift_join ha (hh t th) (2*e)
    rw [mul_comm 2 e,pow_mul] at hi
    exact (sub_lt_iff_lt_add'.mpr ((h _ hi).trans_le (restrict_mass hsub hl)))
  rw [← hc]
  have hh' := sum_lt_sum_of_nonempty hn h1
  rw [sum_const,nsmul_eq_mul,sum_comm] at hh'
  refine hh'.trans_le (sum_le_sum fun p ph => ?_)
  have hj := join_intervals (X:=X) (by unfold X; positivity) hT r a p
  simp only [X,← pow_add] at hj
  exact hj

private theorem amplify_next {P : Finset ℕ} {r : ℕ → ℕ} {e d j k : ℕ} {c : ℚ}
    (h : Demand P r (2^e) (k+j) c) :
    Demand P r (2^(e+d)) k (blockSize d j*(c-(2:ℚ)^(e+d))) := by
  apply amplify h
  have hs : (moreW P).filter (2^e ≤ ·) \ (moreW P).filter (2^(e+d) ≤ ·) ⊆ range (2^(e+d)) := by
    intro p ph
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ph
    exact mem_range.mpr (lt_of_not_ge (fun hu => h2 (mem_filter.mpr ⟨(mem_filter.mp h1).1,hu⟩)))
  have hcard := card_le_card hs
  rw [card_range] at hcard
  exact_mod_cast hcard

private theorem start {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+16+1) P r) :
    Demand P r (2^16) k (blockSize 16 16*((66368:ℚ)/100000-0)) := by
  apply amplify (e:=0) (d:=16) (j:=16) (initial hp hc)
  have he : (moreW P).filter ((2:ℕ)^0 ≤ ·) \ (moreW P).filter (2^(0+16) ≤ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p ph
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ph
    have hm := (mem_filter.mp h1).1
    exact h2 (mem_filter.mpr ⟨hm,(by decide : 2^(0+16) ≤ (100000:ℕ)).trans (large_moreW hm).2.le⟩)
  rw [he,card_empty,Nat.cast_zero]

private theorem Demand.reduce {P : Finset ℕ} {r : ℕ → ℕ} {X k : ℕ} {c c' : ℚ}
    (h : Demand P r X k c) (he : c' ≤ c) : Demand P r X k c' :=
  fun a ha => he.trans_lt (h a ha)

private theorem iterate {P : Finset ℕ} {r : ℕ → ℕ} {d j e : ℕ} {b B : ℕ}
    (hb : b*2^d+blockSize d j*2^d ≤ blockSize d j*b) (n k : ℕ)
    (h : Demand P r (2^e) (k+n*j) ((B:ℚ) + b*2^e)) :
    Demand P r (2^(e+n*d)) k ((B:ℚ)*blockSize d j^n + b*2^(e+n*d)) := by
  induction n generalizing k with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc,add_right_comm] at h
    have hu := amplify_next (d:=d) (ih (k+j) h)
    rw [Nat.succ_mul,← add_assoc,pow_succ]
    refine hu.reduce ?_
    have hq : (b:ℚ)*2^d+blockSize d j*2^d ≤ (blockSize d j:ℚ)*b := by exact_mod_cast hb
    rw [pow_add ((2:ℚ)) (e+n*d)]
    linarith only [mul_le_mul_of_nonneg_right hq (by positivity : (0:ℚ) ≤ 2^(e+n*d))]

private theorem consequence {P : Finset ℕ} {r : ℕ → ℕ} {X k : ℕ} {c : ℚ}
    (h : Demand P r X k c) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p ∧ X ≤ p) ∧ c < W.card := by
  refine ⟨(moreW P).filter (X ≤ ·),?_,?_,?_⟩
  · intro p ph
    exact (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp ph).1).2).2).1
  · intro p ph
    obtain ⟨hm,hx⟩ := mem_filter.mp ph
    exact ⟨(large_moreW hm).1,(large_moreW hm).2,hx⟩
  exact (h 0 ⟨0,Nat.zero_le _,fun _ => 0,by simp [powerSum]⟩).trans_le (total_bound ..)

private theorem explicit_start : blockSize 16 16 = 2448023843 := by
  decide +kernel

private theorem explicit_step : blockSize 10 3 = 1351 := by
  decide +kernel

theorem growth {P : Finset ℕ} {r : ℕ → ℕ} {k n : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) (hk : 16+n*3 ≤ k) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p ∧ 2^(16+n*10) ≤ p) ∧
      1347000000*1351^n + 4231*2^(16+n*10) < W.card := by
  have h := start hp (tuple_cover_mono hp hc (show 0+n*3+16 ≤ k by omega))
  have hh := iterate (d:=10) (j:=3) (B:=1347000000) (b:=4231)
    (by rw [explicit_step]; decide) n 0
    (h.reduce (by rw [explicit_start]; norm_num))
  obtain ⟨W,hs,hw,hc⟩ := consequence hh
  rw [explicit_step] at hc
  exact ⟨W,hs,hw,by exact_mod_cast hc⟩

#print axioms Erdos11.TupleGrowth.growth

private theorem preload {d : ℕ} :
    ((2^29*42^d : ℕ) : ℚ) + ((2^d*((2:ℕ)^d+1) : ℕ):ℚ)*2^(16+d*3) ≤
      (2^30:ℚ)*42^d + 10*2^(16+d*3) := by
  have hq : (2:ℚ)^d + 1 ≤ 2*2^d := by
    linarith only [one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n:=d)]
  have hu : (2:ℚ)^d*(2^d+1)*2^(16+d*3) ≤ 2^29*42^d := by
    calc
      _ ≤ (2:ℚ)^d*(2*2^d)*2^(16+d*3) := by gcongr
      _ = (2:ℚ)^17*32^d := by
        rw [pow_add,mul_comm d 3,pow_mul]
        rw [show (32:ℚ) = 2*2*2^3 by norm_num,mul_pow,mul_pow]
        ring
      _ ≤ _ := by gcongr <;> norm_num
  push_cast
  linarith only [hu,show (0:ℚ) ≤ 2^(16+d*3) from by positivity]

private theorem reserve {d j : ℕ} (hm : 2^d < blockSize d j) :
    2^d*(2^d+1)*2^d + blockSize d j*2^d ≤ blockSize d j*(2^d*(2^d+1)) := by
  calc
    _ ≤ 2^d*blockSize d j*2^d + blockSize d j*2^d := by gcongr; exact hm
    _ = _ := by ring

theorem block_growth {P : Finset ℕ} {r : ℕ → ℕ} {k n d j : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r)
    (hm : 2^d < blockSize d j) (hk : n*j+d*3+16 ≤ k) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p ∧ 2^(16+d*3+n*d) ≤ p) ∧
      2^29*42^d*blockSize d j^n + 2^d*(2^d+1)*2^(16+d*3+n*d) < W.card := by
  have hh : blockSize 3 3 = 42 := by decide +kernel
  have h := start hp (tuple_cover_mono hp hc (show 0+n*j+d*3+16 ≤ k by omega))
  have h1 := iterate (d:=3) (j:=3) (B:=2^30) (b:=10)
    (by rw [hh]; decide) d (0+n*j) (h.reduce (by rw [explicit_start]; norm_num))
  rw [hh] at h1
  have h2 := iterate (reserve hm) n 0
    (h1.reduce (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (preload (d:=d))))
  obtain ⟨W,hW,hw,hc⟩ := consequence h2
  exact ⟨W,hW,hw,by exact_mod_cast hc⟩

#print axioms Erdos11.TupleGrowth.block_growth

set_option maxRecDepth 12000 in
private theorem block_23 : 2^1891 < blockSize 1891 418 := by
  have h : 2^1891 < Nat.choose (2*1891) 418 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  exact h.trans_le (single_le_sum (f:=fun i => (2*1891).choose i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self 418)))

theorem geometric_growth {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p ∧ 23^(k-6106) ≤ p) ∧
      23^(k-6106) < W.card := by
  by_cases h : k < 5689
  · have hi := tuple_cover_mono hp hc (Nat.zero_le k)
    obtain ⟨c,he⟩ := (square_cover_iff_exponent_cover hp).mp
      ⟨r,fun i => by simpa [powerSum] using hi (fun _ => i)⟩
    obtain ⟨W,hs,hw,hh⟩ := cover_fiber_count hp he
    rw [Nat.sub_eq_zero_of_le (by omega : k ≤ 6106),pow_zero]
    exact ⟨W,hs,fun p ph => ⟨(hh p ph).1,(hh p ph).2,(hh p ph).1.1.pos⟩,by omega⟩
  let n := (k-5689)/418
  have hk : n*418+1891*3+16 ≤ k := by unfold n; omega
  obtain ⟨W,hs,hw,hc⟩ := block_growth hp hc block_23 hk
  have hb : (23:ℕ)^(k-6106) ≤ (2^1891)^n := by
    calc
      _ ≤ 23^(418*n) := Nat.pow_le_pow_right (by decide) (by unfold n; omega)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide +kernel) _
  refine ⟨W,hs,?_,?_⟩
  · intro p ph
    obtain ⟨hm,hp,hb'⟩ := hw p ph
    refine ⟨hm,hp,hb.trans (le_trans ?_ hb')⟩
    rw [← pow_mul,mul_comm 1891 n]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have hq := hb.trans (Nat.pow_le_pow_left block_23.le n)
  exact (hq.trans ((Nat.le_mul_of_pos_left _
    (by positivity : 0 < (2:ℕ)^29*42^1891)).trans (Nat.le_add_right ..))).trans_lt hc

#print axioms Erdos11.TupleGrowth.geometric_growth

theorem divisibility_budget {P E : Finset ℕ}
    (hp : OddPrimes P) (hn : ∀ t ∈ E, 0 < t)
    (hc : ∀ p ∈ P, ∃ t ∈ E, squareOrder p ∣ t) :
    2*(∑ p ∈ P, p.log2) ≤ ∑ t ∈ E, t := by
  let D := ∏ t ∈ E, (2^t-1 : ℕ)
  have hd : 0 < D := prod_pos (fun t h =>
    Nat.sub_pos_of_lt (Nat.one_lt_pow (hn t h).ne' (by decide)))
  have hh (p : ℕ) (ph : p ∈ P) : p^2 ∣ D := by
    obtain ⟨t,th,ht⟩ := hc p ph
    have he : 2^t ≡ 1 [MOD p^2] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      exact orderOf_dvd_iff_pow_eq_one.mp ht
    exact he.symm.dvd'.trans (dvd_prod_of_mem (fun i => (2:ℕ)^i-1) th)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ p ∈ P, ((2:ℕ)^p.log2)^2 := by
      rw [mul_comm,pow_mul,← prod_pow_eq_pow_sum,prod_pow]
    _ ≤ ∏ p ∈ P, p^2 := prod_le_prod (fun p ph =>
      Nat.pow_le_pow_left (Nat.log2_self_le (hp p ph).1.ne_zero) _)
    _ ≤ D := Nat.le_of_dvd hd (prime_sq_product P (fun p ph => (hp p ph).1) hh)
    _ ≤ ∏ t ∈ E, (2:ℕ)^t := prod_le_prod (fun _ _ => Nat.sub_le ..)
    _ = _ := prod_pow_eq_pow_sum ..

theorem compressed_order_cost {P : Finset ℕ} {D : ℕ}
    (hp : OddPrimes P) (ht : ∀ p ∈ P, squareOrder p ≤ D) :
    4*(∑ p ∈ P, p.log2) + D/2*(D/2+1) ≤ D*(D+1) := by
  let E := range (D+1) \ range (D/2+1)
  have hn : ∀ t ∈ E, 0 < t := by
    intro t h
    have := Nat.le_of_not_gt ((mem_range.not).mp (mem_sdiff.mp h).2)
    omega
  have hc (p : ℕ) (ph : p ∈ P) : ∃ t ∈ E, squareOrder p ∣ t := by
    let t := squareOrder p
    have he : 0 < t := squareOrder_pos (hp p ph).1 (hp p ph).2
    have ht' : t ≤ D := ht p ph
    have hu := Nat.le_mul_of_pos_right t (Nat.div_pos ht' he)
    have hm := Nat.mod_lt D he
    have hx := Nat.mod_add_div D t
    exact ⟨t*(D/t),mem_sdiff.mpr ⟨mem_range.mpr (by omega),mem_range.not.mpr (by omega)⟩,
      dvd_mul_right ..⟩
  have hh := divisibility_budget hp hn hc
  have hs : range (D/2+1) ⊆ range (D+1) := range_mono (by omega)
  have hu : ((∑ t ∈ E, t) + ∑ t ∈ range (D/2+1), t)*2 = (∑ t ∈ range (D+1), t)*2 :=
    congrArg (·*2) (sum_sdiff hs)
  rw [add_mul,sum_range_id_mul_two,sum_range_id_mul_two,Nat.add_sub_cancel,Nat.add_sub_cancel,
    mul_comm (D/2+1),mul_comm (D+1)] at hu
  omega

private theorem lower_logs {P : Finset ℕ} {k : ℕ}
    (ha : ∀ p ∈ P, Wieferich p ∧ 100000 < p ∧ 23^(k-6106) ≤ p) :
    P.card*max 16 (4*(k-6106)) ≤ ∑ p ∈ P, p.log2 := by
  have h1 (p : ℕ) (ph : p ∈ P) : max 16 (4*(k-6106)) ≤ p.log2 := by
    obtain ⟨hw,hm,hb⟩ := ha p ph
    apply (Nat.le_log2 hw.1.ne_zero).mpr
    rcases le_total 16 (4*(k-6106)) with hu|hu
    · rw [max_eq_right hu,pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 2^4 ≤ 23) _).trans hb
    rw [max_eq_left hu]
    exact (by decide : 2^16 ≤ (100000:ℕ)).trans hm.le
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum h1

theorem growth_period {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    2*(23^(k-6106)*max 16 (4*(k-6106))) < coverPeriod P := by
  obtain ⟨W,hs,ha,hh⟩ := geometric_growth hp hc
  have he : 0 < coverPeriod P :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun p ph =>
      (squareOrder_pos (hp p ph).1 (hp p ph).2).ne')
  have h := divisibility_budget (P:=W) (E:={coverPeriod P})
    (fun p ph => hp p (hs ph)) (by simpa using he)
    (fun p ph => ⟨_,mem_singleton_self _,dvd_lcm (f:=squareOrder) (hs ph)⟩)
  rw [sum_singleton] at h
  have hu : 0 < max 16 (4*(k-6106)) := (by decide : 0 < 16).trans_le (le_max_left ..)
  exact (Nat.mul_lt_mul_of_pos_left
    ((Nat.mul_lt_mul_of_pos_right hh hu).trans_le (lower_logs ha)) (by decide : 0 < 2)).trans_le h

theorem growth_orders {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    let B := 23^(k-6106)
    let L := max 16 (4*(k-6106))
    ∃ W ⊆ P, B < 2*W.card ∧ ∀ p ∈ W,
      Wieferich p ∧ 100000 < p ∧ B ≤ p ∧ 2*L*B < squareOrder p^2 := by
  intro B L
  obtain ⟨A,hs,ha,hh⟩ := geometric_growth hp hc
  let D := Nat.sqrt (2*L*B)
  let Q := A.filter fun p => squareOrder p ≤ D
  have hq : Q ⊆ A := filter_subset ..
  have hl : 0 < L := (by decide : 0 < 16).trans_le (le_max_left ..)
  have h2 : Q.card*L ≤ ∑ p ∈ Q, p.log2 :=
    lower_logs (k:=k) (fun p ph => ha p (hq ph))
  have h3 := compressed_order_cost (P:=Q) (D:=D)
    (fun p ph => hp _ (hs (hq ph))) (fun p ph => (mem_filter.mp ph).2)
  have h4 : 4 ≤ D := Nat.le_sqrt'.mpr ((by decide : 4^2 ≤ 2*16*1).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left ..)) (by change 0 < B; unfold B; positivity)))
  have hd : D ≤ D/2*(D/2+1) := by
    have := Nat.mul_le_mul_right (D/2+1) (show 2 ≤ D/2 by omega)
    omega
  have h5 : 2*Q.card ≤ B := by
    apply Nat.le_of_mul_le_mul_right _ hl
    rw [mul_assoc,mul_comm B L]
    have hu : D^2 ≤ 2*L*B := Nat.sqrt_le' _
    rw [Nat.mul_succ D D] at h3
    rw [pow_two,mul_assoc] at hu
    omega
  refine ⟨A \ Q,sdiff_subset.trans hs,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hq
    change B < A.card at hh
    omega
  intro p ph
  obtain ⟨pa,pq⟩ := mem_sdiff.mp ph
  obtain ⟨hw,ht,hb⟩ := ha p pa
  exact ⟨hw,ht,hb,lt_of_not_ge (fun h => pq (mem_filter.mpr ⟨pa,Nat.le_sqrt'.mpr h⟩))⟩

#print axioms Erdos11.TupleGrowth.divisibility_budget
#print axioms Erdos11.TupleGrowth.compressed_order_cost
#print axioms Erdos11.TupleGrowth.growth_orders
#print axioms Erdos11.TupleGrowth.growth_period

end TupleGrowth
end Erdos11
end
