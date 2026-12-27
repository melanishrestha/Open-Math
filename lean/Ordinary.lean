module

public import Cover
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# An explicit uniform bound for ordinary prime contributions

The estimate holds for every finite set of odd primes and any positive
periods for 2 modulo those primes. For small primes the kernel checks an
upper sum whose terms round upwards in units of 10⁻⁸. For the remaining
primes we either sum over square-root intervals, or group by period and
use the product of distinct prime divisors of a Mersenne number.
-/

@[expose] public section

namespace Erdos11

open Finset

/-- Start at i and return the first successful exponent among the next m inputs,
or the right endpoint if there is none. -/
private def truncatedPeriod (p i : ℕ) : ℕ → ℕ
  | 0 => i
  | n+1 => if 2^i % p = 1 then i else truncatedPeriod p (i+1) n

/-- This also counts some composite candidates. Every odd prime in range
is included, and a positive integer division is rounded up using one extra unit. -/
private def smallCost (p : ℕ) : ℕ :=
  if [3, 5, 7, 11, 13, 17, 19, 23, 29, 31].contains p || Nat.gcd p 200560490130 == 1
  then 100000000 / (p * truncatedPeriod p 1 127) + 1 else 0

private def blockCost (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => smallCost (a+i) + blockCost a i


private theorem period_bounds (p i m d : ℕ) (hi : i ≤ d) (hd : 2^d % p = 1) :
    i ≤ truncatedPeriod p i m ∧ truncatedPeriod p i m ≤ d := by
  induction m generalizing i with
  | zero => exact ⟨le_rfl, hi⟩
  | succ m ih =>
    rw [truncatedPeriod]
    split
    · exact ⟨le_rfl, hi⟩
    · have h : i < d := lt_of_le_of_ne hi (by rintro rfl; contradiction)
      obtain ⟨hl, hu⟩ := ih (i+1) h
      exact ⟨le_trans (Nat.le_succ i) hl, hu⟩

private theorem small_included (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31].contains p ||
      Nat.gcd p 200560490130 == 1) = true := by
  rcases eq_or_ne (Nat.gcd p 200560490130) 1 with h | h
  · simp [h]
  have hd : p ∣ 200560490130 := by
    by_contra hn
    exact h (hp.coprime_iff_not_dvd.mpr hn)
  have hprod : 200560490130 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 := by decide
  rw [hprod] at hd
  simp only [hp.dvd_mul] at hd
  have hp2 : p ≠ 2 := by have := Nat.odd_iff.mp ho; omega
  rcases hd with ((((((((((hd|hd)|hd)|hd)|hd)|hd)|hd)|hd)|hd)|hd)|hd)
  all_goals
    have he := (Nat.dvd_prime (by decide)).mp hd
    rcases he with he|he
    · exact False.elim (hp.ne_one he)
    · first | exact False.elim (hp2 he) | subst p; decide

private theorem smallCost_bound (p d : ℕ) (hp : p.Prime) (ho : Odd p) (hd : 0 < d)
    (hh : 2^d % p = 1) :
    1 / ((p : ℚ) * d) ≤ (smallCost p : ℚ) / 100000000 := by
  have h := period_bounds p 1 127 d hd hh
  have pos := hp.pos
  have hm : 0 < p * truncatedPeriod p 1 127 := Nat.mul_pos pos h.1
  have hk := Nat.lt_mul_div_succ 100000000 hm
  have hc : 100000000 ≤ p * d * smallCost p := by
    unfold smallCost
    rw [ite_eq_left (small_included p hp ho)]
    exact le_trans hk.le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p h.2))
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (smallCost p : ℚ)]
  exact_mod_cast hc

private theorem blockCost_sum (a m : ℕ) :
    ∑ p ∈ Ico a (a + m), smallCost p = blockCost a m := by
  induction m with
  | zero => simp [blockCost]
  | succ m ih =>
    rw [Nat.add_succ, sum_Ico_succ_top (Nat.le_add_right a m), ih, blockCost, add_comm]

private theorem small_sum (P : Finset ℕ) (d : ℕ → ℕ)
    (hp : OddPrimes P) (hn : ∀ p ∈ P, 0 < d p) (hpow : ∀ p ∈ P, 2^(d p) % p = 1)
    (hsmall : ∀ p ∈ P, p < 4096) (hval : blockCost 3 4093 = 31929472) :
    (∑ p ∈ P, 1 / ((p : ℚ) * d p)) ≤ 31929472 / 100000000 := by
  have sub : P ⊆ Ico 3 4096 := by
    intro p h
    have h1 := (hp _ h).1.two_le
    have h2 := Nat.odd_iff.mp (hp _ h).2
    exact mem_Ico.mpr ⟨by omega, hsmall p h⟩
  calc
    _ ≤ ∑ p ∈ P, (smallCost p : ℚ) / 100000000 :=
      sum_le_sum fun p h => smallCost_bound p _ (hp p h).1 (hp p h).2 (hn p h) (hpow p h)
    _ ≤ ∑ p ∈ Ico 3 4096, (smallCost p : ℚ) / 100000000 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by
      have eq : ∑ p ∈ Ico 3 4096, smallCost p = 31929472 := (blockCost_sum 3 4093).trans hval
      simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, eq]
      norm_num


theorem reciprocal_squares (S : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hS : ∀ i ∈ S, m < i) : (∑ i ∈ S, 1 / (i : ℚ)^2) ≤ 1 / (m : ℚ) := by
  let N := (S.sup id) + m + 1
  have sub : S ⊆ Ico (m+1) (N+1) := by
    intro i hi
    have he : i ≤ S.sup id := le_sup (f := id) hi
    dsimp [N]
    exact mem_Ico.mpr ⟨hS _ hi, by omega⟩
  let f (n : ℕ) : ℚ := -1 / ((n : ℚ) - 1)
  calc
    _ ≤ ∑ i ∈ Ico (m+1) (N+1), 1 / (i : ℚ)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ i ∈ Ico (m+1) (N+1), (f (i+1) - f i) := by
      apply sum_le_sum
      intro i hi
      have hi' := (mem_Ico.mp hi).1
      have h : (1 : ℚ) < i := by exact_mod_cast (by omega : 1 < i)
      have hi0 : (0 : ℚ) < i - 1 := by linarith
      have hi1 : (0 : ℚ) < i := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub _ (by dsimp [N]; omega)]
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_div, sub_neg_eq_add]
      have h : (0 : ℚ) ≤ 1 / N := by positivity
      linarith

private theorem order_fiber_card (S : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hp : OddPrimes S) (hbig : ∀ p ∈ S, 4096 ≤ p)
    (he : ∀ p ∈ S, 2^d % p = 1) : 12 * S.card ≤ d := by
  have h2 : 1 < (2 : ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have hprod : ∏ p ∈ S, p ∣ 2^d - 1 := by
    refine prod_primes_dvd _ (fun p h => (hp _ h).1.prime) ?_
    intro p h
    refine (Nat.modEq_iff_dvd' h2.le).mp ?_
    exact (show 1 % p = 2^d % p by rw [he p h, Nat.mod_eq_of_lt (hp _ h).1.one_lt])
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ S, (4096 : ℕ) := by rw [pow_mul, prod_const]; rfl
    _ ≤ ∏ p ∈ S, p := prod_le_prod hbig
    _ ≤ 2^d - 1 := Nat.le_of_dvd (by omega) hprod
    _ ≤ _ := Nat.sub_le _ _

private theorem sqrt_fiber_card (S : Finset ℕ) (r : ℕ)
    (hp : OddPrimes S) (hr : ∀ p ∈ S, Nat.sqrt p = r) : S.card ≤ r+1 := by
  have bounds (p : ℕ) (h : p ∈ S) : r*r ≤ p ∧ p < (r+1)*(r+1) := by
    rw [← hr p h]
    exact ⟨Nat.sqrt_le p, Nat.lt_succ_sqrt p⟩
  have sub : S.card ≤ (Ico (r*r/2) (r*r/2+r+1)).card := by
    refine card_le_card_of_injOn (fun p : ℕ => p/2) ?_ ?_
    · intro p h
      have hb := bounds p h
      have he : (r+1)*(r+1) = r*r + 2*r + 1 := by ring
      exact mem_Ico.mpr (by dsimp; omega)
    · intro p h q k he
      have hp' := Nat.odd_iff.mp (hp p h).2
      have hq' := Nat.odd_iff.mp (hp q k).2
      dsimp at he
      omega
  rw [Nat.card_Ico] at sub
  omega


/-- A large period pays for the number of odd integers in the square-root interval. -/
private theorem large_order_sum (P : Finset ℕ) (d : ℕ → ℕ) (hp : OddPrimes P)
    (hbig : ∀ p ∈ P, 4096 ≤ p) (hl : ∀ p ∈ P, 2 * Nat.sqrt p ≤ d p) :
    (∑ p ∈ P, 1 / ((p : ℚ) * d p)) ≤ (65 / 128) * (1 / 63) := by
  let S := P.image Nat.sqrt
  have hr : ∀ r ∈ S, 63 < r := by
    intro r h
    obtain ⟨p, ph, rfl⟩ := mem_image.mp h
    exact (show 64 ≤ Nat.sqrt p from Nat.le_sqrt.mpr (hbig p ph))
  rw [← sum_fiberwise_of_maps_to (s := P) (t := S) (g := Nat.sqrt)
    (fun _ h => mem_image_of_mem _ h)]
  calc
    _ ≤ ∑ r ∈ S, (65 / 128) * (1 / (r : ℚ)^2) := by
      apply sum_le_sum
      intro r h
      have lo : (64 : ℚ) ≤ r := by exact_mod_cast (show 64 ≤ r from hr _ h)
      have rl : (0 : ℚ) < r := by linarith
      let T := P.filter (fun p => Nat.sqrt p = r)
      have tc := sqrt_fiber_card T r (fun _ m => hp _ (mem_filter.mp m).1)
        (fun _ m => (mem_filter.mp m).2)
      have tc' : (T.card : ℚ) ≤ r + (1 : ℚ) := by exact_mod_cast tc
      calc
        _ ≤ ∑ _p ∈ T, 1 / ((r : ℚ)^2 * (2 * r)) := by
          apply sum_le_sum
          intro p hmem
          obtain ⟨ph, pr⟩ := mem_filter.mp hmem
          have hi : r^2 ≤ p := by rw [← pr, pow_two]; exact Nat.sqrt_le _
          have hj : 2*r ≤ d p := by rw [← pr]; exact hl p ph
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.mul_le_mul hi hj
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          field_simp
          linarith
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_squares S 63 (by decide) hr) (by norm_num)

private theorem sparse_order_fiber (S : Finset ℕ) (d : ℕ → ℕ) (i : ℕ)
    (hi : 0 < i) (hp : OddPrimes S) (he : ∀ p ∈ S, d p = i)
    (hbig : ∀ p ∈ S, 4096 ≤ p) (hpow : ∀ p ∈ S, 2^(d p) % p = 1)
    (hs : ∀ p ∈ S, d p < 2 * Nat.sqrt p) :
    (∑ p ∈ S, 1 / ((p : ℚ) * d p)) ≤
    if i ≤ 128 then (1 : ℚ) / (12 * 4096) else (1 / 3) * (1 / (i : ℚ)^2) := by
  have tc : 12 * S.card ≤ i :=
    order_fiber_card S i hi hp hbig (fun p h => by rw [← he p h]; exact hpow _ h)
  have tc' : 12 * (S.card : ℚ) ≤ i := by exact_mod_cast tc
  have ip : (0 : ℚ) < i := by exact_mod_cast hi
  split
  · calc
      _ ≤ ∑ _p ∈ S, 1 / (4096 * (i : ℚ)) := by
        apply sum_le_sum
        intro p h
        rw [he _ h]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.mul_le_mul_right i (hbig _ h)
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; field_simp; linarith
  · calc
      _ ≤ ∑ _p ∈ S, 4 / (i : ℚ)^3 := by
        apply sum_le_sum
        intro p h
        have h1 := hs _ h
        rw [he _ h] at h1 ⊢
        have h2 : i^2 ≤ 4*p := by
          calc
            _ ≤ (2 * p.sqrt)^2 := Nat.pow_le_pow_left h1.le _
            _ = 4 * (p.sqrt * p.sqrt) := by ring
            _ ≤ 4*p := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
        have h3 : (i : ℚ)^2 ≤ 4*p := by exact_mod_cast h2
        have ppos := (hp p h).1.pos
        field_simp
        linarith
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; field_simp; linarith

/-- Small orders at large primes. Above period 128 the square bound is stronger. -/
private theorem sparse_order_sum (P : Finset ℕ) (d : ℕ → ℕ) (hp : OddPrimes P)
    (hd : ∀ p ∈ P, 0 < d p) (hbig : ∀ p ∈ P, 4096 ≤ p)
    (hpow : ∀ p ∈ P, 2^(d p) % p = 1) (hs : ∀ p ∈ P, d p < 2 * Nat.sqrt p) :
    (∑ p ∈ P, 1 / ((p : ℚ) * d p)) ≤ 128 / (12 * 4096) + (1/3) * (1/128) := by
  let S := P.image d
  have hS : ∀ i ∈ S, 0 < i := by
    intro i hi
    obtain ⟨p, pm, rfl⟩ := mem_image.mp hi
    exact hd _ pm
  rw [← sum_fiberwise_of_maps_to (s := P) (t := S) (g := d)
    (fun _ h => mem_image_of_mem _ h)]
  calc
    _ ≤ ∑ i ∈ S, if i ≤ 128 then (1 : ℚ) / (12 * 4096) else (1 / 3) * (1 / (i : ℚ)^2) := by
      apply sum_le_sum
      intro i im
      apply sparse_order_fiber _ _ _ (hS _ im)
      · exact fun p h => hp _ (mem_filter.mp h).1
      · exact fun p h => (mem_filter.mp h).2
      · exact fun p h => hbig _ (mem_filter.mp h).1
      · exact fun p h => hpow _ (mem_filter.mp h).1
      · exact fun p h => hs _ (mem_filter.mp h).1
    _ ≤ _ := by
      rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ 128)]
      apply add_le_add
      · have sub : S.filter (fun i => i ≤ 128) ⊆ Ico 1 129 := by
          intro i h
          obtain ⟨h, hi⟩ := mem_filter.mp h
          exact mem_Ico.mpr ⟨hS _ h, by omega⟩
        calc
          _ ≤ ∑ _i ∈ Ico 1 129, (1 : ℚ) / (12 * 4096) := by
            apply le_trans (b := ∑ _i ∈ S.filter (fun i => i ≤ 128), (1 : ℚ)/(12 * 4096))
            · apply sum_le_sum
              intro i h
              rw [ite_eq_left (mem_filter.mp h).2]
            · exact sum_le_sum_of_subset_of_nonneg sub (by intros; norm_num)
          _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico]; norm_num
      · apply le_trans (b := ∑ i ∈ S.filter (fun i => ¬ i ≤ 128), (1/3) * (1 / (i : ℚ)^2))
        · apply sum_le_sum
          intro i h
          rw [ite_eq_right (mem_filter.mp h).2]
        · rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact reciprocal_squares _ 128 (by decide) fun _ h => lt_of_not_ge (mem_filter.mp h).2


private theorem weighted_bound_aux (P : Finset ℕ) (d : ℕ → ℕ) (hp : OddPrimes P)
    (hd : ∀ p ∈ P, 0 < d p) (he : ∀ p ∈ P, 2^(d p) % p = 1)
    (hval : blockCost 3 4093 = 31929472) :
    (∑ p ∈ P, 1 / ((p : ℚ) * d p)) < 333 / 1000 := by
  let B := P.filter (fun p => ¬ p < 4096)
  have hb : ∀ p ∈ B, 4096 ≤ p := fun _ h => le_of_not_gt (mem_filter.mp h).2
  have sub : B ⊆ P := filter_subset _ _
  rw [← sum_filter_add_sum_filter_not P (fun p => p < 4096)]
  change _ + (∑ p ∈ B, 1 / ((p : ℚ) * d p)) < _
  rw [← sum_filter_add_sum_filter_not B (fun p => 2 * Nat.sqrt p ≤ d p)]
  have s1 := small_sum (P.filter (fun p => p < 4096)) d
    (fun _ h => hp _ (mem_filter.mp h).1) (fun _ h => hd _ (mem_filter.mp h).1)
    (fun _ h => he _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2) hval
  have s2 := large_order_sum (B.filter (fun p => 2 * Nat.sqrt p ≤ d p)) d
    (fun _ h => hp _ (sub (mem_filter.mp h).1)) (fun _ h => hb _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have s3 := sparse_order_sum (B.filter (fun p => ¬ 2 * Nat.sqrt p ≤ d p)) d
    (fun _ h => hp _ (sub (mem_filter.mp h).1)) (fun _ h => hd _ (sub (mem_filter.mp h).1))
    (fun _ h => hb _ (mem_filter.mp h).1) (fun _ h => he _ (sub (mem_filter.mp h).1))
    (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  exact lt_of_le_of_lt (add_le_add s1 (add_le_add s2 s3)) (by norm_num)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem lookup_sum : blockCost 3 4093 = 31929472 := by
  decide +kernel

/-- Uniform mass bound, with no assumptions about Wieferich primes.
In particular one can take d to be the multiplicative order modulo p. -/
theorem prime_period_weight_lt (P : Finset ℕ) (d : ℕ → ℕ) (hp : OddPrimes P)
    (hd : ∀ p ∈ P, 0 < d p) (he : ∀ p ∈ P, 2^(d p) ≡ 1 [MOD p]) :
    (∑ p ∈ P, 1 / ((p : ℚ) * d p)) < 333 / 1000 := by
  apply weighted_bound_aux P d hp hd _ lookup_sum
  intro p h
  exact (show 2^(d p) % p = 1 % p from he _ h).trans (Nat.mod_eq_of_lt (hp p h).1.one_lt)

#print axioms reciprocal_squares
#print axioms prime_period_weight_lt

end Erdos11
