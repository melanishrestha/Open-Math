module

public import Gap
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Minimal covers for arbitrarily many powers

A prime indispensable on one coordinate line forces a positive small gap
in an exponent system on the other primes. Thus a lower bound on positive
gaps, with the order cutoff varying, keeps the primes of all minimal covers
in one finite set. A CRT argument then rules out all covers at large arity.
These are finite implications. No estimate for gaps is assumed as a fact.
-/

@[expose] public section

open Finset
namespace Erdos11

def powerSum {k : ℕ} (e : Fin k → ℕ) : ℕ := ∑ i, 2 ^ e i

/-- There is a prime-square hit at every ordered tuple of k exponents. -/
def tupleCover (k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  SquareCover (@powerSum k) P r

/-- Every prime in the cover is indispensable. -/
def minimalTupleCover (k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  tupleCover k P r ∧ ∀ p ∈ P, ¬tupleCover k (P.erase p) r

/-- The lower bound is required only at strictly positive gaps. The cutoff T
limits every order in the system. -/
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

/-- Any additional class which completes an incomplete system has a period
dividing the old period, and is at least as large as the uncovered part. -/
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

/-- An indispensable prime on a tuple cover forces a positive gap involving
only other primes of this cover. The bound does not depend on the arity. -/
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

/-- If strictly positive gaps on small orders are large enough, the maximum
order is bounded simultaneously in all minimal covers of positive arity. -/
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


/-- A fixed finite set of primes suffices for all minimal tuple covers,
conditional only on the order-dependent threshold. -/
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

/-- The initial interval of sums has length 2^(k+1)-1-k. Repetitions
and zero exponents are allowed. -/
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

/-- A tuple cover must use a large product of prime squares. The bound
applies directly to its own targets, without changing them. -/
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


/-- Above one common arity there is no tuple cover, assuming the gap
threshold. The arity is uniform in both the primes and their targets. -/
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
