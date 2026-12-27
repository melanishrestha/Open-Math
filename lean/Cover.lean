module

public import Erdos11
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite square obstructions and arithmetic progressions

We characterize progressions with no representation as a squarefree number
plus one of a family of shifts. For one and two powers we relate odd progressions
of exceptions to finite covers, including exponent zero in both problems.
This file leaves the existence of such covers undecided. Separately, any finite set of shifts
can be excluded while prescribing one successful shift outside the set.
-/

@[expose] public section

open Filter
namespace Erdos11

variable {ι : Type*}

/-- Each shift matches one of the prescribed residues. -/
def SquareCover (f : ι → ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ i, ∃ p ∈ P, f i ≡ r p [MOD p ^ 2]

def OddPrimes (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p ∧ Odd p

/-- No representation by a squarefree natural number and one of the shifts. -/
def Avoids (f : ι → ℕ) (n : ℕ) : Prop :=
  ∀ i k, Squarefree k → n ≠ k + f i

/-- Exponent classes for a finite covering system in the one-power problem. -/
def ExponentCover (P : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD orderOf (2 : ZMod (p ^ 2))]

private theorem excludes_shift {s n : ℕ}
    (h : ∃ p : ℕ, p.Prime ∧ s ≡ n [MOD p ^ 2]) :
    ∀ k : ℕ, Squarefree k → n ≠ k + s := by
  intro k hk he
  obtain ⟨p, hp, heq⟩ := h
  rw [he, Nat.right_modEq_add_iff, pow_two] at heq
  exact Nat.squarefree_iff_prime_squarefree.mp hk p hp heq

private theorem avoids_of_match {f : ι → ℕ} {n : ℕ}
    (h : ∀ i, ∃ p : ℕ, p.Prime ∧ f i ≡ n [MOD p ^ 2]) : Avoids f n :=
  fun i => excludes_shift (h i)

/-- The step is explicit. The extra factor four lets us choose the initial
residue to be one modulo four, independently of the given odd primes. -/
theorem square_cover_progression {f : ι → ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : SquareCover f P r) :
    let d := 4 * ∏ p ∈ P, p ^ 2
    ∃ a < d, a ≡ 1 [MOD 4] ∧ ∀ t : ℕ, Odd (a + d * t) ∧ Avoids f (a + d * t) := by
  let Q := insert 2 P
  let b := fun p => if p = 2 then 1 else r p
  have hprime (p : ℕ) (h : p ∈ Q) : p.Prime := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Nat.prime_two
    · exact (hp p h).1
  have hn (p : ℕ) (h : p ∈ Q) : p ^ 2 ≠ 0 := pow_ne_zero _ (hprime p h).ne_zero
  have hcop : Set.Pairwise (Q : Set ℕ) (fun p q => (p ^ 2).Coprime (q ^ 2)) :=
    fun p h q k ne => Nat.coprime_pow_primes 2 2 (hprime p h) (hprime q k) ne
  let a := Nat.chineseRemainderOfFinset b (fun p => p ^ 2) Q hn hcop
  have hne (p : ℕ) (h : p ∈ P) : p ≠ 2 := by
    have ho := Nat.odd_iff.mp (hp p h).2
    omega
  have hprod : (∏ p ∈ Q, p ^ 2) = 4 * ∏ p ∈ P, p ^ 2 :=
    Finset.prod_insert (f := fun p : ℕ => p ^ 2) (fun h => hne 2 h rfl)
  dsimp only
  rw [← hprod]
  refine ⟨a, Nat.chineseRemainderOfFinset_lt_prod b _ hn hcop,
    a.prop 2 (Finset.mem_insert_self ..), ?_⟩
  intro t
  have ha (p : ℕ) (h : p ∈ Q) : a.val + (∏ q ∈ Q, q ^ 2) * t ≡ b p [MOD p ^ 2] := by
    have he : a.val + (∏ q ∈ Q, q ^ 2) * t ≡ a.val [MOD ∏ q ∈ Q, q ^ 2] :=
      Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    exact (he.of_dvd (Finset.dvd_prod_of_mem (fun q => q ^ 2) h)).trans (a.prop p h)
  constructor
  · have h := ha 2 (Finset.mem_insert_self ..)
    exact Nat.odd_iff.mpr (h.of_dvd (by decide : 2 ∣ (2 : ℕ)^2))
  · apply avoids_of_match
    intro i
    obtain ⟨p, h, he⟩ := hc i
    have hr := ha p (Finset.mem_insert_of_mem h)
    rw [show b p = r p from ite_eq_right (hne p h)] at hr
    exact ⟨p, (hp p h).1, he.trans hr.symm⟩

/-- Every finite cover gives arbitrarily large odd exceptions. -/
theorem square_cover_frequently {f : ι → ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : SquareCover f P r) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ Avoids f n := by
  obtain ⟨a, ha, _, h⟩ := square_cover_progression hp hc
  refine frequently_atTop.mpr fun N => ⟨_, ?_, h N⟩
  exact (Nat.le_mul_of_pos_left N (Nat.zero_lt_of_lt ha)).trans (Nat.le_add_left ..)

private theorem two_finite_order {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    IsOfFinOrder (2 : ZMod (p ^ 2)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hu := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr (ho.coprime_two_left.pow_right 2)
  rw [Nat.cast_ofNat] at hu
  exact hu.isOfFinOrder

/-- The order is the exact period of equality of these powers, including at zero. -/
theorem pow_two_modEq_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) (i j : ℕ) :
    2 ^ i ≡ 2 ^ j [MOD p ^ 2] ↔ i ≡ j [MOD orderOf (2 : ZMod (p ^ 2))] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (two_finite_order hp ho).pow_eq_pow_iff_modEq

/-- The least common multiple of the orders for the chosen primes. -/
noncomputable def coverPeriod (P : Finset ℕ) : ℕ :=
  P.lcm (fun p => orderOf (2 : ZMod (p ^ 2)))

private theorem cover_period_pos {P : Finset ℕ} (hp : OddPrimes P) : 0 < coverPeriod P :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun p h =>
    (two_finite_order (hp p h).1 (hp p h).2).orderOf_pos.ne')

private theorem order_dvd_period {P : Finset ℕ} {p : ℕ} (h : p ∈ P) :
    orderOf (2 : ZMod (p ^ 2)) ∣ coverPeriod P :=
  Finset.dvd_lcm (f := fun q => orderOf (2 : ZMod (q ^ 2))) h

private theorem positive_representative {L : ℕ} (hL : 0 < L) (j : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ j ≡ i [MOD L] := by
  by_cases h : j % L = 0
  · exact ⟨L, hL, le_rfl, (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h)).trans
      Nat.modulus_modEq_zero.symm⟩
  · exact ⟨j % L, Nat.one_le_iff_ne_zero.mpr h, (Nat.mod_lt j hL).le, (Nat.mod_modEq ..).symm⟩

/-- Testing one full period of positive exponents suffices for all natural
exponents. Its last element also tests the residue of zero. -/
theorem exponent_cover_iff_period {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ) :
    ExponentCover P c ↔ ∀ j : ℕ, 1 ≤ j → j ≤ coverPeriod P →
      ∃ p ∈ P, j ≡ c p [MOD orderOf (2 : ZMod (p ^ 2))] := by
  refine ⟨fun h j _ _ => h j, fun h j => ?_⟩
  obtain ⟨i, hi, hL, he⟩ := positive_representative (cover_period_pos hp) j
  obtain ⟨p, hm, hr⟩ := h i hi hL
  exact ⟨p, hm, (he.of_dvd (order_dvd_period hm)).trans hr⟩

/-- For two powers one can test a finite square of positive exponents. -/
theorem two_cover_iff_period {P : Finset ℕ} (hp : OddPrimes P) (r : ℕ → ℕ) :
    SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r ↔
      ∀ i j : ℕ, 1 ≤ i → i ≤ coverPeriod P → 1 ≤ j → j ≤ coverPeriod P →
        ∃ p ∈ P, 2 ^ i + 2 ^ j ≡ r p [MOD p ^ 2] := by
  refine ⟨fun h i j _ _ _ _ => h (i, j), ?_⟩
  rintro h ⟨i, j⟩
  obtain ⟨a, ha, hA, hi⟩ := positive_representative (cover_period_pos hp) i
  obtain ⟨b, hb, hB, hj⟩ := positive_representative (cover_period_pos hp) j
  obtain ⟨p, hm, he⟩ := h a b ha hA hb hB
  have conv := pow_two_modEq_iff (hp p hm).1 (hp p hm).2
  have hia := (conv i a).mpr (hi.of_dvd (order_dvd_period hm))
  have hjb := (conv j b).mpr (hj.of_dvd (order_dvd_period hm))
  exact ⟨p, hm, (hia.add hjb).trans he⟩

/-- A prime with an unused residue may be assigned any exponent class. -/
theorem square_cover_iff_exponent_cover {P : Finset ℕ} (hp : OddPrimes P) :
    (∃ r, SquareCover (fun j : ℕ => 2 ^ j) P r) ↔ ∃ c, ExponentCover P c := by
  constructor
  · rintro ⟨r, hr⟩
    classical
    let c (p : ℕ) := if h : ∃ j : ℕ, 2 ^ j ≡ r p [MOD p ^ 2] then h.choose else 0
    refine ⟨c, fun j => ?_⟩
    obtain ⟨p, h, he⟩ := hr j
    have hex : ∃ i : ℕ, 2 ^ i ≡ r p [MOD p ^ 2] := ⟨j, he⟩
    refine ⟨p, h, (pow_two_modEq_iff (hp p h).1 (hp p h).2 j (c p)).mp ?_⟩
    exact he.trans (by simpa only [c, dite_eq_left hex] using hex.choose_spec.symm)
  · rintro ⟨c, hc⟩
    refine ⟨fun p => 2 ^ c p, fun j => ?_⟩
    obtain ⟨p, h, he⟩ := hc j
    exact ⟨p, h, (pow_two_modEq_iff (hp p h).1 (hp p h).2 j (c p)).mpr he⟩

private theorem avoids_one_iff (n : ℕ) :
    Avoids (fun j : ℕ => 2 ^ j) n ↔ ¬One n := by
  constructor
  · rintro h ⟨k, j, hk, he⟩
    exact h j k hk he
  · exact fun h j k hk he => h ⟨k, j, hk, he⟩

private theorem avoids_two_iff (n : ℕ) :
    Avoids (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) n ↔ ¬Two n := by
  constructor
  · rintro h ⟨k, i, j, hk, he⟩
    exact h (i, j) k hk (he.trans (Nat.add_assoc ..))
  · rintro h ⟨i, j⟩ k hk he
    exact h ⟨k, i, j, hk, he.trans (Nat.add_assoc ..).symm⟩

/-- A finite exponent cover contradicts the eventual assertion, with zero allowed. -/
theorem not_erdos_11_of_cover {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) : ¬erdos_11 := by
  obtain ⟨r, hr⟩ := (square_cover_iff_exponent_cover hp).mpr ⟨c, hc⟩
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨n, hn, ho, ha⟩ := frequently_atTop.mp (square_cover_frequently hp hr) N
  exact (avoids_one_iff n).mp ha (hN n hn ho)

/-- Both exponents may be zero or coincide. -/
theorem two_cover_frequently {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ¬ Two n := by
  exact (square_cover_frequently hp hc).mono fun n h => ⟨h.1, (avoids_two_iff n).mp h.2⟩

/-! ## Squarefree representatives without a prime distribution theorem -/

/-- Beyond one common cutoff, a prime's residue class contains arbitrarily large
primes. There are only finitely many classes, so we can discard all the primes
in classes with bounded prime representatives. -/
private theorem recurring_classes {q : ℕ} (hq : 0 < q) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∀ N : ℕ, ∃ l : ℕ, l.Prime ∧ N < l ∧ l ≡ p [MOD q] := by
  classical
  let hasPrime (r N : ℕ) := ∃ l : ℕ, l.Prime ∧ N < l ∧ l ≡ r [MOD q]
  have cutoff (r : ℕ) : ∃ b : ℕ, hasPrime r b → ∀ N, hasPrime r N := by
    by_cases h : ∀ N, hasPrime r N
    · exact ⟨0, fun _ => h⟩
    obtain ⟨b, hb⟩ := not_forall.mp h
    exact ⟨b, fun h' => (hb h').elim⟩
  let b (r : ℕ) := (cutoff r).choose
  refine ⟨(Finset.range q).sup b, fun p hp h N => ?_⟩
  have hsmall : b (p % q) < p :=
    lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt _ hq))) h
  obtain ⟨l, hl, hN, he⟩ :=
    (cutoff (p % q)).choose_spec ⟨p, hp, hsmall, (Nat.mod_modEq p q).symm⟩ N
  exact ⟨l, hl, hN, he.trans (Nat.mod_modEq p q)⟩

/-- Replace prime factors one at a time by fresh primes in the same residue
classes. The accumulator `u` keeps the chosen factors distinct. -/
private theorem replace_factors {q B : ℕ}
    (hB : ∀ p : ℕ, p.Prime → B < p → ∀ N : ℕ, ∃ l : ℕ, l.Prime ∧ N < l ∧ l ≡ p [MOD q])
    (N m : ℕ) (hm : 0 < m) (hlarge : ∀ p : ℕ, p.Prime → p ∣ m → B < p)
    (u : ℕ) (hu : Squarefree u) :
    ∃ k : ℕ, Squarefree (u * k) ∧ k ≡ m [MOD q] ∧ (m ≠ 1 → N < k) := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases hone : m = 1
    · subst m
      exact ⟨1, by simpa only [mul_one] using hu, Nat.ModEq.refl _, fun h => (h rfl).elim⟩
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hone
    obtain ⟨l, hl, hbig, hlp⟩ := hB p hp (hlarge p hp hpm) (max u N)
    have hcop : u.Coprime l :=
      (hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hu.ne_zero) (lt_of_le_of_lt (le_max_left ..) hbig))).symm
    have hul := (Nat.squarefree_mul hcop).mpr ⟨hu, (Nat.prime_iff.mp hl).squarefree⟩
    obtain ⟨k, hk, hke, _⟩ := ih (m / p) (Nat.div_lt_self hm hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos)
      (fun r hr hd => hlarge r hr (hd.trans (Nat.div_dvd_of_dvd hpm))) (u * l) hul
    refine ⟨l * k, by rwa [← mul_assoc], ?_, fun _ => ?_⟩
    · simpa only [Nat.mul_div_cancel' hpm] using hlp.mul hke
    · have hkpos := Nat.pos_of_ne_zero hk.of_mul_right.ne_zero
      exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right ..) hbig) (Nat.le_mul_of_pos_right l hkpos)

/-- First avoid all small primes by CRT, then replace the remaining factors. -/
private theorem lift_unit_class {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (u : ℕ) (hu : Squarefree u) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ Squarefree (u * k) ∧ k ≡ a [MOD q] := by
  obtain ⟨B, hB⟩ := recurring_classes hq
  let S := (Finset.range (B + 1)).filter (fun p => p.Prime ∧ ¬p ∣ q)
  let D := ∏ p ∈ S, p
  have hD : 0 < D := Finset.prod_pos fun p h => (Finset.mem_filter.mp h).2.1.pos
  have hcop : q.Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨_, hp, hd⟩ := Finset.mem_filter.mp h
    exact (hp.coprime_iff_not_dvd.mpr hd).symm
  obtain ⟨y, hyq, hyD⟩ := Nat.chineseRemainder hcop a 1
  let m := y + q * D * 2
  have hm : 1 < m :=
    lt_of_lt_of_le (by decide : 1 < 2)
      ((Nat.le_mul_of_pos_left 2 (Nat.mul_pos hq hD)).trans (Nat.le_add_left ..))
  have hey : m ≡ y [MOD q * D] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  have heq : m ≡ a [MOD q] := (hey.of_dvd (dvd_mul_right ..)).trans hyq
  have heD : m ≡ 1 [MOD D] := (hey.of_dvd (dvd_mul_left ..)).trans hyD
  have hlarge (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : B < p := by
    by_contra! h
    have hn : ¬p ∣ q := fun hq' => hp.ne_one
      ((ha.of_dvd_left ((heq.dvd_iff hq').mp hd)).eq_one_of_dvd hq')
    have hs : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hn⟩
    have hdD : p ∣ D := Finset.dvd_prod_of_mem (fun p => p) hs
    exact hp.not_dvd_one ((heD.dvd_iff hdD).mp hd)
  obtain ⟨k, hk, he, h⟩ := replace_factors hB N m (by omega) hlarge u hu
  exact ⟨k, h hm.ne', hk, he.trans heq⟩

/-- A residue class contains arbitrarily large squarefree numbers exactly when
its greatest common divisor with the modulus is squarefree. -/
theorem squarefree_residue_iff (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ a [MOD d]) ↔ Squarefree (a.gcd d) := by
  constructor
  · intro h
    obtain ⟨k, _, hk, he⟩ := frequently_atTop.mp h 0
    rw [← he.gcd_eq]
    exact hk.squarefree_of_dvd (Nat.gcd_dvd_left ..)
  · intro hs
    refine frequently_atTop.mpr fun N => ?_
    let g := a.gcd d
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
    have hq : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right ..)) hg
    obtain ⟨k, hN, hk, he⟩ :=
      lift_unit_class hq (Nat.coprime_div_gcd_div_gcd hg) g hs N
    refine ⟨g * k, hN.le.trans (Nat.le_mul_of_pos_left k hg), hk, ?_⟩
    have ha : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hm : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    simpa only [g, ha, hm] using he.mul_left' g

/-- Exact criterion for a fixed progression. The prime may depend on the
shift, but its square must divide the step. This theorem allows the prime two. -/
theorem avoids_progression_iff (f : ι → ℕ) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (∀ t : ℕ, Avoids f (a + d * t)) ↔
      ∀ i, ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ d ∧ f i ≡ a [MOD p ^ 2] := by
  constructor
  · intro h i
    -- Choose a nonnegative representative of a minus the shift.
    let z := a + d * f i - f i
    have hz : z + f i ≡ a [MOD d] := by
      have hle := (Nat.le_mul_of_pos_left (f i) hd).trans (Nat.le_add_left (d * f i) a)
      rw [show z + f i = a + d * f i from Nat.sub_add_cancel hle]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    have hn : ¬ Squarefree (z.gcd d) := by
      intro hs
      obtain ⟨k, hk, hsq, heq⟩ := frequently_atTop.mp ((squarefree_residue_iff z hd).mpr hs) a
      have he := (heq.add_right (f i)).trans hz
      obtain ⟨t, ht⟩ :=
        (Nat.modEq_iff_exists_eq_add (show a ≤ k + f i by omega)).mp he.symm
      exact h t i k hsq ht.symm
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨p, hp, hpg⟩ := hn
    rw [← pow_two] at hpg
    have hpd := hpg.trans (Nat.gcd_dvd_right z d)
    have hpz := hpg.trans (Nat.gcd_dvd_left z d)
    exact ⟨p, hp, hpd, (Nat.right_modEq_add_iff.mpr hpz).trans (hz.of_dvd hpd)⟩
  · intro h t
    apply avoids_of_match
    intro i
    obtain ⟨p, hp, hd, he⟩ := h i
    have ha : a ≡ a + d * t [MOD d] := Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
    exact ⟨p, hp, he.trans (ha.of_dvd hd)⟩

/-! ## Odd progressions for one or two powers -/

/-- It suffices that each shift have an even representative modulo any finite
list of odd prime squares. This rules out a contribution from the prime two. -/
private theorem odd_progression_iff_cover (f : ι → ℕ)
    (lift : ∀ P : Finset ℕ, OddPrimes P → ∀ i, ∃ j,
      Even (f j) ∧ ∀ p ∈ P, f i ≡ f j [MOD p ^ 2]) :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a + d * t) ∧ Avoids f (a + d * t)) ↔
      ∃ P, OddPrimes P ∧ ∃ r, SquareCover f P r := by
  constructor
  · rintro ⟨a, d, hd, h⟩
    have ha : Odd a := by simpa using (h 0).1
    have hw := (avoids_progression_iff f a hd).mp fun t => (h t).2
    let P := d.primeFactors.filter (fun p => Odd p ∧ p ^ 2 ∣ d)
    have hp : OddPrimes P := by
      intro p h
      obtain ⟨hp, ho, _⟩ := Finset.mem_filter.mp h
      exact ⟨Nat.prime_of_mem_primeFactors hp, ho⟩
    refine ⟨P, hp, fun _ => a, fun i => ?_⟩
    obtain ⟨j, hj, he⟩ := lift P hp i
    obtain ⟨p, hprime, hdvd, hmatch⟩ := hw j
    have ho : Odd p := by
      apply hprime.odd_of_ne_two
      rintro rfl
      exact (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha))
        ((hmatch.dvd_iff (by decide : 2 ∣ (2 : ℕ)^2)).mp hj.two_dvd)
    have hm : p ∈ P := by
      have hpd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpd, hd.ne'⟩, ho, hdvd⟩
    exact ⟨p, hm, (he p hm).trans hmatch⟩
  · rintro ⟨P, hp, r, hr⟩
    obtain ⟨a, ha, _, h⟩ := square_cover_progression hp hr
    exact ⟨a, _, Nat.zero_lt_of_lt ha, h⟩

/-- A positive simultaneous period permits replacing zero by a positive
exponent while preserving all prescribed congruences at odd primes. -/
private theorem common_period {P : Finset ℕ} (hp : OddPrimes P) :
    ∃ L : ℕ, 0 < L ∧ ∀ p ∈ P, ∀ j : ℕ, 2 ^ j ≡ 2 ^ (j + L) [MOD p ^ 2] := by
  refine ⟨coverPeriod P, cover_period_pos hp, fun p h j => ?_⟩
  apply (pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr
  exact Nat.left_modEq_add_iff.mpr (order_dvd_period h)

/-- An entire odd progression of one-power exceptions exists exactly when
one exponent class per prime in some finite set of odd primes covers ℕ. -/
theorem one_progression_iff :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a + d * t) ∧ ¬ One (a + d * t)) ↔
      ∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c := by
  simp only [← avoids_one_iff]
  rw [odd_progression_iff_cover]
  · exact exists_congr fun _ =>
      and_congr_right fun hp => square_cover_iff_exponent_cover hp
  · intro P hp i
    obtain ⟨L, hL, h⟩ := common_period hp
    exact ⟨i + L, even_two.pow_of_ne_zero (by omega), fun p hm => h p hm i⟩

/-- In the two-power problem the same characterization uses one residue
for the sum per prime. Both exponents range independently over ℕ. -/
theorem two_progression_iff :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a + d * t) ∧ ¬ Two (a + d * t)) ↔
      ∃ P, OddPrimes P ∧ ∃ r, SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r := by
  simp only [← avoids_two_iff]
  apply odd_progression_iff_cover
  rintro P hp ⟨i, j⟩
  obtain ⟨L, hL, h⟩ := common_period hp
  have hev (k : ℕ) : Even (2 ^ (k + L) : ℕ) := even_two.pow_of_ne_zero (by omega)
  exact ⟨(i + L, j + L), (hev i).add (hev j), fun p hm => (h p hm i).add (h p hm j)⟩

/-! ## Prescribing a successful shift and finitely many failures -/

/-- Extend the congruences on the intended squarefree summand. At each new
shift choose a prime larger than both shifts and the old modulus. The new
constraint excludes that shift without introducing a forced square divisor. -/
private theorem prescribe_residue (S : Finset ℕ) (T : ℕ) (hT : T ∉ S) :
    ∃ a d : ℕ, 0 < d ∧ Squarefree (a.gcd d) ∧ ∀ k : ℕ, k ≡ a [MOD d] →
      Odd (k + T) ∧ ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ s ≡ k + T [MOD p ^ 2] := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨T + 1, 2, by decide, Nat.squarefree_two.squarefree_of_dvd (Nat.gcd_dvd_right ..),
      fun k hk => ⟨?_, by simp⟩⟩
    rw [Nat.ModEq] at hk
    rw [Nat.odd_iff]
    omega
  | insert s S _ ih =>
    have hne : T ≠ s := fun h => hT (Finset.mem_insert.mpr (Or.inl h))
    obtain ⟨a, d, hd, hg, h⟩ := ih (fun h => hT (Finset.mem_insert_of_mem h))
    obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (d + s + T + 1)
    have hcop := (Nat.coprime_of_lt_prime hd.ne' (by omega : d < p) hp).symm.pow_right 2
    let z := s + p ^ 2 - T
    have hz : z + T ≡ s [MOD p ^ 2] := by
      have hle := Nat.le_self_pow (by decide : 2 ≠ 0) p
      rw [show z + T = s + p ^ 2 from Nat.sub_add_cancel (by omega : T ≤ s + p ^ 2)]
      exact Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    obtain ⟨x, hxa, hxz⟩ := Nat.chineseRemainder hcop a z
    have hxs := (hxz.add_right T).trans hz
    have hpx : p.Coprime x := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hdvd
      have hxp : x + T ≡ T [MOD p] := Nat.add_modEq_right_iff.mpr hdvd
      have he := hxp.symm.trans (hxs.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)))
      exact hne (he.eq_of_lt_of_lt (by omega) (by omega))
    refine ⟨x, d * p ^ 2, Nat.mul_pos hd (Nat.pow_pos hp.pos), ?_, ?_⟩
    · rwa [(hpx.pow_left 2).gcd_mul_right_cancel_right d, hxa.gcd_eq]
    · intro k hk
      obtain ⟨ho, hw⟩ := h k ((hk.of_dvd (dvd_mul_right ..)).trans hxa)
      refine ⟨ho, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨p, hp, (((hk.of_dvd (dvd_mul_left ..)).add_right T).trans hxs).symm⟩
      · exact hw t ht

/-- A prescribed shift succeeds at arbitrarily large odd inputs where all
other shifts in a finite list fail. The target may itself be odd. -/
theorem prescribed_shift_frequently (S : Finset ℕ) (T : ℕ) (hT : T ∉ S) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k : ℕ, Squarefree k ∧ n = k + T) ∧
      ∀ s ∈ S, ¬ ∃ k : ℕ, Squarefree k ∧ n = k + s := by
  obtain ⟨a, d, hd, hg, h⟩ := prescribe_residue S T hT
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨k, hN, hk, he⟩ := frequently_atTop.mp ((squarefree_residue_iff a hd).mpr hg) N
  obtain ⟨ho, hs⟩ := h k he
  refine ⟨k + T, by omega, ho, ⟨k, hk, rfl⟩, ?_⟩
  rintro s hmem ⟨l, hl, hle⟩
  exact excludes_shift (hs s hmem) l hl hle

/-- Every natural number, including zero, occurs infinitely often as the
least successful one-power exponent among odd inputs. -/
theorem least_exponent_frequently (L : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧
      IsLeast {j : ℕ | ∃ k : ℕ, Squarefree k ∧ n = k + 2 ^ j} L := by
  apply (prescribed_shift_frequently (Finset.range (2 ^ L)) (2 ^ L) (by simp)).mono
  rintro n ⟨ho, hL, h⟩
  refine ⟨ho, hL, ?_⟩
  intro j hj
  by_contra! hlt
  exact h (2 ^ j) (Finset.mem_range.mpr (Nat.pow_lt_pow_right (by decide) hlt)) hj

/-- Every natural number also occurs infinitely often as the least possible
maximum of the two exponents. The successful pair used here is `(L, 0)`. -/
theorem least_max_exponent_frequently (L : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧
      IsLeast {m : ℕ | ∃ i j k : ℕ, max i j = m ∧ Squarefree k ∧ n = k + 2 ^ i + 2 ^ j} L := by
  let T := 2 ^ L + 1
  apply (prescribed_shift_frequently (Finset.range T) T (by simp)).mono
  rintro n ⟨ho, ⟨k, hk, he⟩, h⟩
  refine ⟨ho, ⟨L, 0, k, by simp, hk, by simpa only [T, pow_zero, Nat.add_assoc] using he⟩, ?_⟩
  rintro m ⟨i, j, l, rfl, hl, hle⟩
  by_contra! hsmall
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ L by omega)
  have hj := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ L by omega)
  rw [pow_succ] at hi hj
  have hs : 2 ^ i + 2 ^ j < T := by
    dsimp only [T]
    omega
  exact h _ (Finset.mem_range.mpr hs) ⟨l, hl, hle.trans (Nat.add_assoc ..)⟩

end Erdos11

#print axioms Erdos11.square_cover_progression
#print axioms Erdos11.square_cover_frequently
#print axioms Erdos11.pow_two_modEq_iff
#print axioms Erdos11.exponent_cover_iff_period
#print axioms Erdos11.two_cover_iff_period
#print axioms Erdos11.square_cover_iff_exponent_cover
#print axioms Erdos11.not_erdos_11_of_cover
#print axioms Erdos11.two_cover_frequently
#print axioms Erdos11.squarefree_residue_iff
#print axioms Erdos11.avoids_progression_iff
#print axioms Erdos11.one_progression_iff
#print axioms Erdos11.two_progression_iff
#print axioms Erdos11.prescribed_shift_frequently
#print axioms Erdos11.least_exponent_frequently
#print axioms Erdos11.least_max_exponent_frequently
