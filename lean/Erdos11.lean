module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter
namespace Erdos11

def erdos_11 : Prop :=
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def HercherBound : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 2^50 →
    ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ n = k + 2^b

theorem two_distinct_of_hercher (H : HercherBound) (n : ℕ) (hn : Odd n)
    (lo : 2^50 < n) (hi : n < 2^51) :
    ∃ k a b : ℕ, Squarefree k ∧ (a = 49 ∨ a = 50) ∧ 1 ≤ b ∧ b ≤ 13 ∧
      b < a ∧ n = k + 2^a + 2^b := by
  rw [Nat.odd_iff] at hn
  have choice : ∃ a : ℕ, (a = 49 ∨ a = 50) ∧ Odd (n - 2^a) ∧
      1 < n - 2^a ∧ n - 2^a < 2^50 := by
    by_cases h : n = 2^50 + 1
    · refine ⟨49, Or.inl rfl, Nat.odd_iff.mpr ?_, ?_, ?_⟩ <;> omega
    · refine ⟨50, Or.inr rfl, Nat.odd_iff.mpr ?_, ?_, ?_⟩ <;> omega
  obtain ⟨a, ha, ho, hl, hu⟩ := choice
  obtain ⟨k, b, hk, hb, hb', he⟩ := H _ ho hl hu
  exact ⟨k, a, b, hk, ha, hb, hb', by omega, by omega⟩

def One (n : ℕ) : Prop := ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l

def Two (n : ℕ) : Prop := ∃ k l m : ℕ, Squarefree k ∧ n = k + 2^l + 2^m

theorem exception_injection (n L : ℕ) (hn : Odd n) (hL : 2^L + 1 < n) (hn2 : ¬Two n) :
    ∃ f : Fin L → ℕ, Function.Injective f ∧
      ∀ i, Odd (f i) ∧ 1 < f i ∧ f i < n ∧ ¬One (f i) := by
  let f := fun i : Fin L => n - 2^(i.val + 1)
  have bound (i : Fin L) : 2^(i.val + 1) + 1 < n :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt) _) hL
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    dsimp [f] at hij
    have hi := bound i
    have hj := bound j
    have eq : (2 : ℕ)^(i.val + 1) = 2^(j.val + 1) := by omega
    have := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective eq
    exact Fin.ext (by omega)
  · intro i
    have hi := bound i
    have hp : 0 < (2 : ℕ)^(i.val + 1) := Nat.pow_pos (by decide)
    dsimp [f]
    refine ⟨?_, by omega, by omega, ?_⟩
    · rw [Nat.odd_iff, pow_succ]
      rw [Nat.odd_iff] at hn
      rw [pow_succ] at hi
      omega
    · rintro ⟨k, l, hk, he⟩
      exact hn2 ⟨k, l, i.val + 1, hk, by omega⟩

theorem double_iff (m : ℕ) (hm : Odd m) (h : 1 < m) :
    One (2*m) ↔ Squarefree (2*m - 1) ∨
      ∃ k l : ℕ, Squarefree k ∧ m = k + 2^(l+1) := by
  rw [Nat.odd_iff] at hm
  constructor
  · rintro ⟨k, _ | l, hk, he⟩
    · simp only [pow_zero] at he
      exact Or.inl (by rwa [show 2*m - 1 = k by omega])
    · rw [pow_succ] at he
      have heven : k = 2 * (k/2) := by omega
      rw [heven] at hk
      have hs := hk.of_mul_right
      cases l with
      | zero =>
        simp only [pow_zero] at he
        have hd : 2*2 ∣ 2 * (k/2) := by omega
        exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hk 2 Nat.prime_two hd)
      | succ j => exact Or.inr ⟨k/2, j, hs, by omega⟩
  · rintro (hs | ⟨k, l, hs, he⟩)
    · exact ⟨2*m - 1, 0, hs, by simp only [pow_zero]; omega⟩
    · have odd : Odd k := by
        rw [Nat.odd_iff]
        rw [pow_succ] at he
        omega
      refine ⟨2*k, l+1+1, (Nat.squarefree_mul odd.coprime_two_left).mpr
        ⟨Nat.squarefree_two, hs⟩, ?_⟩
      rw [pow_succ _ (l+1)]
      omega

theorem row_iff (n b : ℕ) (hn : Odd n) (hb : 0 < b) (hlt : 2^b < n) :
    (∃ k : ℕ, Squarefree k ∧ n = k + 2^b) ↔
      ∀ p : ℕ, p.Prime → 3 ≤ p → p*p < n → ¬ p*p ∣ n - 2^b := by
  constructor
  · rintro ⟨k, hk, he⟩ p hp _ _
    rw [show n - 2^b = k by omega]
    exact Nat.squarefree_iff_prime_squarefree.mp hk p hp
  · intro h
    refine ⟨n - 2^b, Nat.squarefree_iff_prime_squarefree.mpr ?_, by omega⟩
    intro p hp hd
    have hle := Nat.le_of_dvd (show 0 < n - 2^b by omega) hd
    have hpos : 0 < (2 : ℕ)^b := Nat.pow_pos (by decide)
    have h3 : 3 ≤ p := by
      have := hp.two_le
      by_contra! hsmall
      have he : p = 2 := by omega
      subst p
      rw [Nat.odd_iff] at hn
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [pow_succ] at hd hlt
      omega
    exact h p hp h3 (by omega) hd

theorem two_of_hercher (H : HercherBound) (n : ℕ) (hn : Odd n)
    (lo : 1 < n) (hi : n < 2^51) : Two n := by
  by_cases h : n < 2^50
  · obtain ⟨k, b, hk, hb, _, he⟩ := H n hn lo h
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    rw [pow_succ] at he
    exact ⟨k, a, a, hk, by omega⟩
  · have hh : 2^50 < n := by
      rw [Nat.odd_iff] at hn
      omega
    obtain ⟨k, a, b, hk, _, _, _, _, he⟩ := two_distinct_of_hercher H n hn hh hi
    exact ⟨k, a, b, hk, he⟩

theorem double_of_hercher (H : HercherBound) (m : ℕ) (hm : Odd m)
    (hi : m < 2^50) : One (2*m) := by
  by_cases h : 1 < m
  · obtain ⟨k, b, hk, hb, _, he⟩ := H m hm h hi
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    exact (double_iff m hm h).mpr (Or.inr ⟨k, a, hk, he⟩)
  · rw [Nat.odd_iff] at hm
    exact ⟨1, 0, squarefree_one, by simp only [pow_zero]; omega⟩

end Erdos11

#print axioms Erdos11.two_distinct_of_hercher
#print axioms Erdos11.exception_injection
#print axioms Erdos11.double_iff
#print axioms Erdos11.row_iff
#print axioms Erdos11.two_of_hercher
#print axioms Erdos11.double_of_hercher
end

@[expose] public section

open Filter
namespace Erdos11

variable {ι : Type*}

def SquareCover (f : ι → ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ i, ∃ p ∈ P, f i ≡ r p [MOD p ^ 2]

def OddPrimes (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p ∧ Odd p

def Avoids (f : ι → ℕ) (n : ℕ) : Prop :=
  ∀ i k, Squarefree k → n ≠ k + f i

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

theorem pow_two_modEq_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) (i j : ℕ) :
    2 ^ i ≡ 2 ^ j [MOD p ^ 2] ↔ i ≡ j [MOD orderOf (2 : ZMod (p ^ 2))] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (two_finite_order hp ho).pow_eq_pow_iff_modEq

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

theorem exponent_cover_iff_period {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ) :
    ExponentCover P c ↔ ∀ j : ℕ, 1 ≤ j → j ≤ coverPeriod P →
      ∃ p ∈ P, j ≡ c p [MOD orderOf (2 : ZMod (p ^ 2))] := by
  refine ⟨fun h j _ _ => h j, fun h j => ?_⟩
  obtain ⟨i, hi, hL, he⟩ := positive_representative (cover_period_pos hp) j
  obtain ⟨p, hm, hr⟩ := h i hi hL
  exact ⟨p, hm, (he.of_dvd (order_dvd_period hm)).trans hr⟩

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

theorem not_erdos_11_of_cover {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) : ¬erdos_11 := by
  obtain ⟨r, hr⟩ := (square_cover_iff_exponent_cover hp).mpr ⟨c, hc⟩
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨n, hn, ho, ha⟩ := frequently_atTop.mp (square_cover_frequently hp hr) N
  exact (avoids_one_iff n).mp ha (hN n hn ho)

theorem two_cover_frequently {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ¬ Two n := by
  exact (square_cover_frequently hp hc).mono fun n h => ⟨h.1, (avoids_two_iff n).mp h.2⟩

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

theorem avoids_progression_iff (f : ι → ℕ) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (∀ t : ℕ, Avoids f (a + d * t)) ↔
      ∀ i, ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ d ∧ f i ≡ a [MOD p ^ 2] := by
  constructor
  · intro h i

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

private theorem common_period {P : Finset ℕ} (hp : OddPrimes P) :
    ∃ L : ℕ, 0 < L ∧ ∀ p ∈ P, ∀ j : ℕ, 2 ^ j ≡ 2 ^ (j + L) [MOD p ^ 2] := by
  refine ⟨coverPeriod P, cover_period_pos hp, fun p h j => ?_⟩
  apply (pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr
  exact Nat.left_modEq_add_iff.mpr (order_dvd_period h)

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

theorem two_progression_iff :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a + d * t) ∧ ¬ Two (a + d * t)) ↔
      ∃ P, OddPrimes P ∧ ∃ r, SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r := by
  simp only [← avoids_two_iff]
  apply odd_progression_iff_cover
  rintro P hp ⟨i, j⟩
  obtain ⟨L, hL, h⟩ := common_period hp
  have hev (k : ℕ) : Even (2 ^ (k + L) : ℕ) := even_two.pow_of_ne_zero (by omega)
  exact ⟨(i + L, j + L), (hev i).add (hev j), fun p hm => (h p hm i).add (h p hm j)⟩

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

theorem least_exponent_frequently (L : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧
      IsLeast {j : ℕ | ∃ k : ℕ, Squarefree k ∧ n = k + 2 ^ j} L := by
  apply (prescribed_shift_frequently (Finset.range (2 ^ L)) (2 ^ L) (by simp)).mono
  rintro n ⟨ho, hL, h⟩
  refine ⟨ho, hL, ?_⟩
  intro j hj
  by_contra! hlt
  exact h (2 ^ j) (Finset.mem_range.mpr (Nat.pow_lt_pow_right (by decide) hlt)) hj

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
end

@[expose] public section

namespace Erdos11

noncomputable def squareOrder (p : ℕ) : ℕ := orderOf (2 : ZMod (p ^ 2))

def Wieferich (p : ℕ) : Prop := p.Prime ∧ Odd p ∧ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]

private theorem order_dvd_iff_modEq {n i : ℕ} :
    orderOf (2 : ZMod n) ∣ i ↔ 2 ^ i ≡ 1 [MOD n] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

private theorem order_dvd_units_card {n : ℕ} [NeZero n] (h : Nat.Coprime 2 n) :
    orderOf (2 : ZMod n) ∣ Fintype.card (ZMod n)ˣ := by
  have hu := (ZMod.isUnit_iff_coprime 2 n).mpr h
  rw [Nat.cast_ofNat] at hu
  apply orderOf_dvd_of_pow_eq_one
  rw [← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one]
  rfl

private theorem square_units_card {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
  have hlt (a : Fin p) : p * a.val < p ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left a.isLt hp.pos
  let e : Fin p ≃ {x : ZMod (p ^ 2) // p ∣ x.val} :=
    { toFun := fun a => ⟨↑(p * a.val), by
        rw [ZMod.val_natCast_of_lt (hlt a)]
        exact dvd_mul_right ..⟩
      invFun := fun x => ⟨x.val.val / p, Nat.div_lt_of_lt_mul (by
        rw [← pow_two]
        exact x.val.val_lt)⟩
      left_inv := by
        intro a
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (hlt a), Nat.mul_div_cancel_left _ hp.pos]
      right_inv := by
        intro x
        apply Subtype.ext
        dsimp only
        rw [Nat.mul_div_cancel' x.prop, ZMod.natCast_zmod_val] }
  have he (x : ZMod (p ^ 2)) : x.val.Coprime (p ^ 2) = (¬ p ∣ x.val) := by
    exact propext ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).trans
      (Nat.coprime_comm.trans hp.coprime_iff_not_dvd))
  rw [Fintype.card_congr ZMod.unitsEquivCoprime]
  simp_rw [he]
  rw [Fintype.card_subtype_compl, ← Fintype.card_congr e, Fintype.card_fin,
    ZMod.card, pow_two, Nat.mul_sub_left_distrib, mul_one]

theorem squareOrder_dvd {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    squareOrder p ∣ p * (p - 1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [← square_units_card hp]
  exact order_dvd_units_card (ho.coprime_two_left.pow_right 2)

theorem squareOrder_pos {p : ℕ} (hp : p.Prime) (ho : Odd p) : 0 < squareOrder p :=
  Nat.pos_of_dvd_of_pos (squareOrder_dvd hp ho) (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt))

theorem prime_order_dvd {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he (x : ZMod p) : x.val.Coprime p = (x ≠ 0) := by
    apply propext
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ne_eq, ← ZMod.val_eq_zero]
    exact not_congr ⟨fun h => by
      by_contra hn
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) x.val_lt h,
      fun h => h.symm ▸ dvd_zero p⟩
  have h := order_dvd_units_card ho.coprime_two_left
  rw [Fintype.card_congr ZMod.unitsEquivCoprime] at h
  simp_rw [he] at h
  simpa only [Fintype.card_subtype_compl (fun x : ZMod p => x = 0),
    ZMod.card, Fintype.card_subtype_eq] using h

theorem wieferich_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    Wieferich p ↔ ¬ p ∣ squareOrder p := by
  constructor
  · rintro ⟨_, _, h⟩ hd
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos Nat.one_pos) (hd.trans (order_dvd_iff_modEq.mpr h))
  · exact fun h => ⟨hp, ho, order_dvd_iff_modEq.mp
      ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left (squareOrder_dvd hp ho))⟩

theorem ordinary_order_dvd {p : ℕ} (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p) :
    p * orderOf (2 : ZMod p) ∣ squareOrder p := by
  have hcop := (Nat.coprime_of_lt_prime (Nat.sub_pos_of_lt hp.one_lt).ne'
    (Nat.sub_lt hp.pos Nat.one_pos) hp).of_dvd_right (prime_order_dvd hp ho)
  apply hcop.mul_dvd_of_dvd_of_dvd (by_contra fun hd => hw ((wieferich_iff hp ho).mpr hd))
  exact order_dvd_iff_modEq.mpr ((order_dvd_iff_modEq.mp (dvd_refl (squareOrder p))).of_dvd
    (dvd_pow_self p (by decide : 2 ≠ 0)))

def MinimalExponentCover (P : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ExponentCover P c ∧ ∀ T ⊂ P, ¬ ExponentCover T c

theorem minimal_exponent_subcover {P : Finset ℕ} {c : ℕ → ℕ} (hc : ExponentCover P c) :
    ∃ S ⊆ P, S.Nonempty ∧ MinimalExponentCover S c := by
  classical
  let A := P.powerset.filter (fun S => ExponentCover S c)
  have hP : P ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hc⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image A Finset.card ⟨P, hP⟩
  obtain ⟨hsub, hcov⟩ := Finset.mem_filter.mp hS
  have h := Finset.mem_powerset.mp hsub
  obtain ⟨p, hp, _⟩ := hcov 0
  refine ⟨S, h, ⟨p, hp⟩, hcov, ?_⟩
  intro T ht htc
  exact (Finset.card_lt_card ht).not_ge (hmin T (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (ht.1.trans h), htc⟩))

noncomputable def orderSlice (P : Finset ℕ) (q k : ℕ) : Finset ℕ :=
  P.filter fun p => k < (squareOrder p).factorization q

private theorem matches_bound {q k D m : ℕ} (hq : q.Prime) (hD : q.Coprime D)
    (hk : k < m.factorization q) (a c L : ℕ) :
    ((Finset.range (q ^ (L - k))).filter fun j => a + q ^ k * D * j ≡ c [MOD m]).card ≤
      q ^ (L - m.factorization q) := by
  let v := m.factorization q
  let b := q ^ (v - k)
  conv_rhs => rw [← Finset.card_range (q ^ (L - m.factorization q))]
  apply Finset.card_le_card_of_injOn fun j => j / b
  · intro j hj
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hq.pos)).mpr
    apply lt_of_lt_of_le hj'
    dsimp only [b, v]
    rw [← pow_add]
    exact Nat.pow_le_pow_right hq.pos (by omega)
  · intro i hi j hj he
    have h := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have h' := (Nat.ModEq.add_left_cancel' a h).of_dvd (Nat.ordProj_dvd m q)
    have hv : q ^ m.factorization q = q ^ k * b := by
      dsimp only [b, v]
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    rw [hv, mul_assoc, mul_assoc] at h'
    have hr : i ≡ j [MOD b] := Nat.ModEq.cancel_left_of_coprime (hD.pow_left _)
      (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hq.ne_zero) h')
    change i % b = j % b at hr
    change i / b = j / b at he
    exact (Nat.div_add_mod i b).symm.trans (by rw [he, hr, Nat.div_add_mod])

theorem weighted_saturation {P : Finset ℕ} {c : ℕ → ℕ} {q k : ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) (hq : q.Prime)
    (hs : (orderSlice P q k).Nonempty) (L : ℕ) :
    q ^ (L - k) ≤ ∑ p ∈ orderSlice P q k, q ^ (L - (squareOrder p).factorization q) := by
  let v (p : ℕ) := (squareOrder p).factorization q
  let U := P.filter fun p => v p ≤ k
  have hu : U ⊂ P := by
    obtain ⟨p, h⟩ := hs
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp h
    exact Finset.filter_ssubset.mpr ⟨p, hm, hv.not_ge⟩
  obtain ⟨a, ha⟩ := not_forall.mp (hc.2 U hu)
  let D := ∏ p ∈ U, squareOrder p / q ^ v p
  have hD : q.Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    have hm := (Finset.mem_filter.mp h).1
    exact Nat.coprime_ordCompl hq (squareOrder_pos (hp p hm).1 (hp p hm).2).ne'
  let hits (p : ℕ) := (Finset.range (q ^ (L - k))).filter fun j =>
    a + q ^ k * D * j ≡ c p [MOD squareOrder p]
  have hcov : Finset.range (q ^ (L - k)) ⊆ (orderSlice P q k).biUnion hits := by
    intro j hj
    obtain ⟨p, hm, he⟩ := hc.1 (a + q ^ k * D * j)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hm, ?_⟩,
      Finset.mem_filter.mpr ⟨hj, he⟩⟩
    by_contra! h
    have hm' : p ∈ U := Finset.mem_filter.mpr ⟨hm, h⟩
    have hd : squareOrder p ∣ q ^ k * D :=
      (Nat.ordProj_mul_ordCompl_eq_self (squareOrder p) q) ▸
        Nat.mul_dvd_mul (pow_dvd_pow q h) (Finset.dvd_prod_of_mem
          (fun r => squareOrder r / q ^ v r) hm')
    have he' : a ≡ a + q ^ k * D * j [MOD q ^ k * D] :=
      Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
    exact ha ⟨p, hm', (he'.of_dvd hd).trans he⟩
  calc
    q ^ (L - k) = (Finset.range (q ^ (L - k))).card := (Finset.card_range _).symm
    _ ≤ ((orderSlice P q k).biUnion hits).card := Finset.card_le_card hcov
    _ ≤ ∑ p ∈ orderSlice P q k, (hits p).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun p h =>
      matches_bound hq hD (Finset.mem_filter.mp h).2 a (c p) L

theorem slice_saturation {P : Finset ℕ} {c : ℕ → ℕ} {q k : ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) (hq : q.Prime)
    (hs : (orderSlice P q k).Nonempty) : q ≤ (orderSlice P q k).card := by
  have h := weighted_saturation hp hc hq hs (k + 1)
  have hsum : (∑ p ∈ orderSlice P q k, q ^ (k + 1 - (squareOrder p).factorization q)) =
      ∑ _p ∈ orderSlice P q k, 1 := by
    apply Finset.sum_congr rfl
    intro p hm
    rw [Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hm).2, pow_zero]
  simpa only [hsum, Nat.add_sub_cancel_left, pow_one, Finset.sum_const, smul_eq_mul,
    mul_one] using h

theorem prime_saturation {P : Finset ℕ} {c : ℕ → ℕ} {q : ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) (hq : q.Prime)
    (hs : ∃ p ∈ P, q ∣ squareOrder p) : q ≤ (P.filter fun p => q ∣ squareOrder p).card := by
  have he : (P.filter fun p => q ∣ squareOrder p) = orderSlice P q 0 := by
    apply Finset.filter_congr
    intro p hm
    exact hq.dvd_iff_one_le_factorization (squareOrder_pos (hp p hm).1 (hp p hm).2).ne'
  rw [he]
  apply slice_saturation hp hc hq
  obtain ⟨p, hm, hd⟩ := hs
  rw [← he]
  exact ⟨p, Finset.mem_filter.mpr ⟨hm, hd⟩⟩

def LargestOrderPrime (p q : ℕ) : Prop :=
  q.Prime ∧ q ∣ squareOrder p ∧ ∀ r : ℕ, r.Prime → r ∣ squareOrder p → r ≤ q

private theorem squareOrder_ne_one {p : ℕ} (hp : p.Prime) : squareOrder p ≠ 1 := by
  intro h
  have h' : 2 ^ 1 ≡ 1 [MOD p ^ 2] := order_dvd_iff_modEq.mp (dvd_of_eq h)
  have h2 : 2 < p ^ 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_left hp.two_le 2)
  rw [pow_one] at h'
  exact (by decide : 2 ≠ (1 : ℕ)) (h'.eq_of_lt_of_lt h2 (by omega))

private theorem largest_order_prime {S : Finset ℕ} (hp : OddPrimes S) (hs : S.Nonempty) :
    ∃ q : ℕ, q.Prime ∧ (∃ p ∈ S, q ∣ squareOrder p) ∧
      ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ squareOrder p → r ≤ q := by
  let F := S.biUnion fun p => (squareOrder p).primeFactors
  have mem (p : ℕ) (hm : p ∈ S) (r : ℕ) (hr : r.Prime) (hd : r ∣ squareOrder p) :
      r ∈ F := Finset.mem_biUnion.mpr ⟨p, hm, Nat.mem_primeFactors.mpr
        ⟨hr, hd, (squareOrder_pos (hp p hm).1 (hp p hm).2).ne'⟩⟩
  obtain ⟨p, hm⟩ := hs
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (squareOrder_ne_one (hp p hm).1)
  have hF : F.Nonempty := ⟨r, mem p hm r hr hd⟩
  obtain ⟨w, hw, hq⟩ := Finset.mem_biUnion.mp (F.max'_mem hF)
  exact ⟨F.max' hF, Nat.prime_of_mem_primeFactors hq, ⟨w, hw, Nat.dvd_of_mem_primeFactors hq⟩,
    fun p hm r hr hd => F.le_max' _ (mem p hm r hr hd)⟩

theorem cover_wieferich_cluster {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, max 2 (q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ LargestOrderPrime w q ∧ q < w ∧ q ∣ w - 1 := by
  obtain ⟨S, hsub, hs, hmin⟩ := minimal_exponent_subcover hc
  have hS : OddPrimes S := fun p hm => hp p (hsub hm)
  obtain ⟨q, hq, hqS, hmax⟩ := largest_order_prime hS hs
  let A := S.filter fun p => q ∣ squareOrder p
  have hA : q ≤ A.card := prime_saturation hS hmin hq hqS
  refine ⟨q, hq, A.erase q, ?_, ?_, ?_⟩
  · exact fun _ hm => hsub (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
  · have h2 := hq.two_le
    by_cases h : q ∈ A
    · have ho := Nat.odd_iff.mp (hS q (Finset.mem_filter.mp h).1).2
      rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  · intro w hw
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hw
    obtain ⟨hsw, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hw', ho⟩ := hS w hsw
    have hd' : q ∣ w - 1 := (hq.dvd_mul.mp (hd.trans (squareOrder_dvd hw' ho))).resolve_left
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hw').mp h).symm)
    have hlt := lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hw'.one_lt) hd')
      (Nat.sub_lt hw'.pos Nat.one_pos)
    exact ⟨(wieferich_iff hw' ho).mpr (fun h => hlt.not_ge (hmax w hsw w hw' h)),
      ⟨hq, hd, hmax w hsw⟩, hlt, hd'⟩

theorem exponent_cover_of_two_cover {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ c, ExponentCover P c := by
  apply (square_cover_iff_exponent_cover hp).mp
  refine ⟨fun p => r p + p ^ 2 - 1, fun j => ?_⟩
  obtain ⟨p, hm, he⟩ := hc (j, 0)
  have hle : 1 ≤ r p + p ^ 2 :=
    (Nat.pow_pos (n := 2) (hp p hm).1.pos).trans_le (Nat.le_add_left ..)
  refine ⟨p, hm, ?_⟩
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hle]
  exact he.trans (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _))

theorem two_cover_wieferich_cluster {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, max 2 (q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ LargestOrderPrime w q ∧ q < w ∧ q ∣ w - 1 := by
  obtain ⟨_, he⟩ := exponent_cover_of_two_cover hp hc
  exact cover_wieferich_cluster hp he

private theorem order_from_prime_divisors {p n : ℕ} (hn : 0 < n)
    (h : 2 ^ n ≡ 1 [MOD p ^ 2])
    (hd : ∀ q ∈ n.primeFactors, ¬ 2 ^ (n / q) ≡ 1 [MOD p ^ 2]) :
    squareOrder p = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · exact orderOf_dvd_iff_pow_eq_one.mp (order_dvd_iff_modEq.mpr h)
  · intro q hq hqn he
    exact hd q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩)
      (order_dvd_iff_modEq.mp (orderOf_dvd_iff_pow_eq_one.mpr he))

theorem known_square_orders :
    squareOrder 1093 = 364 ∧ squareOrder 3511 = 1755 := by
  constructor <;> apply order_from_prime_divisors (by decide) <;> decide +kernel

private theorem known_largest {w q : ℕ} (hw : w = 1093 ∨ w = 3511)
    (hq : LargestOrderPrime w q) : q = 13 := by
  have h : 13 ∈ (squareOrder w).primeFactors ∧
      ∀ r ∈ (squareOrder w).primeFactors, r ≤ 13 := by
    rcases hw with rfl | rfl
    · rw [known_square_orders.1]
      decide +kernel
    · rw [known_square_orders.2]
      decide +kernel
  obtain ⟨h13, hd, hn⟩ := Nat.mem_primeFactors.mp h.1
  exact le_antisymm (h.2 q (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1, hn⟩))
    (hq.2.2 13 h13 hd)

theorem cover_new_wieferich {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, 2 ≤ W.card ∧
      (if q = 13 then 10 else q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ w ≠ 1093 ∧ w ≠ 3511 ∧ LargestOrderPrime w q := by
  obtain ⟨q, hq, W, hsub, hsize, hW⟩ := cover_wieferich_cluster hp hc
  refine ⟨q, hq, ?_⟩
  by_cases h : q = 13
  · let T := (W.erase 1093).erase 3511
    have ht : T ⊆ W := fun _ hm => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    have h10 : 10 ≤ T.card := by
      have h1 : W.card - 1 ≤ (W.erase 1093).card := Finset.pred_card_le_card_erase
      have h2 : (W.erase 1093).card - 1 ≤ T.card := Finset.pred_card_le_card_erase
      omega
    refine ⟨T, ht.trans hsub, by omega, by rwa [ite_eq_left h], ?_⟩
    intro w hm
    obtain ⟨hw, hmax, _⟩ := hW w (ht hm)
    obtain ⟨h3511, h'⟩ := Finset.mem_erase.mp hm
    exact ⟨hw, (Finset.mem_erase.mp h').1, h3511, hmax⟩
  · refine ⟨W, hsub, (le_max_left ..).trans hsize, ?_, ?_⟩
    · rw [ite_eq_right h]
      exact (le_max_right ..).trans hsize
    · intro w hm
      obtain ⟨hw, hmax, _⟩ := hW w hm
      exact ⟨hw, fun he => h (known_largest (.inl he) hmax),
        fun he => h (known_largest (.inr he) hmax), hmax⟩

theorem two_cover_new_wieferich {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, 2 ≤ W.card ∧
      (if q = 13 then 10 else q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ w ≠ 1093 ∧ w ≠ 3511 ∧ LargestOrderPrime w q := by
  obtain ⟨_, he⟩ := exponent_cover_of_two_cover hp hc
  exact cover_new_wieferich hp he

end Erdos11

#print axioms Erdos11.squareOrder_dvd
#print axioms Erdos11.squareOrder_pos
#print axioms Erdos11.prime_order_dvd
#print axioms Erdos11.wieferich_iff
#print axioms Erdos11.ordinary_order_dvd
#print axioms Erdos11.minimal_exponent_subcover
#print axioms Erdos11.weighted_saturation
#print axioms Erdos11.slice_saturation
#print axioms Erdos11.prime_saturation
#print axioms Erdos11.cover_wieferich_cluster
#print axioms Erdos11.exponent_cover_of_two_cover
#print axioms Erdos11.two_cover_wieferich_cluster
#print axioms Erdos11.known_square_orders
#print axioms Erdos11.cover_new_wieferich
#print axioms Erdos11.two_cover_new_wieferich
end

@[expose] public section

namespace Erdos11

open Finset

private def truncatedPeriod (p i : ℕ) : ℕ → ℕ
  | 0 => i
  | n+1 => if 2^i % p = 1 then i else truncatedPeriod p (i+1) n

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

theorem prime_period_weight_lt (P : Finset ℕ) (d : ℕ → ℕ) (hp : OddPrimes P)
    (hd : ∀ p ∈ P, 0 < d p) (he : ∀ p ∈ P, 2^(d p) ≡ 1 [MOD p]) :
    (∑ p ∈ P, 1 / ((p : ℚ) * d p)) < 333 / 1000 := by
  apply weighted_bound_aux P d hp hd _ lookup_sum
  intro p h
  exact (show 2^(d p) % p = 1 % p from he _ h).trans (Nat.mod_eq_of_lt (hp p h).1.one_lt)

#print axioms reciprocal_squares
#print axioms prime_period_weight_lt

end Erdos11
end

@[expose] public section

open Finset
namespace Erdos11

noncomputable def hitClass (L p r : ℕ) : Finset ℕ :=
  (range L).filter fun j => j ≡ r [MOD squareOrder p]

noncomputable def missed (P : Finset ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  range (coverPeriod P) \ P.biUnion (fun p => hitClass (coverPeriod P) p (c p))

noncomputable def gap (P : Finset ℕ) (c : ℕ → ℕ) : ℚ :=
  ((missed P c).card : ℚ) / coverPeriod P

open scoped Classical in
noncomputable def wieferichMass (P : Finset ℕ) : ℚ :=
  ∑ p ∈ P.filter Wieferich, 1 / (squareOrder p : ℚ)

theorem hitClass_bound {L p : ℕ} (h : 0 < squareOrder p) (r : ℕ)
    (hd : squareOrder p ∣ L) :
    ((hitClass L p r).card : ℚ) ≤ (L : ℚ) * (1 / squareOrder p) := by
  let m := squareOrder p
  have hc : (hitClass L p r).card ≤ (range (L/m)).card := by
    refine card_le_card_of_injOn (fun j => j/m) ?_ ?_
    · intro i hi
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul h, Nat.div_mul_cancel hd]
      exact mem_range.mp (mem_filter.mp hi).1
    · intro i hi j hj e
      have hm : i % m = j % m :=
        (show i % m = r % m from (mem_filter.mp hi).2).trans
          (show j % m = r % m from (mem_filter.mp hj).2).symm
      have hi' := Nat.mod_add_div i m
      have hj' := Nat.mod_add_div j m
      dsimp only at e
      rw [e, hm] at hi'
      exact hi'.symm.trans hj'
  rw [card_range] at hc
  have he := Nat.le_trans (Nat.mul_le_mul_right m hc) (Nat.div_mul_cancel hd).le
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast h)]
  exact_mod_cast he

theorem missing_weight (P : Finset ℕ) (c : ℕ → ℕ) (hp : OddPrimes P) :
    1 - (∑ p ∈ P, 1 / (squareOrder p : ℚ)) ≤ gap P c := by
  let L := coverPeriod P
  let F := fun p => hitClass L p (c p)
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')
  have sub : P.biUnion F ⊆ range L := by
    intro i h
    obtain ⟨p, _, hf⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hf).1
  have he : (missed P c).card + (P.biUnion F).card = L :=
    (card_sdiff_add_card_eq_card sub).trans (card_range L)
  have h1 : ((missed P c).card : ℚ) + (P.biUnion F).card = (L : ℚ) := by exact_mod_cast he
  have h2 : ((P.biUnion F).card : ℚ) ≤ (L : ℚ) * (∑ p ∈ P, 1 / (squareOrder p : ℚ)) := by
    calc
      _ ≤ ((∑ p ∈ P, (F p).card : ℕ) : ℚ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := by
        rw [Nat.cast_sum, mul_sum]
        exact sum_le_sum fun p h => hitClass_bound (squareOrder_pos (hp _ h).1 (hp _ h).2)
          (c p) (dvd_lcm (f := squareOrder) h)
  unfold gap
  rw [le_div_iff₀ (by exact_mod_cast hL), mul_comm]
  change (L : ℚ) * _ ≤ _
  linarith

theorem ordinary_mass {P : Finset ℕ} (hp : OddPrimes P)
    (hw : ∀ p ∈ P, ¬ Wieferich p) :
    (∑ p ∈ P, 1 / (squareOrder p : ℚ)) < 333 / 1000 := by
  let d := fun p => orderOf (2 : ZMod p)
  have hd (p : ℕ) (h : p ∈ P) : 0 < d p :=
    Nat.pos_of_dvd_of_pos (prime_order_dvd (hp p h).1 (hp p h).2)
      (Nat.sub_pos_of_lt (hp p h).1.one_lt)
  have he (p : ℕ) (_h : p ∈ P) : 2^(d p) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact pow_orderOf_eq_one _
  refine lt_of_le_of_lt (sum_le_sum ?_) (prime_period_weight_lt P d hp hd he)
  intro p h
  have pp := (hp p h).1.pos
  have pd := hd p h
  have hl := Nat.le_of_dvd (squareOrder_pos (hp p h).1 (hp p h).2)
    (ordinary_order_dvd (hp p h).1 (hp p h).2 (hw p h))
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hl

theorem gap_lower {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ) :
    667 / 1000 - wieferichMass P < gap P c := by
  classical
  apply lt_of_lt_of_le _ (missing_weight P c hp)
  have h := ordinary_mass (P := P.filter (fun p => ¬ Wieferich p))
    (fun _ h => hp _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  unfold wieferichMass
  rw [← sum_filter_add_sum_filter_not P Wieferich]
  linarith

theorem gap_pos_of_mass {P : Finset ℕ} (hp : OddPrimes P)
    (hm : wieferichMass P ≤ 2/3) (c : ℕ → ℕ) :
    (1 : ℚ) / 3000 < gap P c := by
  linarith [gap_lower hp c]

theorem gap_eq_zero_of_cover {P : Finset ℕ} {c : ℕ → ℕ} (hc : ExponentCover P c) :
    gap P c = 0 := by
  have he : missed P c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j h
    obtain ⟨p, pm, hr⟩ := hc j
    obtain ⟨hj, hn⟩ := mem_sdiff.mp h
    exact hn (mem_biUnion.mpr ⟨p, pm, mem_filter.mpr ⟨hj, hr⟩⟩)
  simp [gap, he]

theorem mass_needed_for_cover {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) :
    667 / 1000 < wieferichMass P := by
  have h := gap_lower hp c
  rw [gap_eq_zero_of_cover hc] at h
  linarith

#print axioms hitClass_bound
#print axioms missing_weight
#print axioms ordinary_mass
#print axioms gap_lower
#print axioms gap_pos_of_mass
#print axioms gap_eq_zero_of_cover
#print axioms mass_needed_for_cover

end Erdos11
end
