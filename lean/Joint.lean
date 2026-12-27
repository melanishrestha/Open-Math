module

public import Patterns

/-!
# Prescribed one-power outcomes and joint least exponents

Repetition and the exponent zero are allowed in the two-power variant.
The least exponent in the first problem and the least possible maximum
in the second may be prescribed simultaneously, up to the direct
constraints from splitting one power into two equal powers.
-/

@[expose] public section

open Finset Filter

namespace Erdos11

private theorem binary_local (S : Finset ℕ) :
    localShifts (S.image fun i => 2^i) := by
  intro p hp
  rcases hp.eq_two_or_odd with rfl | ho
  · refine ⟨3, by decide, ?_⟩
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    cases i with
    | zero => decide
    | succ i =>
      rw [pow_succ]
      intro h
      have he := h.of_dvd (by decide : 2 ∣ (2:ℕ)^2)
      rw [Nat.ModEq] at he
      omega
  · have hodd := Nat.odd_iff.mpr ho
    refine ⟨p^2, hodd.pow, ?_⟩
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    intro he
    have ht : p ∣ 2^i := Nat.modEq_zero_iff_dvd.mp
      ((he.symm.trans Nat.modulus_modEq_zero).of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)))
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow ht)
    omega

/-- Every prescribed finite list of successes and failures, indexed by
natural exponents, occurs among the odd numbers arbitrarily far out. -/
theorem binary_pattern_frequently (E : Finset ℕ) (f : ℕ → Prop) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ∀ j ∈ E, (worksAt n (2^j) ↔ f j) := by
  classical
  let A := (E.filter f).image (fun i => (2:ℕ)^i)
  let B := (E.filter (fun i => ¬ f i)).image (fun i => (2:ℕ)^i)
  have h : Disjoint A B := by
    apply disjoint_left.mpr
    intro s h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, he⟩ := mem_image.mp h2
    have heq := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective he
    subst j
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  apply ((shift_pattern_iff A B).mpr ⟨h,binary_local _⟩).mono
  rintro n ⟨ho,hs,hb⟩
  refine ⟨ho, fun j hj => ⟨?_, ?_⟩⟩
  · intro hw
    by_contra hbad
    exact hb (2^j) (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hbad⟩,rfl⟩) hw
  · intro hw
    exact hs (2^j) (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hw⟩,rfl⟩)

private theorem two_local {t u : ℕ} (he : Even t ∨ Even u) :
    localShifts {t,u} := by
  intro p hp
  by_contra h
  have hits (r : ℕ) (ho : Odd r) : r ≡ t [MOD p^2] ∨ r ≡ u [MOD p^2] := by
    by_contra! hn
    apply h
    refine ⟨r,ho,?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact hn.1
    · rw [mem_singleton.mp hs]
      exact hn.2
  have h1 := hits 1 (by decide)
  have h3 := hits 3 (by decide)
  have h5 := hits 5 (by decide)
  rcases hp.eq_two_or_odd with rfl | ho
  · simp only [Nat.ModEq, Nat.even_iff] at h1 h3 he
    omega
  have h2 := hp.two_le
  have h9 : 3^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
  have h13 : ¬ 1 ≡ 3 [MOD p^2] := fun h => by
    have := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have h15 : ¬ 1 ≡ 5 [MOD p^2] := fun h => by
    have := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have h35 : ¬ 3 ≡ 5 [MOD p^2] := fun h => by
    have := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
  rcases h1 with h1 | h1
  · have h3 := h3.resolve_left (fun he => h13 (h1.trans he.symm))
    have h5 := h5.resolve_left (fun he => h15 (h1.trans he.symm))
    exact h35 (h3.trans h5.symm)
  · have h3 := h3.resolve_right (fun he => h13 (h1.trans he.symm))
    have h5 := h5.resolve_right (fun he => h15 (h1.trans he.symm))
    exact h35 (h3.trans h5.symm)

/-- When at least one of the two shifts is even, both can succeed and
all other shifts up to a prescribed cutoff can fail. -/
theorem two_successes {t u : ℕ} (he : Even t ∨ Even u) (K : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ worksAt n t ∧ worksAt n u ∧
      ∀ s ≤ K, worksAt n s → s = t ∨ s = u := by
  let A : Finset ℕ := {t,u}
  let B := range (K+1) \ A
  have hd : Disjoint A B := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  apply ((shift_pattern_iff A B).mpr ⟨hd, two_local he⟩).mono
  rintro n ⟨ho,hs,hb⟩
  refine ⟨ho, hs t (mem_insert_self ..), hs u (by simp [A]), ?_⟩
  intro s hle hw
  have hm : s ∈ A := by
    by_contra hn
    exact hb s (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn⟩) hw
  simpa only [A, mem_insert, mem_singleton] using hm


/-- J is the first one-power exponent. M is the first bound on both
exponents allowing a two-power representation at the same input. -/
def jointMinima (n J M : ℕ) : Prop :=
  IsLeast {j : ℕ | worksAt n (2^j)} J ∧
  IsLeast {m : ℕ | ∃ a b : ℕ, max a b = m ∧ worksAt n (2^a+2^b)} M

theorem joint_minima_necessary {n J M : ℕ} (h : jointMinima n J M) :
    J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := by
  rcases J with _ | j
  · exact Or.inl rfl
  have hw : worksAt n (2^j + 2^j) := by
    rw [← Nat.mul_two, ← pow_succ]
    exact h.1.1
  have hm : M ≤ j := h.2.2 ⟨j,j,max_self _,hw⟩
  by_cases hzero : M = 0
  · obtain ⟨a,b,hab,hs⟩ := h.2.1
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    have h1 : j+1 ≤ 1 := h.1.2 (show worksAt n (2^1) from hs)
    exact Or.inr (Or.inl ⟨by omega,hzero⟩)
  exact Or.inr (Or.inr ⟨by omega,by omega⟩)

private theorem smaller_sum {a b M : ℕ} (h : max a b < M) : 2^a+2^b ≤ 2^M := by
  have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a+1 ≤ M)
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b+1 ≤ M)
  rw [pow_succ] at ha hb
  omega

private theorem joint_zero (M : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ jointMinima n 0 M := by
  have he : Even (2^M + 2^M) := ⟨2^M,rfl⟩
  apply (two_successes (t := 1) (Or.inr he) (2^M)).mono
  rintro n ⟨ho,h1,hs,hb⟩
  refine ⟨ho, ⟨h1, fun _ _ => Nat.zero_le _⟩, ⟨M,M,max_self _,hs⟩, ?_⟩
  rintro m ⟨a,b,rfl,hw⟩
  by_contra! hlt
  obtain hh | hh := hb _ (smaller_sum hlt) hw
  · have ha : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
    have hc : 0 < (2:ℕ)^b := Nat.pow_pos (by decide)
    omega
  have hm : 0 < (2:ℕ)^M := Nat.pow_pos (by decide)
  have := smaller_sum hlt
  omega

private theorem joint_positive {M J : ℕ} (hm : 0 < M) (hj : M < J) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ jointMinima n J M := by
  have he : Even (2^J) := by
    obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
    rw [h,pow_succ]
    exact ⟨2^i, Nat.mul_two _⟩
  have hlt : (2:ℕ)^M < 2^J := Nat.pow_lt_pow_right (by decide) hj
  apply (two_successes (u := 2^M+1) (Or.inl he) (2^J)).mono
  rintro n ⟨ho,h1,h2,hb⟩
  refine ⟨ho, ⟨h1,?_⟩, ⟨M,0,by simp,h2⟩, ?_⟩
  · intro j hw
    by_contra! hsmall
    have hs : (2:ℕ)^j < 2^J := Nat.pow_lt_pow_right (by decide) hsmall
    have heq := (hb _ hs.le hw).resolve_left hs.ne
    have hle : M < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) (show M+1 ≤ j from hle)
    rw [pow_succ] at hlarge
    have := Nat.one_lt_pow hm.ne' (by decide : 1 < 2)
    omega
  · rintro m ⟨a,b,rfl,hw⟩
    by_contra! hsmall
    have hu := smaller_sum hsmall
    have := hb _ (hu.trans hlt.le) hw
    omega

/-- Complete classification, including J = 0, M = 0, and repeated powers. -/
theorem joint_minima_iff (J M : ℕ) :
    (∃ᶠ n : ℕ in atTop, Odd n ∧ jointMinima n J M) ↔
      J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := by
  constructor
  · intro hf
    obtain ⟨n,_,_,h⟩ := frequently_atTop.mp hf 0
    exact joint_minima_necessary h
  rintro (rfl | ⟨rfl,rfl⟩ | ⟨hm,hj⟩)
  · exact joint_zero M
  · apply (least_exponent_frequently 1).mono
    rintro n ⟨ho,hl⟩
    exact ⟨ho,hl,⟨0,0,rfl,hl.1⟩,fun _ _ => Nat.zero_le _⟩
  · exact joint_positive hm hj

end Erdos11

#print axioms Erdos11.binary_pattern_frequently
#print axioms Erdos11.two_successes
#print axioms Erdos11.joint_minima_necessary
#print axioms Erdos11.joint_minima_iff
