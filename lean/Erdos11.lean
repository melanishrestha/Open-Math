/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
This file adapts the statement from
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/11.lean.
The open problem is a proposition, with no presumed solution.
-/

@[expose] public section

open Filter
namespace Erdos11

def erdos_11 : Prop :=
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Precise external computational hypothesis of Hercher, arXiv:2411.01964, Theorem 5. -/
def HercherBound : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 2^50 →
    ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ n = k + 2^b

/-- The endpoint immediately after 2^50 requires a different shift. -/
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

/-- An odd failure has a full family of distinct smaller odd one-power exceptions. -/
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

/-- For an odd m > 1, the exponent-zero option at 2*m is independent.
The other representations correspond exactly to positive exponents at m. -/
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

/-- Mathematical specification of one successful sieve row. No implementation
correctness or numerical premise is assumed by this equivalence. -/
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

/-- Include the lower block by allowing repeated exponents. -/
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

/-- Covers 2 modulo 4 below 2^51, including 2 itself. -/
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
