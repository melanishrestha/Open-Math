import PairCover
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
open Erdos11 Finset

-- The statement quantifies over every pair, including repeated exponents.
example (P : Finset ℕ) (hp : OddPrimes P) (r : ℕ → ℕ)
    (hc : ∀ i j : ℕ, ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) :
    ∃ W ⊆ P, 415 ≤ W.card ∧
      ∀ p ∈ W, p.Prime ∧ Odd p ∧ 2 ^ (p-1) ≡ 1 [MOD p^2] :=
  pair_cover_many_wieferich hp (r := r) fun a => hc a.1 a.2

-- Avoidance with arbitrarily many ordinary primes.
example (P : Finset ℕ) (hp : OddPrimes P) (r : ℕ → ℕ)
    (h : ∀ W ⊆ P, (∀ p ∈ W, Wieferich p) → W.card ≤ 414) :
    ∃ i j : ℕ, ∀ p ∈ P, ¬2^i + 2^j ≡ r p [MOD p^2] := by
  by_contra! hn
  obtain ⟨W, sub, hw, hb⟩ := pair_cover_many_wieferich hp (r := r) fun a => hn a.1 a.2
  have := h W sub hb
  omega

-- A nonzero target with order 364 is covered at a cost of at most 1/728.
example : ((pairHits 364 1093 2).card : ℚ) ≤ 182 := by
  have hw : Wieferich 1093 := ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩
  have h := pairHits_nonzero_cost (b := 2) (L := 364) hw
    (by rw [known_square_orders.1]) (by decide)
  exact h.trans_eq (by norm_num)

-- At even order the zero target fills a full diagonal in one period.
example (p : ℕ) (hp : p.Prime) (ho : Odd p) (he : 2 ∣ squareOrder p) :
    (pairHits (squareOrder p) p 0).card = squareOrder p := by
  have h := pair_zero_card hp ho (dvd_refl (squareOrder p))
  rw [ite_eq_left he, pow_two (squareOrder p)] at h
  have h' := Nat.eq_of_mul_eq_mul_right (squareOrder_pos hp ho) h
  exact h'
