import Roots

open Finset Erdos11

namespace KernelCheck

variable {N a b c d r x y z v m s t : ℕ}

example (hN : Odd N) (hab : a < r+1) (hbc : r+1 < c)
    (ha : N = m*x^2 + 2^a) (hb : N = m*y^2 + 2^(r+1)) (hc : N = m*z^2 + 2^c) :
    a = 0 ∧ m = 1 ∧ 2 ≤ r ∧ c = 2*r ∧ N = 2^(2*r)+1 ∧
    x = 2^r ∧ y+1 = 2^r ∧ z = 1 :=
  three_equal_multipliers hN hab hbc ha hb hc

example (r : ℕ) (h : 2 ≤ r) :
    let n := 2^(2*r)+1
    Odd n ∧ 0 < r+1 ∧ r+1 < 2*r ∧ n = (2^r)^2+2^0 ∧
      n = (2^r-1)^2+2^(r+1) ∧ n = 1^2+2^(2*r) :=
  equal_multiplier_family r h

example (A : Finset ℕ) (hn : Odd N)
    (h : ∀ j ∈ A, ∃ u, N = m*u^2+2^j) (h₀ : 0 ∉ A ∨ m ≠ 1) :
    A.card ≤ 2 := multiplier_card_le_two hn A h h₀

example (A M : Finset ℕ) (hn : Odd N)
    (h : ∀ j ∈ A, ∃ k ∈ M, ∃ u, N = k*u^2+2^j) (h₀ : 0 ∉ A ∨ 1 ∉ M) :
    A.card ≤ 2*M.card := multipliers_cover_bound hn A M h h₀

example (hst : s < t) (hs : N = m*x^2+s) (ht : N = m*y^2+t) :
    N ∈ collisionCandidates s t ∧ (collisionCandidates s t).card ≤ (t-s).divisors.card^2 :=
  ⟨collision_mem hst hs ht, collision_candidates_card s t⟩

example (A S : Finset ℕ)
    (h : ∀ n ∈ A, ∃ i ∈ S, ∃ j ∈ S, i < j ∧ ∃ k u w, n = k*u^2+i ∧ n = k*w^2+j) :
    A.card ≤ ∑ i ∈ S, ∑ j ∈ S, (j-i).divisors.card^2 := collision_union_bound A S h

example (hst : s < t) :
    ∃ A : Finset ℕ, (∀ n : ℕ, n ∈ A ↔ t < n ∧ ∃ u : ℕ, (n-s)*(n-t) = u^2) ∧
      2*A.card+1 = (((t-s)/(t-s).gcd 4)^2).divisors.card :=
  ⟨exactInputs s t,fun _ => mem_exactInputs hst,card_exactInputs hst⟩

abbrev P (n i j u : ℕ) : Prop :=
  0 < i ∧ i < j ∧ 2^j < n ∧ (n-2^i)*(n-2^j) = u^2

example (hN : Odd N) (h₁ : P N a b x) (h₂ : P N c d y)
    (hs : c+d = a+b+2*r)
    (hr : ((2^r*x : ℕ) : ZMod N) = y ∨ ((2^r*x : ℕ) : ZMod N) = -(y : ZMod N)) :
    a = c ∧ b = d ∧ r = 0 := normalized_pairs_injective hN h₁ h₂ hs hr

example (hN : Odd N) (h : P N a b x) (hk : a+b = 2*r) :
    ¬ ((x : ZMod N) = (↑(2^r : ℕ)) ∨ (x : ZMod N) = -(↑(2^r : ℕ))) :=
  normalized_pair_nontrivial hN h hk

example {p : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h₁ : P (p^m) a b x) (h₂ : P (p^m) c d y) :
    Odd (a+b) ∧ a = c ∧ b = d :=
  ⟨prime_power_pair_odd hp ho hm h₁,prime_power_pair_unique hp ho hm h₁ h₂⟩

end KernelCheck
