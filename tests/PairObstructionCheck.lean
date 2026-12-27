import PairObstruction

set_option autoImplicit false
open Erdos11

-- Every bounded step is allowed, even when it has a large square factor.
example (a d : ℕ) (ha : Odd a) (h : d ∈ Set.Icc 1 (10^4143 : ℕ)) :
    ∃ t k b c : ℕ, Squarefree k ∧ a + d*t = k + 2^b + 2^c := by
  obtain ⟨t, k, b, c, hk, he⟩ := pair_exists_of_step_le h.1 ha h.2
  exact ⟨t, k, b, c, hk, he⟩

-- An even step preserves oddness in each later part of the progression.
example (a d : ℕ) (ha : Odd a) (hd : 0 < d) (he : Even d) (hb : d ≤ 10^4143) (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ Two (a + d*t) := by
  obtain ⟨t, ht⟩ := pair_exists_of_step_le hd (ha.add_even (he.mul_right N)) hb
  exact ⟨N+t, Nat.le_add_right .., by rwa [mul_add, ← add_assoc]⟩
