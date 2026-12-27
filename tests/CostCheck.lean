import Cost

open Filter Erdos11

namespace CostRef

theorem distinct_progression {P : Finset ℕ} {c : ℕ → ℕ} {L r : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p)
    (hc : ∀ j, 1 ≤ j → j ≤ L → ∃ p ∈ P, 2^j ≡ 2^(c p) [MOD p^2])
    (hr : 1 ≤ r) (hs : (4 * ∏ p ∈ P, p ^ 2) * r ≤ 2^L) :
    ∃ f : Fin r → ℕ, Function.Injective f ∧ ∀ i,
      1 < f i ∧ 2 ^ L < f i ∧ f i < 2 ^ (L+1) ∧ Odd (f i) ∧
      ∀ k j : ℕ, Squarefree k → f i ≠ k + 2 ^ j := by
  have hrun : RunCover P c L := by
    intro j hj hj'
    obtain ⟨p,h,he⟩ := hc j hj hj'
    exact ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mp he⟩
  obtain ⟨a,ha,hd,H⟩ := exceptions_of_run hp hrun hr hs
  refine ⟨fun i => a + (4 * ∏ p ∈ P, p ^ 2)*i.val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij))
  · intro i
    obtain ⟨hb,ho,hc'⟩ := H i.val i.isLt
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
    have h2 := lt_of_lt_of_le ha (Nat.le_add_right a ((4 * ∏ p ∈ P, p ^ 2)*i.val))
    exact ⟨lt_of_le_of_lt h1 h2,h2,hb,ho,fun k j hk he => hc' ⟨k,j,hk,he⟩⟩

theorem counterexamples_of_frequent_runs
    (h : ∃ᶠ L : ℕ in atTop, ∃ P c, OddPrimes P ∧ RunCover P c L ∧
      4 * ∏ p ∈ P, p ^ 2 ≤ 2 ^ L) :
    ¬ (∀ᶠ n : ℕ in atTop, Odd n → ∃ k j : ℕ, Squarefree k ∧ n = k + 2 ^ j) := by
  intro he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (run_cost_of_erdos_11 he)
  obtain ⟨L,hL,P,c,hp,hc,hcost⟩ := frequently_atTop.mp h N
  exact Nat.not_lt_of_ge hcost (hN L hL P c hp hc)

theorem free_powers {P : Finset ℕ} {c : ℕ → ℕ} {L : ℕ}
    (hp : OddPrimes P) (hc : RunCover P c L)
    (hm : ∃ h, 1 ≤ h ∧ ∀ p ∈ P, ¬ (2^h ≡ 2^(c p) [MOD p^2])) :
    ∃ b : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ L → ∃ p ∈ P, 2^j ≡ 2^(b p) [MOD p^2]) ∧
      ∀ p ∈ P, ¬ (2^(L+1) ≡ 2^(b p) [MOD p^2]) := by
  have hn : ¬ExponentCover P c := by
    intro h
    obtain ⟨j,_,hj⟩ := hm
    obtain ⟨p,hp',he⟩ := h j
    exact hj p hp' ((pow_two_modEq_iff (hp p hp').1 (hp p hp').2 _ _).mpr he)
  obtain ⟨b,hb,hb'⟩ := free_after_run hp hc hn
  refine ⟨b,?_,?_⟩
  · intro j hj hj'
    obtain ⟨p,h,he⟩ := hb j hj hj'
    exact ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr he⟩
  · intro p h he
    exact hb' ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mp he⟩

#print axioms distinct_progression
#print axioms counterexamples_of_frequent_runs
#print axioms free_powers
end CostRef
