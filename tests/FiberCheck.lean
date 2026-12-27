import Fiber

open Erdos11
namespace FiberCheck

variable (P : Finset ℕ) (c r : ℕ → ℕ) (a d : ℕ)
abbrev wf (p : ℕ) := p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]
abbrev primes (P : Finset ℕ) := ∀ p ∈ P, p.Prime ∧ Odd p
abbrev cover (P : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ i : ℕ, ∃ p ∈ P, i ≡ c p [MOD orderOf (2 : ZMod (p^2))]
abbrev large (P : Finset ℕ) (N : ℕ) :=
  ∃ S ⊆ P, N ≤ S.card ∧ ∀ p ∈ S, wf p ∧ p > 100000

example (h : ∀ p ∈ P, wf p ∧ p > 100000) :
    (∑ p ∈ P, 1 / (orderOf (2 : ZMod (p^2)) : ℚ)) ≤ ((P.card : ℚ) + 351/33)/390 :=
  large_fiber_weight P h
example : ∃ S ⊆ P, (∀ p ∈ S, wf p ∧ p > 100000) ∧
    wieferichMass P ≤ ((S.card : ℚ) + 351/33)/390 + 1/364 + 1/1755 := mass_fiber_bound P
example (hp : primes P) (hc : cover P c) : large P 249 := cover_fiber_count hp hc
example (hp : primes P) (hn : 3 ∉ P) (hc : cover P c) : large P 314 :=
  cover_without_three_fiber_count hp hn hc
example (hp : primes P) (hc : ∀ i j : ℕ, ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) :
    large P 314 := two_cover_fiber_count (r := r) hp (fun z => hc z.1 z.2)
example (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ ∃ m i : ℕ, Squarefree m ∧ a+d*t = m+2^i) :
    10^2490 < d := one_step_fiber hd ha h
example (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ ∃ m i j : ℕ, Squarefree m ∧ a+d*t = m+2^i+2^j) :
    10^3140 < d := two_step_fiber hd ha h

example : (2:ℕ)^33 < 100001^2 ∧ 100001^2 < 2^34 := by decide
example : (∑ i ∈ Finset.Ico (364:ℕ) 390, (390 - i)) = 351 := by decide +kernel
example : (667:ℚ)/1000 - 1/364 - 1/1755 - (248+351/33)/390 = 13859/27027000 := by norm_num
example : (2501:ℚ)/3000 - 1/364 - 1/1755 - (313+351/33)/390 = 13859/27027000 := by norm_num

#print axioms Erdos11.large_fiber_weight
#print axioms Erdos11.mass_fiber_bound
#print axioms Erdos11.cover_fiber_count
#print axioms Erdos11.cover_without_three_fiber_count
#print axioms Erdos11.two_cover_fiber_count
#print axioms Erdos11.one_step_fiber
#print axioms Erdos11.two_step_fiber

end FiberCheck
