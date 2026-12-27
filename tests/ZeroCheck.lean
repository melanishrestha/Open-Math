import ZeroRoots

namespace ZeroCheck

open Erdos11

abbrev P (N a b v : ℕ) := a < b ∧ 2^b < N ∧ (N-2^a)*(N-2^b) = v^2

variable {N p m r a b c d v y h : ℕ}

example (hN : Odd N) (h₁ : P N a b v) (h₂ : P N c d y) (ho : Odd (a+b))
    (hs : c+d = a+b+2*h)
    (hr : ((2^h*v : ℕ) : ZMod N) = y ∨ ((2^h*v : ℕ) : ZMod N) = -(y : ZMod N)) :
    (a = c ∧ b = d) ∨
    (2 ≤ h ∧ N = 2^(2*h)+1 ∧ a=0 ∧ b=h+1 ∧ c=h+1 ∧ d=2*h) :=
  normalized_odd_binary_pairs hN h₁ h₂ ho hs hr

example (hp : p.Prime) (ho : Odd p) (hm : 0 < m) (h₁ : P (p^m) a b v)
    (h₂ : P (p^m) c d y) :
    (a=c ∧ b=d) ∨ ∃ s, 2 ≤ s ∧ p^m=2^(2*s)+1 :=
  prime_power_binary_pairs hp ho hm h₁ h₂

example (hp : p.Prime) (ho : Odd p) (hm : 0 < m) (hr : 2 ≤ r) (hn : p^m=2^(2*r)+1) :
    (∃ x, P (p^m) a b x) ↔
      (a=0 ∧ b=r+1) ∨ (a=0 ∧ b=2*r) ∨ (a=r+1 ∧ b=2*r) :=
  prime_power_binary_family hp ho hm hr hn

end ZeroCheck
