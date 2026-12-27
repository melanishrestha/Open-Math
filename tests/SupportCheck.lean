import Support

open Finset Erdos11
namespace IndependentSupportCheck

variable {k p B t a : ℕ} {P Q : Finset ℕ} {r c : ℕ → ℕ}
noncomputable def period (p : ℕ) := orderOf (2 : ZMod (p^2))
noncomputable def per (Q : Finset ℕ) := Q.lcm period
def good (Q : Finset ℕ) := ∀ p ∈ Q, Nat.Prime p ∧ Odd p
def covers (m : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ e : Fin m → ℕ, ∃ p ∈ P, (∑ i, 2 ^ e i) ≡ r p [MOD p ^ 2]
def tight (m : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  covers m P r ∧ ∀ p ∈ P, ¬covers m (P.erase p) r
def row (Q : Finset ℕ) (c : ℕ → ℕ) (j : ℕ) := ∃ p ∈ Q, j ≡ c p [MOD period p]

noncomputable def holes (Q : Finset ℕ) (c : ℕ → ℕ) : ℚ :=
  (((range (per Q) \ Q.biUnion (fun p =>
    (range (per Q)).filter (fun j => j ≡ c p [MOD period p]))).card : ℚ) / per Q)

def threshold (B : ℕ) :=
  ∀ T : ℕ, B < T → ∀ Q : Finset ℕ, good Q → (∀ p ∈ Q, period p ≤ T) →
    ∀ c, 0 < holes Q c → 1 / (T : ℚ) < holes Q c

example (hp : 0 < period p) (hd : period p ∣ t) :
    (((range t).filter (fun i => i ≡ a [MOD period p])).card : ℚ) ≤
      (t : ℚ) * (1 / period p) := hitClass_bound hp a hd
example (hp : p.Prime) (ho : Odd p) (hq : good Q) (hn : ¬∀ i, row Q c i)
    (h : ∀ i : ℕ, row Q c i ∨ i ≡ a [MOD period p]) :
    period p ∣ per Q ∧ 0 < holes Q c ∧ holes Q c ≤ 1 / (period p : ℚ) :=
  completes_gap hp ho hq hn h
example (hp : good P) (hm : p ∈ P) (h : covers (k+1) P r)
    (hn : ¬covers (k+1) (P.erase p) r) :
    ∃ Q ⊆ P.erase p, ∃ c : ℕ → ℕ, period p ∣ per Q ∧
      0 < holes Q c ∧ holes Q c ≤ 1 / (period p : ℚ) :=
  indispensable_gap hp hm h hn
example (hb : threshold B) (hp : good P) (hc : tight (k+1) P r) :
    ∀ p ∈ P, period p ≤ B := max_order_of_threshold hb hp hc
example (hb : threshold B) :
    ∃ S : Finset ℕ, good S ∧
      ∀ k : ℕ, ∀ P : Finset ℕ, ∀ r, good P → tight (k+1) P r → P ⊆ S :=
  finite_support_of_threshold hb
example (h : covers k P r) : ∃ Q ⊆ P, tight k Q r := minimal_subcover h
example (h : k ≤ a) (h' : a + 2 ≤ 2^(k+1)) :
    ∃ e : Fin k → ℕ, (∑ i, 2 ^ e i) = a := powerSum_interval k a h h'
example (hp : good P) (h : covers k P r) : 2^(k+1) ≤ (∏ p ∈ P, p^2) + k :=
  tuple_cover_product hp h
example (hb : threshold B) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ P : Finset ℕ, good P → ∀ r, ¬covers k P r :=
  no_large_arity_of_threshold hb
end IndependentSupportCheck
