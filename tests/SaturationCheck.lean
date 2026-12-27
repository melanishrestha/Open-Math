import Saturation
open Erdos11

variable (p q k L : ℕ) (P : Finset ℕ) (c r : ℕ → ℕ)
noncomputable abbrev m (p : ℕ) := orderOf (2 : ZMod (p^2))
abbrev oddprimes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ Odd p
abbrev wf (p : ℕ) := p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]
abbrev topPrime (p q : ℕ) :=
  q.Prime ∧ q ∣ m p ∧ ∀ d : ℕ, d.Prime → d ∣ m p → d ≤ q
abbrev classes (P : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD m p]
abbrev minimalClasses (P : Finset ℕ) (c : ℕ → ℕ) :=
  classes P c ∧ ∀ T ⊂ P, ¬ classes T c
noncomputable abbrev high (P : Finset ℕ) (q k : ℕ) :=
  P.filter fun p => k < (m p).factorization q
abbrev pairs (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ i j : ℕ, ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]
abbrev cluster (P : Finset ℕ) :=
  ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, max 2 (q-1) ≤ W.card ∧
    ∀ w ∈ W, wf w ∧ topPrime w q ∧ q < w ∧ q ∣ w-1
abbrev further (P : Finset ℕ) :=
  ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, 2 ≤ W.card ∧
    (if q = 13 then 10 else q-1) ≤ W.card ∧
    ∀ w ∈ W, wf w ∧ w ≠ 1093 ∧ w ≠ 3511 ∧ topPrime w q

example (hp : p.Prime) (ho : Odd p) : m p ∣ p * (p-1) := squareOrder_dvd hp ho
example (hp : p.Prime) (ho : Odd p) : 0 < m p := squareOrder_pos hp ho
example (hp : p.Prime) (ho : Odd p) : orderOf (2 : ZMod p) ∣ p-1 := prime_order_dvd hp ho
example (hp : p.Prime) (ho : Odd p) : wf p ↔ ¬ p ∣ m p := wieferich_iff hp ho
example (hp : p.Prime) (ho : Odd p) (hw : ¬ wf p) :
    p * orderOf (2 : ZMod p) ∣ m p := ordinary_order_dvd hp ho hw
example (hc : classes P c) : ∃ S ⊆ P, S.Nonempty ∧ minimalClasses S c :=
  minimal_exponent_subcover hc
example (hp : oddprimes P) (hc : minimalClasses P c) (hq : q.Prime)
    (hs : (high P q k).Nonempty) :
    q^(L-k) ≤ ∑ p ∈ high P q k, q^(L-(m p).factorization q) :=
  weighted_saturation hp hc hq hs L
example (hp : oddprimes P) (hc : minimalClasses P c) (hq : q.Prime)
    (hs : (high P q k).Nonempty) : q ≤ (high P q k).card :=
  slice_saturation hp hc hq hs
example (hp : oddprimes P) (hc : minimalClasses P c) (hq : q.Prime)
    (hs : ∃ p ∈ P, q ∣ m p) : q ≤ (P.filter fun p => q ∣ m p).card :=
  prime_saturation hp hc hq hs
example (hp : oddprimes P) (hc : classes P c) : cluster P := cover_wieferich_cluster hp hc
example (hp : oddprimes P) (hc : pairs P r) : ∃ c, classes P c :=
  exponent_cover_of_two_cover hp (r := r) (fun ij => hc ij.1 ij.2)
example (hp : oddprimes P) (hc : pairs P r) : cluster P :=
  two_cover_wieferich_cluster hp (r := r) (fun ij => hc ij.1 ij.2)
example : m 1093 = 364 ∧ m 3511 = 1755 := known_square_orders
example (hp : oddprimes P) (hc : classes P c) : further P := cover_new_wieferich hp hc
example (hp : oddprimes P) (hc : pairs P r) : further P :=
  two_cover_new_wieferich hp (r := r) (fun ij => hc ij.1 ij.2)

example (hp : oddprimes P) (hn : ∀ w ∈ P, wf w → w = 1093 ∨ w = 3511) : ¬ classes P c := by
  intro hc
  obtain ⟨_, _, W, hsub, hsize, _, h⟩ := cover_new_wieferich hp hc
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨hf, h1, h2, _⟩ := h w hw
  exact (hn w (hsub hw) hf).elim h1 h2
