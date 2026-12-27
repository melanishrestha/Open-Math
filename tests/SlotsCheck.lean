import Slots

open Finset Erdos11
open scoped Classical

namespace SlotsCheck

/-- Interpret all terms as powers, without using the project's tuple predicate. -/
theorem labels {k : ℕ} (P : Finset ℕ) (r : ℕ → ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p)
    (hc : ∀ u : Fin (k+1) → ℕ, ∃ p ∈ P, (∑ i, 2^(u i)) ≡ r p [MOD p^2])
    (hi : ∀ p ∈ P, ∃ u : Fin (k+1) → ℕ,
      ∀ t ∈ P, (∑ i, 2^(u i)) ≡ r t [MOD t^2] → t = p) :
    (∑ p ∈ P with ¬(2^(p-1) ≡ 1 [MOD p^2]), (p-2)) <
      (P.filter fun p => 2^(p-1) ≡ 1 [MOD p^2]).card := by
  have hmin : minimalTupleCover (k+1) P r := by
    refine ⟨hc,fun p h h' => ?_⟩
    obtain ⟨u,hu⟩ := hi p h
    obtain ⟨q,hq,he⟩ := h' u
    exact (mem_erase.mp hq).1 (hu q (mem_erase.mp hq).2 he)
  have hw : ∀ p ∈ P, Wieferich p ↔ 2^(p-1) ≡ 1 [MOD p^2] :=
    fun p h => ⟨fun e => e.2.2, fun e => ⟨(hp p h).1,(hp p h).2,e⟩⟩
  have h₁ : (P.filter fun p => ¬Wieferich p) =
      (P.filter fun p => ¬(2^(p-1) ≡ 1 [MOD p^2])) :=
    filter_congr fun p h => not_congr (hw p h)
  have h₂ : P.filter Wieferich = (P.filter fun p => 2^(p-1) ≡ 1 [MOD p^2]) :=
    filter_congr hw
  rw [← h₁,← h₂]
  exact tuple_ordinary_budget hp hmin

theorem two_sites {P : Finset ℕ} {c : ℕ → ℕ} (hp : OddPrimes P)
    (hc : MinimalExponentCover P c) (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hd : q ≠ r)
    (hu : ∃ p ∈ P, q ∣ orderOf (2 : ZMod (p^2)))
    (hv : ∃ p ∈ P, r ∣ orderOf (2 : ZMod (p^2))) :
    q+r ≤ P.card+1 := by
  have hn : (q,0) ≠ (r,0) := fun h => hd (congrArg Prod.fst h)
  have hm := simultaneous_saturation hp hc {(q,0),(r,0)}
    ⟨(q,0),mem_insert_self ..⟩ (by
      intro z h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · simpa only [Nat.zero_add,pow_one,squareOrder] using And.intro hq hu
      · simpa only [Nat.zero_add,pow_one,squareOrder] using And.intro hr hv)
  have hlt := hm.trans_le (card_le_card (filter_subset ..))
  rw [sum_insert (by simpa using hn : (q,0) ∉ ({(r,0)} : Finset (ℕ × ℕ))),
    sum_singleton] at hlt
  dsimp at hlt
  omega

end SlotsCheck

#print axioms SlotsCheck.labels
#print axioms SlotsCheck.two_sites
