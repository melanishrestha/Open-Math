import Fiber
open Finset Erdos11
namespace ReviewerFiber

noncomputable section
open scoped Classical

def total (P : Finset ℕ) := (P.filter fun p => p.Prime ∧ Odd p ∧
  2^(p-1) ≡ 1 [MOD p^2] ∧ p ≠ 1093 ∧ p ≠ 3511).card

theorem lower {W P : Finset ℕ} {k : ℕ} (hs : W ⊆ P) (hn : k ≤ W.card)
    (hw : ∀ p ∈ W, Wieferich p ∧ 100000 < p) : k ≤ total P := by
  refine hn.trans (card_le_card ?_)
  intro p h
  obtain ⟨⟨pp,po,pe⟩,hbig⟩ := hw p h
  exact mem_filter.mpr ⟨hs h, pp,po,pe,by omega,by omega⟩

theorem one_direct {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hc : ∀ j : ℕ, ∃ p ∈ P, (2^j) ≡ r p [MOD p^2]) :
    249 ≤ total P := by
  obtain ⟨c,he⟩ := (square_cover_iff_exponent_cover hp).mp ⟨r,hc⟩
  obtain ⟨W,hs,hn,hw⟩ := cover_fiber_count hp he
  exact lower hs hn hw

theorem two_direct {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hc : ∀ i j : ℕ, ∃ p ∈ P, (2^i+2^j) ≡ r p [MOD p^2]) :
    314 ≤ total P := by
  obtain ⟨W,hs,hn,hw⟩ := two_cover_fiber_count (r := r) hp fun z => hc z.1 z.2
  exact lower hs hn hw

#print axioms one_direct
#print axioms two_direct
end
end ReviewerFiber
