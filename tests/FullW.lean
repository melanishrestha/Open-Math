import WordCover
open Finset Erdos11
namespace ReviewerWord

noncomputable section
open scoped Classical

def total (P : Finset ℕ) := (P.filter fun p => p.Prime ∧ Odd p ∧
  2^(p-1) ≡ 1 [MOD p^2] ∧ p ≠ 1093 ∧ p ≠ 3511).card

theorem both {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hc : ∀ e : Fin (k+1) → ℕ, ∃ p ∈ P, (∑ i, 2^e i) ≡ r p [MOD p^2]) :
    66366 * 4^k < 100000 * total P ∧
    66368 * (∑ j ∈ range (k+1), Nat.choose 33 j) < 100000 * total P := by
  have incl {W : Finset ℕ} (hs : W ⊆ P) (hw : ∀ p ∈ W, Wieferich p ∧ 100000 < p) :
      W.card ≤ total P := by
    apply card_le_card
    intro p h
    obtain ⟨⟨pp,po,pe⟩,hbig⟩ := hw p h
    exact mem_filter.mpr ⟨hs h, pp,po,pe,by omega,by omega⟩
  constructor
  · obtain ⟨W,hs,hw,h⟩ := exponential_coverage_cost (r := r) (k := k) hp hc
    exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (incl hs hw))
  obtain ⟨W,hs,hw,h⟩ := binomial_coverage_cost (r := r) (d := 33) (k := k) le_rfl hp hc
  exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (incl hs hw))

theorem numeric : (667 : ℚ)/1000 - 1/364 - 1/1755 - 66368/100000 = 181/61425000 := by norm_num

#print axioms both
#print axioms numeric
end
end ReviewerWord
