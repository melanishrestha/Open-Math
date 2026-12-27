module

public import PairCover
public import PairProgression

@[expose] public section

namespace Erdos11
open Finset

/-- A cover would use at least 413 Wieferich primes larger than 100000. -/
theorem pair_cover_large_wieferich {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ W ⊆ P, 413 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  obtain ⟨W, sub, hcard, hw⟩ := pair_cover_many_wieferich hp hc
  let T := W \ {1093, 3511}
  refine ⟨T, sdiff_subset.trans sub, ?_, ?_⟩
  · have h := le_card_sdiff {1093, 3511} W
    have h2 : ({1093, 3511} : Finset ℕ).card = 2 := by decide
    change 413 ≤ (W \ {1093, 3511}).card
    omega
  · intro p h
    obtain ⟨hm, hn⟩ := mem_sdiff.mp h
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact ⟨hw p hm, wieferich_gt (hw p hm) hn.1 hn.2⟩

/-- No progression with positive step at most 10^4143, starting at an odd
integer, consists entirely of failures for the two-power problem. -/
theorem pair_step_gt {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) : 10^4143 < d := by
  obtain ⟨P, hp, hdiv, r, hc⟩ := two_progression_cover hd ha h
  obtain ⟨W, sub, hW, hw⟩ := pair_cover_many_wieferich hp hc
  rw [show 4143 = ((415:ℕ) - 2) * 10 + 13 by decide]
  exact wieferich_step_gt_of_card hd hw (fun p h => hdiv p (sub h)) (by decide) hW

theorem pair_exists_of_step_le {a d : ℕ} (hd : 0 < d) (ha : Odd a) (he : d ≤ 10^4143) :
    ∃ t : ℕ, Two (a + d*t) := by
  by_contra! h
  exact he.not_gt (pair_step_gt hd ha h)

#print axioms pair_cover_large_wieferich
#print axioms pair_step_gt
#print axioms pair_exists_of_step_le

end Erdos11
