import Erdos11
import RefinedUpper
import Patterns
import RefinedLower
open Filter Erdos11

namespace RefinedAudit

def simultaneousCost (n : ℕ) : Set ℕ :=
  {c | ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ c = 2^a + 2^b ∧
    ¬ worksAt n (2^a + 2^b + 2^a) ∧ ¬ worksAt n (2^a + 2^b + 2^b)}

private theorem deny {n a b : ℕ} (h : repeatHit n a b) :
    ¬ worksAt n (2^a + 2^b + 2^a) := by
  rcases h with h|h|h
  all_goals
    rintro ⟨k,hk,rfl⟩
  · exact Nat.squarefree_iff_prime_squarefree.mp hk 3 (by decide)
      (Nat.add_modEq_right_iff.mp h)
  · exact Nat.squarefree_iff_prime_squarefree.mp hk 5 (by decide)
      (Nat.add_modEq_right_iff.mp h)
  · exact Nat.squarefree_iff_prime_squarefree.mp hk 11 (by decide)
      (Nat.add_modEq_right_iff.mp h)

private theorem flipped {n a b : ℕ} (h : repeatHit n b a) :
    ¬ worksAt n (2^a + 2^b + 2^b) := by
  rw [add_comm ((2:ℕ)^a)]
  exact deny h

theorem exact_away :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ¬ 5445 ∣ n ∧ IsLeast (simultaneousCost n) (2^41+2^31) := by
  apply repeated_window_sharp_away.mono
  rintro n ⟨ho,hd,hl⟩
  obtain ⟨a,b,ha,hab,hb,hs,hu,hv⟩ := pair_choice_away n hd
  have ht : (2:ℕ)^41 + 2^31 ≤ 2^a + 2^b := by
    exact le_of_not_gt fun h => (hl a b ha hab (.inr h)).elim (deny hu) (flipped hv)
  refine ⟨ho,hd,⟨a,b,ha,hab,le_antisymm ht hs,deny hu,flipped hv⟩,?_⟩
  rintro w ⟨i,j,hi,hj,rfl,fi,fj⟩
  exact le_of_not_gt fun h => (hl i j hi hj (.inr h)).elim fi fj

theorem exact_global :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ 5445 ∣ n ∧ IsLeast (simultaneousCost n) (2^57+2) := by
  apply repeated_window_sharp.mono
  rintro n ⟨ho,hl⟩
  have hd : 5445 ∣ n := by
    by_contra h
    obtain ⟨a,b,ha,hab,hb,_,hu,hv⟩ := pair_choice_away n h
    exact (hl a b ha hab (.inl (by omega))).elim (deny hu) (flipped hv)
  have hu : repeatHit n 1 57 := by right; right; omega
  have hv : repeatHit n 57 1 := by left; omega
  refine ⟨ho,hd,⟨1,57,by decide,by decide,by decide,deny hu,flipped hv⟩,?_⟩
  rintro w ⟨i,j,hi,hj,rfl,fi,fj⟩
  exact le_of_not_gt fun h => (hl i j hi hj (.inr h)).elim fi fj

end RefinedAudit
#print axioms RefinedAudit.exact_away
#print axioms RefinedAudit.exact_global
