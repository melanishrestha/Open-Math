module

public import Natural
public import Fiber

/-!
# An exact density-zero criterion on two prescribed diagonals

For an odd target n, use the diagonal of gap 3 if 3 divides n exactly
once and the diagonal of gap 1 otherwise. The exponent cover omitting
the prime three is precisely the obstruction to density one.
-/

@[expose] public section

open Finset Filter Topology
namespace Erdos11

def diagonalShift (g i : ℕ) : ℕ := 2^(i+1) + 2^(i+1+g)

def diagonalFailure (n : ℕ) : Prop :=
  Odd n ∧ Avoids (diagonalShift (oddGap n)) n

private theorem sparse_combine {S T U : ℕ → Prop} (h : ∀ n, S n → T n ∨ U n)
    (hT : Sparse T) (hU : Sparse U) : Sparse S := by
  classical
  intro k
  refine ((hT (2*k)).and (hU (2*k))).mono fun N hn => ?_
  have hcnt : countBelow S N ≤ countBelow T N + countBelow U N := by
    unfold countBelow
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro n hm
    obtain ⟨hr,hs⟩ := mem_filter.mp hm
    rcases h n hs with ht | hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,ht⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,hu⟩)
  have hmul := Nat.mul_le_mul_left k hcnt
  linarith only [hmul, hn.1, hn.2]

private theorem diagonal_progression {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, Avoids (diagonalShift (oddGap a)) (a+d*t)) :
    ∃ P, OddPrimes P ∧ 3 ∉ P ∧ ∃ c, ExponentCover P c := by
  let P := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d)
  have hp : OddPrimes P := fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2.1⟩
  have hh := (avoids_progression_iff _ a hd).mp h
  refine ⟨P.erase 3, (fun p hm => hp p (mem_erase.mp hm).2), notMem_erase _ _, ?_⟩
  apply diagonal_erase_three (r := fun _ => a) hp 1
  intro i
  obtain ⟨p,hprime,hdiv,hm⟩ := hh i
  have ho : Odd p := by
    apply hprime.odd_of_ne_two
    rintro rfl
    have hev : 2 ∣ diagonalShift (oddGap a) i :=
      dvd_add (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
      ((hm.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp hev)
  exact ⟨p, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv,
      hd.ne'⟩, ho, hdiv⟩, hm⟩

/-- A cover avoiding the prime three gives a whole progression of failures
already on the gap-one part of the selected test. -/
theorem diagonal_progression_of_cover {P : Finset ℕ} (hp : OddPrimes P) (h3 : 3 ∉ P)
    {c : ℕ → ℕ} (hc : ExponentCover P c) :
    ∃ a : ℕ, ¬3 ∣ a ∧ ProgressionAt diagonalFailure a := by
  obtain ⟨r,hr⟩ := (square_cover_iff_exponent_cover hp).mpr ⟨c,hc⟩
  have hcc : SquareCover (diagonalShift 1) P (fun p => r p * 3) := by
    intro i
    obtain ⟨p,hpm,h⟩ := hr (i+1)
    refine ⟨p,hpm,?_⟩
    rw [diagonalShift, pow_succ (2:ℕ) (i+1)]
    rw [show (2:ℕ)^(i+1)+2^(i+1)*2 = 2^(i+1)*3 by ring]
    exact h.mul_right 3
  let d := 4 * ∏ p ∈ P, p^2
  obtain ⟨a,ha,_,h⟩ := square_cover_progression hp hcc
  have hd : 0 < d := Nat.zero_lt_of_lt ha
  have hd3 : ¬3 ∣ d := by
    apply Nat.prime_three.coprime_iff_not_dvd.mp
    exact (show Nat.Coprime 3 4 by decide).mul_right
      (Nat.Coprime.prod_right fun p hm =>
        ((Nat.coprime_primes Nat.prime_three (hp p hm).1).mpr
          (fun he => h3 (he ▸ hm))).pow_right 2)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, ¬3 ∣ (a + d*j) := by
    by_cases h3a : 3 ∣ a
    · exact ⟨1,by rw [Nat.mul_one]; omega⟩
    · exact ⟨0,by simpa using h3a⟩
  refine ⟨a+d*j,hj,3*d,Nat.mul_pos (by decide) hd,fun t => ?_⟩
  have hg : ¬3 ∣ a+d*j+3*d*t := by
    have hdt : 3 ∣ 3*d*t := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    omega
  unfold diagonalFailure
  rw [oddGap, ite_eq_right (fun hh => hg hh.1),
    show a+d*j+3*d*t = a+d*(j+3*t) by ring]
  exact h (j+3*t)

/-- Density-zero equivalence for the prescribed gap as a function of n. -/
theorem diagonal_density_iff :
    Tendsto (frequency diagonalFailure) atTop (𝓝 0) ↔
      ¬ ∃ P, OddPrimes P ∧ 3 ∉ P ∧ ∃ c, ExponentCover P c := by
  rw [← sparse_iff_tendsto_zero]
  constructor
  · rintro h ⟨P,hp,h3,c,hc⟩
    obtain ⟨a,_,ha⟩ := diagonal_progression_of_cover hp h3 hc
    exact sparse_no_progression h a ha
  · intro h
    refine sparse_combine ?_ (sparse_nonperiodic (diagonalShift 1))
      (sparse_nonperiodic (diagonalShift 3))
    rintro n ⟨ho,ha⟩
    have hn : ¬ProgressionAt (fun m => Odd m ∧ Avoids (diagonalShift (oddGap n)) m) n := by
      rintro ⟨d,hd,hp⟩
      exact h (diagonal_progression hd ho fun t => (hp t).2)
    have hgap : oddGap n = 1 ∨ oddGap n = 3 := by unfold oddGap; split <;> simp
    rcases hgap with hg | hg
    · rw [hg] at ha hn
      exact Or.inl ⟨ho,ha,hn⟩
    · rw [hg] at ha hn
      exact Or.inr ⟨ho,ha,hn⟩

/-- A power-saving assumption is unnecessary for this density-one transfer. -/
theorem diagonal_of_one_density
    (h : Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0)) :
    Tendsto (frequency diagonalFailure) atTop (𝓝 0) := by
  apply diagonal_density_iff.mpr
  rintro ⟨P,hp,_,c,hc⟩
  exact density_one_power_iff.mp h ⟨P,hp,c,hc⟩

/-- A positive upper density of failures forces a large finite set of additional
Wieferich primes. This is the one-power statement. -/
theorem one_density_fiber
    (h : ¬Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0)) :
    ∃ S : Finset ℕ, 249 ≤ S.card ∧ ∀ p ∈ S, Wieferich p ∧ 100000 < p := by
  obtain ⟨P,hp,c,hc⟩ := not_not.mp (fun hn => h (density_one_power_iff.mpr hn))
  obtain ⟨S,_,hs,hw⟩ := cover_fiber_count hp hc
  exact ⟨S,hs,hw⟩

/-- The corresponding two-power statement, on the prescribed diagonal. -/
theorem diagonal_density_fiber
    (h : ¬Tendsto (frequency diagonalFailure) atTop (𝓝 0)) :
    ∃ S : Finset ℕ, 314 ≤ S.card ∧ ∀ p ∈ S, Wieferich p ∧ 100000 < p := by
  obtain ⟨P,hp,h3,c,hc⟩ := not_not.mp (fun hn => h (diagonal_density_iff.mpr hn))
  obtain ⟨S,_,hs,hw⟩ := cover_without_three_fiber_count hp h3 hc
  exact ⟨S,hs,hw⟩

end Erdos11

#print axioms Erdos11.diagonal_progression_of_cover
#print axioms Erdos11.diagonal_density_iff
#print axioms Erdos11.diagonal_of_one_density
#print axioms Erdos11.one_density_fiber
#print axioms Erdos11.diagonal_density_fiber
