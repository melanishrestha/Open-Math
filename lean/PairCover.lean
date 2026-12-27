module

public import PairGrid
public import PairCost
public import PairZero
public import OrderCount

@[expose] public section

namespace Erdos11
open Finset

variable {P : Finset ℕ} {r : ℕ → ℕ}

/-- A subcover in which each prime has an exclusive witness. -/
theorem pair_irredundant
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ S ⊆ P, SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) S r ∧
      ∀ p ∈ S, ∃ i j : ℕ, 2 ^ i + 2 ^ j ≡ r p [MOD p ^ 2] ∧
        ∀ q ∈ S, 2 ^ i + 2 ^ j ≡ r q [MOD q ^ 2] → q = p := by
  classical
  let f := fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2
  let A := P.powerset.filter fun S => SquareCover f S r
  have ha : P ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hc⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image A card ⟨P, ha⟩
  obtain ⟨hs, hs'⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hs
  refine ⟨S, sub, hs', ?_⟩
  intro p hp
  have hn : ¬SquareCover f (S.erase p) r := by
    intro h
    exact (card_lt_card (erase_ssubset hp)).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩))
  unfold SquareCover at hn
  push Not at hn
  obtain ⟨a, ha⟩ := hn
  have hu (q : ℕ) (hq : q ∈ S) (h : f a ≡ r q [MOD q^2]) : q = p := by
    by_contra he
    exact ha q (mem_erase.mpr ⟨he, hq⟩) h
  obtain ⟨q, hq, he⟩ := hs' a
  have eq := hu q hq he
  subst q
  exact ⟨a.1, a.2, he, hu⟩

theorem pairHits_nonzero_cost {p L b : ℕ} (hw : Wieferich p) (hd : squareOrder p ∣ L)
    (hb : ¬ b ≡ 0 [MOD p ^ 2]) :
    ((pairHits L p b).card : ℚ) ≤ (L : ℚ)^2 * (1/728) := by
  have ht := squareOrder_pos hw.1 hw.2.1
  have he := pairHits_bound hw.1 hw.2.1 hd b
  have hh := pairCost_nonzero_le (wieferich_order_lower hw) (pairValues_le_half hw hb L)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg (L : ℚ)))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm ((L : ℚ)^2)]
  exact_mod_cast he

open scoped Classical in
/-- Any assignment of local cell-count bounds must carry enough mass on
the Wieferich primes. Ordinary primes are summed over their true periods. -/
theorem pair_mass_required (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r)
    (c : ℕ → ℚ)
    (hs : ∀ p ∈ P, Wieferich p →
      ((pairHits (coverPeriod P) p (r p)).card : ℚ) ≤ (coverPeriod P : ℚ)^2 * c p) :
    667 / 1000 < ∑ p ∈ P.filter Wieferich, c p := by
  classical
  let L := coverPeriod P
  let F := fun p => pairHits L p (r p)
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')
  have sub : range L ×ˢ range L ⊆ P.biUnion F := by
    intro a ha
    obtain ⟨p, hm, he⟩ := hc a
    exact mem_biUnion.mpr ⟨p, hm, mem_filter.mpr ⟨ha, he⟩⟩
  have hsum : L^2 ≤ ∑ p ∈ P, (F p).card := by
    simpa only [card_product, card_range, pow_two] using
      (card_le_card sub).trans card_biUnion_le
  let U := P.filter (fun p => ¬ Wieferich p)
  let W := P.filter Wieferich
  have ho := ordinary_mass (P := U) (fun _ h => hp _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have hfull : 1 ≤ (∑ p ∈ W, c p) + ∑ p ∈ U, 1 / (squareOrder p : ℚ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (L : ℚ)^2 by positivity)
    rw [mul_one]
    calc
      _ ≤ ((∑ p ∈ P, (F p).card : ℕ) : ℚ) := by exact_mod_cast hsum
      _ ≤ _ := by
        rw [Nat.cast_sum, ← sum_filter_add_sum_filter_not P Wieferich, mul_add, mul_sum, mul_sum]
        exact add_le_add (sum_le_sum fun p h =>
          hs p (mem_filter.mp h).1 (mem_filter.mp h).2)
          (sum_le_sum fun p h => pairHits_cost (hp _ (mem_filter.mp h).1).1
            (hp _ (mem_filter.mp h).1).2 (dvd_lcm (f := squareOrder) (mem_filter.mp h).1) _)
  change 667 / 1000 < ∑ p ∈ W, c p
  linarith only [hfull, ho]

/-- A finite simultaneous cover of all two-power sums forces at least
415 distinct base-two Wieferich primes. -/
theorem pair_cover_many_wieferich (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ W ⊆ P, 415 ≤ W.card ∧ ∀ p ∈ W, Wieferich p := by
  classical
  obtain ⟨S, sub, cov, exc⟩ := pair_irredundant hc
  have hS : OddPrimes S := fun p h => hp p (sub h)
  let W := S.filter Wieferich
  let Z := W.filter (fun p => r p ≡ 0 [MOD p^2])
  let c := fun p => if r p ≡ 0 [MOD p^2] then (1 / (squareOrder p : ℚ)) else 1/728
  have hW : W ⊆ S := filter_subset _ _
  have hZ : Z ⊆ W := filter_subset _ _
  have hw : ∀ p ∈ W, Wieferich p := fun _ h => (mem_filter.mp h).2
  have hm : 667 / 1000 < ∑ p ∈ W, c p := by
    apply pair_mass_required hS cov
    intro p h hw'
    have hd : squareOrder p ∣ coverPeriod S := dvd_lcm (f := squareOrder) h
    dsimp only [c]
    split
    · exact pairHits_cost hw'.1 hw'.2.1 hd _
    · exact pairHits_nonzero_cost hw' hd (by assumption)
  have he (p : ℕ) (h : p ∈ Z) : 2 ∣ squareOrder p := by
    obtain ⟨i, j, hh, _⟩ := exc p (hW (hZ h))
    obtain ⟨k, hk, _⟩ := pair_zero_half_period (hw p (hZ h)).1 (hw p (hZ h)).2.1
      (hh.trans (mem_filter.mp h).2)
    exact ⟨k, hk⟩
  have hi : Set.InjOn squareOrder ↑Z := by
    intro p ph q qh eq
    obtain ⟨i, j, hh, hu⟩ := exc p (hW (hZ ph))
    obtain ⟨k, hk, ha⟩ := pair_zero_half_period (hw p (hZ ph)).1 (hw p (hZ ph)).2.1
      (hh.trans (mem_filter.mp ph).2)
    have hq := hw q (hZ qh)
    have hz := (pair_zero_iff_half_period (i := i) (j := j) hq.1 hq.2.1).mpr
      ⟨k, eq.symm.trans hk, ha⟩
    exact (hu q (hW (hZ qh)) (hz.trans (mem_filter.mp qh).2.symm)).symm
  refine ⟨W, hW.trans sub, ?_, hw⟩
  apply pairCost_card hZ (fun p h => wieferich_order_lower (hw p h)) he hi _ _ hm
  · intro p h
    simp [c, (mem_filter.mp h).2]
  · intro p h hn
    have hn' : ¬ r p ≡ 0 [MOD p^2] := fun e => hn (mem_filter.mpr ⟨h, e⟩)
    simp [c, hn']

#print axioms pair_irredundant
#print axioms pairHits_nonzero_cost
#print axioms pair_mass_required
#print axioms pair_cover_many_wieferich

end Erdos11
