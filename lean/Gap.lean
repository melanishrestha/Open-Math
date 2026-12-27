module

public import Saturation
public import Ordinary

/-!
# Necessary Wieferich mass in a finite cover

The uncovered fraction of a finite set of exponent classes is bounded below
uniformly in their choice of translates. In particular, a finite cover would
need a large contribution from Wieferich primes alone.
-/

@[expose] public section

open Finset
namespace Erdos11

noncomputable def hitClass (L p r : ℕ) : Finset ℕ :=
  (range L).filter fun j => j ≡ r [MOD squareOrder p]

/-- The exponents in a common period left uncovered by the prescribed classes. -/
noncomputable def missed (P : Finset ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  range (coverPeriod P) \ P.biUnion (fun p => hitClass (coverPeriod P) p (c p))

/-- An uncovered proportion computed exactly in the rationals. -/
noncomputable def gap (P : Finset ℕ) (c : ℕ → ℕ) : ℚ :=
  ((missed P c).card : ℚ) / coverPeriod P

open scoped Classical in
noncomputable def wieferichMass (P : Finset ℕ) : ℚ :=
  ∑ p ∈ P.filter Wieferich, 1 / (squareOrder p : ℚ)

theorem hitClass_bound {L p : ℕ} (h : 0 < squareOrder p) (r : ℕ)
    (hd : squareOrder p ∣ L) :
    ((hitClass L p r).card : ℚ) ≤ (L : ℚ) * (1 / squareOrder p) := by
  let m := squareOrder p
  have hc : (hitClass L p r).card ≤ (range (L/m)).card := by
    refine card_le_card_of_injOn (fun j => j/m) ?_ ?_
    · intro i hi
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul h, Nat.div_mul_cancel hd]
      exact mem_range.mp (mem_filter.mp hi).1
    · intro i hi j hj e
      have hm : i % m = j % m :=
        (show i % m = r % m from (mem_filter.mp hi).2).trans
          (show j % m = r % m from (mem_filter.mp hj).2).symm
      have hi' := Nat.mod_add_div i m
      have hj' := Nat.mod_add_div j m
      dsimp only at e
      rw [e, hm] at hi'
      exact hi'.symm.trans hj'
  rw [card_range] at hc
  have he := Nat.le_trans (Nat.mul_le_mul_right m hc) (Nat.div_mul_cancel hd).le
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast h)]
  exact_mod_cast he

theorem missing_weight (P : Finset ℕ) (c : ℕ → ℕ) (hp : OddPrimes P) :
    1 - (∑ p ∈ P, 1 / (squareOrder p : ℚ)) ≤ gap P c := by
  let L := coverPeriod P
  let F := fun p => hitClass L p (c p)
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun p h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')
  have sub : P.biUnion F ⊆ range L := by
    intro i h
    obtain ⟨p, _, hf⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hf).1
  have he : (missed P c).card + (P.biUnion F).card = L :=
    (card_sdiff_add_card_eq_card sub).trans (card_range L)
  have h1 : ((missed P c).card : ℚ) + (P.biUnion F).card = (L : ℚ) := by exact_mod_cast he
  have h2 : ((P.biUnion F).card : ℚ) ≤ (L : ℚ) * (∑ p ∈ P, 1 / (squareOrder p : ℚ)) := by
    calc
      _ ≤ ((∑ p ∈ P, (F p).card : ℕ) : ℚ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := by
        rw [Nat.cast_sum, mul_sum]
        exact sum_le_sum fun p h => hitClass_bound (squareOrder_pos (hp _ h).1 (hp _ h).2)
          (c p) (dvd_lcm (f := squareOrder) h)
  unfold gap
  rw [le_div_iff₀ (by exact_mod_cast hL), mul_comm]
  change (L : ℚ) * _ ≤ _
  linarith

theorem ordinary_mass {P : Finset ℕ} (hp : OddPrimes P)
    (hw : ∀ p ∈ P, ¬ Wieferich p) :
    (∑ p ∈ P, 1 / (squareOrder p : ℚ)) < 333 / 1000 := by
  let d := fun p => orderOf (2 : ZMod p)
  have hd (p : ℕ) (h : p ∈ P) : 0 < d p :=
    Nat.pos_of_dvd_of_pos (prime_order_dvd (hp p h).1 (hp p h).2)
      (Nat.sub_pos_of_lt (hp p h).1.one_lt)
  have he (p : ℕ) (_h : p ∈ P) : 2^(d p) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact pow_orderOf_eq_one _
  refine lt_of_le_of_lt (sum_le_sum ?_) (prime_period_weight_lt P d hp hd he)
  intro p h
  have pp := (hp p h).1.pos
  have pd := hd p h
  have hl := Nat.le_of_dvd (squareOrder_pos (hp p h).1 (hp p h).2)
    (ordinary_order_dvd (hp p h).1 (hp p h).2 (hw p h))
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hl

/-- The estimate is uniform in every translate c and every finite prime set. -/
theorem gap_lower {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ) :
    667 / 1000 - wieferichMass P < gap P c := by
  classical
  apply lt_of_lt_of_le _ (missing_weight P c hp)
  have h := ordinary_mass (P := P.filter (fun p => ¬ Wieferich p))
    (fun _ h => hp _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  unfold wieferichMass
  rw [← sum_filter_add_sum_filter_not P Wieferich]
  linarith

/-- A uniform upper bound of two thirds on the Wieferich mass forces a
uniform positive gap, including in systems with arbitrarily many ordinary primes. -/
theorem gap_pos_of_mass {P : Finset ℕ} (hp : OddPrimes P)
    (hm : wieferichMass P ≤ 2/3) (c : ℕ → ℕ) :
    (1 : ℚ) / 3000 < gap P c := by
  linarith [gap_lower hp c]

theorem gap_eq_zero_of_cover {P : Finset ℕ} {c : ℕ → ℕ} (hc : ExponentCover P c) :
    gap P c = 0 := by
  have he : missed P c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j h
    obtain ⟨p, pm, hr⟩ := hc j
    obtain ⟨hj, hn⟩ := mem_sdiff.mp h
    exact hn (mem_biUnion.mpr ⟨p, pm, mem_filter.mpr ⟨hj, hr⟩⟩)
  simp [gap, he]

theorem mass_needed_for_cover {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) :
    667 / 1000 < wieferichMass P := by
  have h := gap_lower hp c
  rw [gap_eq_zero_of_cover hc] at h
  linarith

#print axioms hitClass_bound
#print axioms missing_weight
#print axioms ordinary_mass
#print axioms gap_lower
#print axioms gap_pos_of_mass
#print axioms gap_eq_zero_of_cover
#print axioms mass_needed_for_cover

end Erdos11
