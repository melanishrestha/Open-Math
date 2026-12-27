import OrderCount

open Finset Erdos11
open scoped Classical
set_option autoImplicit false
namespace WeightAudit

-- Raw predicates and raw modular arithmetic to expose hidden scope changes.
abbrev good (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ Odd p
abbrev w (p : ℕ) := Nat.Prime p ∧ Odd p ∧ (2^(p-1)) % (p^2) = 1 % (p^2)
noncomputable abbrev d (p : ℕ) := orderOf (2 : ZMod (p ^ 2))
noncomputable abbrev L (P : Finset ℕ) := P.lcm d
abbrev cov (P : Finset ℕ) (c : ℕ → ℕ) := ∀ j : ℕ, ∃ p ∈ P, j % d p = c p % d p
abbrev scov (P : Finset ℕ) (r : ℕ → ℕ) := ∀ j : ℕ, ∃ p ∈ P, 2^j % (p^2) = r p % (p^2)
abbrev two (P : Finset ℕ) (r : ℕ → ℕ) :=
    ∀ i j : ℕ, ∃ p ∈ P, (2^i+2^j) % (p^2) = r p % (p^2)
noncomputable abbrev ww (P : Finset ℕ) := P.filter w
noncomputable abbrev mass (P : Finset ℕ) := ∑ p ∈ ww P, (1 : ℚ) / d p
noncomputable abbrev missedRaw (P : Finset ℕ) (c : ℕ → ℕ) :=
    range (L P) \ P.biUnion (fun p => (range (L P)).filter (fun j => j % d p = c p % d p))

theorem sliceTest (P : Finset ℕ) (c : ℕ → ℕ) (q k m : ℕ)
    (hp : good P) (hc : cov P c) (hmin : ∀ S ⊂ P, ¬ cov S c)
    (hq : Nat.Prime q) (hne : (P.filter fun p => k < (d p).factorization q).Nonempty) :
    q^(m-k) ≤ ∑ p ∈ P.filter (fun p => k < (d p).factorization q), q^(m-(d p).factorization q) :=
  weighted_saturation (q:=q) (k:=k) hp ⟨hc,hmin⟩ hq hne m

theorem clusterTest (P : Finset ℕ) (c : ℕ → ℕ) (hp : good P) (hc : cov P c) :
    ∃ q : ℕ, q.Prime ∧ ∃ S ⊆ P, max 2 (q-1) ≤ S.card ∧ ∀ p ∈ S,
      w p ∧ (q.Prime ∧ q ∣ d p ∧ ∀ r : ℕ, r.Prime → r ∣ d p → r ≤ q) ∧ q < p ∧ q ∣ p - 1 :=
  cover_wieferich_cluster hp hc

theorem periodTest (P : Finset ℕ) (b : ℕ → ℕ) (hp : good P)
    (hpos : ∀ p ∈ P, 0 < b p) (hmod : ∀ p ∈ P, (2^(b p)) % p = 1 % p) :
    (∑ p ∈ P, (1 : ℚ)/((p : ℚ) * b p)) < 333/1000 :=
  prime_period_weight_lt P b hp hpos hmod

theorem massEq (P : Finset ℕ) : mass P = wieferichMass P := by
  unfold mass wieferichMass
  apply sum_congr
  · ext p
    unfold ww
    rw [mem_filter,mem_filter]
    rfl
  · intros
    rfl

theorem missedEq (P : Finset ℕ) (c : ℕ → ℕ) : missedRaw P c = missed P c := by
  ext i
  simp only [missedRaw,missed,hitClass,mem_sdiff,mem_biUnion,mem_filter,mem_range]
  rfl

theorem gapTest (P : Finset ℕ) (hp : good P) (c : ℕ → ℕ) :
    (667:ℚ)/1000 - mass P < ((missedRaw P c).card : ℚ) / L P := by
  rw [massEq,missedEq]
  exact gap_lower hp c

theorem boundTest (p : ℕ) (hp : p.Prime) (ho : Odd p) (h : (2^(p-1))%(p^2)=1%(p^2)) :
    364 ≤ d p :=
  wieferich_order_lower ⟨hp,ho,h⟩

theorem directBound (p i : ℕ) (hp : w p) (hi : 0 < i) (h : (2^i)%(p^2)=1%(p^2)) :
    364 ≤ i := by
  have hd : d p ∣ i := by
    apply orderOf_dvd_of_pow_eq_one
    have he : 2^i ≡ 1 [MOD p^2] := h
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at he
    exact he
  exact (wieferich_order_lower hp).trans_le (Nat.le_of_dvd hi hd)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem exactEndpoint : w 1093 ∧ d 1093 = 364 ∧ w 3511 ∧ d 3511 = 1755 := by
  refine ⟨?_, known_square_orders.1, ?_, known_square_orders.2⟩
  all_goals
    unfold w
    rw [Nat.odd_iff]
    decide +kernel

theorem emptyPeriod : L ∅ = 1 := by simp [L]

theorem emptyGap (c : ℕ → ℕ) : gap ∅ c = 1 := by
  simp [gap,missed,coverPeriod]

theorem squaresMass (P : Finset ℕ) (r : ℕ → ℕ) (hp : good P) (hc : scov P r) :
    (667:ℚ)/1000 < mass P := by
  obtain ⟨c,hc'⟩ := (square_cover_iff_exponent_cover hp).mp ⟨r,hc⟩
  rw [massEq]
  exact mass_needed_for_cover hp hc'

theorem twoMass (P : Finset ℕ) (r : ℕ → ℕ) (hp : good P) (hc : two P r) :
    (667:ℚ)/1000 < mass P := by
  have hs : SquareCover (fun ij : ℕ × ℕ => 2^ij.1+2^ij.2) P r := fun ij => hc ij.1 ij.2
  obtain ⟨c,hc'⟩ := exponent_cover_of_two_cover hp hs
  rw [massEq]
  exact mass_needed_for_cover hp hc'

-- Re-derive the cardinal thresholds while erasing 3511 first.
theorem countTest (P : Finset ℕ) (hm : (667:ℚ)/1000 < mass P) :
    243 ≤ ((ww P).erase 3511).card ∧ 242 ≤ (((ww P).erase 3511).erase 1093).card := by
  let S := (ww P).erase 3511
  let f := fun p => (1:ℚ)/d p
  have hsubset : ww P ⊆ insert 3511 S := by
    intro p h
    by_cases he : p = 3511
    · simp [he]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨he,h⟩)
  have ub : mass P ≤ 1/1755 + (S.card : ℚ) * (1/364) := by
    calc
      _ ≤ ∑ p ∈ insert 3511 S, f p :=
        sum_le_sum_of_subset_of_nonneg hsubset (by intros; unfold f; positivity)
      _ = f 3511 + ∑ p ∈ S, f p := sum_insert (notMem_erase _ _)
      _ ≤ 1/1755 + ∑ _p ∈ S, (1:ℚ)/364 := by
        apply add_le_add
        · dsimp only [f, d]
          rw [show orderOf (2 : ZMod (3511^2)) = 1755 from known_square_orders.2]
          norm_num
        · refine sum_le_sum fun p h => ?_
          have hw : w p := (mem_filter.mp (mem_of_mem_erase h)).2
          have hh : 364 ≤ d p := wieferich_order_lower hw
          apply one_div_le_one_div_of_le (by norm_num)
          exact_mod_cast hh
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hs : 242 < (S.card : ℚ) := by linarith
  have hs' : 242 < S.card := by exact_mod_cast hs
  exact ⟨hs', Nat.le_trans (show 242 ≤ S.card-1 by omega) pred_card_le_card_erase⟩
end WeightAudit

#print axioms Erdos11.squareOrder_dvd
#print axioms Erdos11.squareOrder_pos
#print axioms Erdos11.prime_order_dvd
#print axioms Erdos11.wieferich_iff
#print axioms Erdos11.ordinary_order_dvd
#print axioms Erdos11.minimal_exponent_subcover
#print axioms Erdos11.weighted_saturation
#print axioms Erdos11.slice_saturation
#print axioms Erdos11.prime_saturation
#print axioms Erdos11.cover_wieferich_cluster
#print axioms Erdos11.exponent_cover_of_two_cover
#print axioms Erdos11.two_cover_wieferich_cluster
#print axioms Erdos11.known_square_orders
#print axioms Erdos11.cover_new_wieferich
#print axioms Erdos11.two_cover_new_wieferich
#print axioms Erdos11.prime_period_weight_lt
#print axioms Erdos11.gap_lower
#print axioms Erdos11.gap_pos_of_mass
#print axioms Erdos11.gap_eq_zero_of_cover
#print axioms Erdos11.mass_needed_for_cover
#print axioms Erdos11.wieferich_order_lower
#print axioms Mathlib.Tactic.Primality.prime_of_lucasCheck
#print axioms WeightAudit.sliceTest
#print axioms WeightAudit.clusterTest
#print axioms WeightAudit.periodTest
#print axioms WeightAudit.massEq
#print axioms WeightAudit.missedEq
#print axioms WeightAudit.gapTest
#print axioms WeightAudit.boundTest
#print axioms WeightAudit.directBound
#print axioms WeightAudit.exactEndpoint
#print axioms WeightAudit.emptyPeriod
#print axioms WeightAudit.emptyGap
#print axioms WeightAudit.squaresMass
#print axioms WeightAudit.twoMass
#print axioms WeightAudit.countTest

open Finset Erdos11
open scoped Classical
set_option autoImplicit false
namespace DirectAudit

abbrev Good (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ Odd p
abbrev W (p : ℕ) := Nat.Prime p ∧ Odd p ∧ 2^(p-1) % p^2 = 1 % p^2
abbrev Covered (P : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ j : ℕ, ∃ p ∈ P, j % orderOf (2 : ZMod (p^2)) = c p % orderOf (2 : ZMod (p^2))
abbrev Twocov (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ i j : ℕ, ∃ p ∈ P, (2^i+2^j) % p^2 = r p % p^2

theorem newPrimes (p : ℕ) (hp : W p) (h1 : p ≠ 1093) (h2 : p ≠ 3511) : 100000 < p :=
  wieferich_gt hp h1 h2

theorem count (P : Finset ℕ) (c : ℕ → ℕ) (hp : Good P) (hc : Covered P c) :
    ∃ S ⊆ P, 243 ≤ S.card ∧ ∀ p ∈ S, W p :=
  cover_many_wieferich hp hc

theorem largeCount (P : Finset ℕ) (c : ℕ → ℕ) (hp : Good P) (hc : Covered P c) :
    ∃ S ⊆ P, 242 ≤ S.card ∧ ∀ p ∈ S, W p ∧ 100000 < p :=
  cover_further_wieferich hp hc

theorem twoLargeCount (P : Finset ℕ) (r : ℕ → ℕ) (hp : Good P) (hc : Twocov P r) :
    ∃ S ⊆ P, 242 ≤ S.card ∧ ∀ p ∈ S, W p ∧ 100000 < p :=
  two_power_cover_further (r:=r) hp (fun ij => hc ij.1 ij.2)

theorem twoCount (P : Finset ℕ) (r : ℕ → ℕ) (hp : Good P) (hc : Twocov P r) :
    ∃ S ⊆ P, 243 ≤ S.card ∧ ∀ p ∈ S, W p := by
  obtain ⟨c,h⟩ := exponent_cover_of_two_cover (r:=r) hp (fun ij => hc ij.1 ij.2)
  exact cover_many_wieferich hp h

theorem oneStep (a d : ℕ) (hd : 0 < d) (ha : Odd a)
    (hf : ∀ t : ℕ, ¬ ∃ k j : ℕ, Squarefree k ∧ a + d*t = k + 2^j) :
    (10 : ℕ)^2420 < d :=
  one_step_gt hd ha hf

theorem twoStep (a d : ℕ) (hd : 0 < d) (ha : Odd a)
    (hf : ∀ t : ℕ, ¬ ∃ k i j : ℕ, Squarefree k ∧ a + d*t = k + 2^i + 2^j) :
    (10 : ℕ)^2420 < d :=
  two_step_gt hd ha hf

-- Independent extraction of a progression's square factors. Shift by +1
-- in the index and absorb the factor 2 by lifting the residue mod p².
theorem stepFactors (a d : ℕ) (hd : 0 < d) (ha : Odd a)
    (hf : ∀ t i k : ℕ, Squarefree k → a + d*t ≠ k + 2^(i+1)) :
    ∃ S : Finset ℕ, 242 ≤ S.card ∧ ∀ p ∈ S, W p ∧ p > 100000 ∧ p^2 ∣ d := by
  let f : ℕ → ℕ := fun j => 2^(j+1)
  have hbad : ∀ t : ℕ, Avoids f (a + d*t) := hf
  have hmatch := (avoids_progression_iff f a hd).mp hbad
  let P := d.primeFactors.filter (fun p => p ≠ 2 ∧ p^2 ∣ d)
  have hp : OddPrimes P := by
    intro p h
    obtain ⟨h',hne,_⟩ := mem_filter.mp h
    have hp := Nat.prime_of_mem_primeFactors h'
    exact ⟨hp,hp.odd_of_ne_two hne⟩
  let r := fun p => a * ((p^2+1)/2)
  have hcov : SquareCover (fun j : ℕ => 2^j) P r := by
    intro j
    obtain ⟨p,hp',hd',he⟩ := hmatch j
    have hne : p ≠ 2 := by
      rintro rfl
      have ha' := Nat.odd_iff.mp ha
      have he' : 2^(j+1) % 4 = a % 4 := he
      rw [pow_succ] at he'
      omega
    have hodd : Odd (p^2) := (hp'.odd_of_ne_two hne).pow
    have hdouble : 2 * ((p^2+1)/2) = 1 + p^2 := by
      have := Nat.odd_iff.mp hodd
      omega
    have hm : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp', (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd', hd.ne'⟩, hne, hd'⟩
    refine ⟨p,hm,?_⟩
    have hh := he.mul_right ((p^2+1)/2)
    unfold f at hh
    rw [pow_succ (2:ℕ) j, mul_assoc, hdouble] at hh
    have hcon : (1:ℕ) ≡ 1+p^2 [MOD p^2] := Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)
    simpa only [mul_one] using (hcon.mul_left (2^j)).trans hh
  obtain ⟨c,hc⟩ := (square_cover_iff_exponent_cover hp).mp ⟨r,hcov⟩
  obtain ⟨S,hs,hnum,ht⟩ := cover_further_wieferich hp hc
  exact ⟨S,hnum,fun p h => ⟨(ht p h).1,(ht p h).2,(mem_filter.mp (hs h)).2.2⟩⟩
end DirectAudit
#print axioms Erdos11.wieferich_gt
#print axioms Erdos11.cover_many_wieferich
#print axioms Erdos11.cover_further_wieferich
#print axioms Erdos11.two_power_cover_further
#print axioms Erdos11.one_step_gt
#print axioms Erdos11.two_step_gt
#print axioms DirectAudit.newPrimes
#print axioms DirectAudit.count
#print axioms DirectAudit.largeCount
#print axioms DirectAudit.twoLargeCount
#print axioms DirectAudit.twoCount
#print axioms DirectAudit.oneStep
#print axioms DirectAudit.twoStep
#print axioms DirectAudit.stepFactors


open Finset Erdos11
open scoped Classical
set_option autoImplicit false

namespace ScopeAudit

theorem combined (P : Finset ℕ) (h : (667:ℚ)/1000 < WeightAudit.mass P) :
    ∃ T ⊆ P, 243 ≤ T.card ∧
      (∀ p ∈ T, WeightAudit.w p ∧ p ≠ 3511) ∧
      ∃ S ⊆ T, 242 ≤ S.card ∧ ∀ p ∈ S, WeightAudit.w p ∧ p > 100000 := by
  obtain ⟨hcount,hmore⟩ := WeightAudit.countTest P h
  let T := (WeightAudit.ww P).erase 3511
  have sub : T ⊆ P := fun _ hm => (mem_filter.mp (mem_of_mem_erase hm)).1
  have wt (p : ℕ) (h : p ∈ T) : WeightAudit.w p ∧ p ≠ 3511 :=
    ⟨(mem_filter.mp (mem_of_mem_erase h)).2,(mem_erase.mp h).1⟩
  refine ⟨T,sub,hcount,wt,T.erase 1093,erase_subset _ _,hmore,?_⟩
  intro p h
  obtain ⟨h1,h'⟩ := mem_erase.mp h
  obtain ⟨hw,h2⟩ := wt p h'
  exact ⟨hw,wieferich_gt hw h1 h2⟩

-- Fixed but possibly inactive residues do not affect the bound.
theorem activeTwos (P : Finset ℕ) (r : ℕ → ℕ) (hp : DirectAudit.Good P)
    (hcov : DirectAudit.Twocov P r) :
    ∃ S ⊆ P, 242 ≤ S.card ∧ ∀ p ∈ S, DirectAudit.W p ∧ p > 100000 ∧
      ∃ i j : ℕ, (2^i+2^j) % p^2 = r p % p^2 := by
  let A := P.filter fun p => ∃ i j : ℕ, (2^i+2^j) % p^2 = r p % p^2
  have hA : A ⊆ P := filter_subset _ _
  have hh : DirectAudit.Twocov A r := by
    intro i j
    obtain ⟨p,hm,h⟩ := hcov i j
    exact ⟨p, mem_filter.mpr ⟨hm,i,j,h⟩, h⟩
  obtain ⟨S,sub,hc,hg⟩ := DirectAudit.twoLargeCount A r (fun p h => hp p (hA h)) hh
  exact ⟨S,sub.trans hA,hc,fun p h => ⟨(hg p h).1,(hg p h).2,(mem_filter.mp (sub h)).2⟩⟩

-- Counterexample if "odd primes" is dropped for arbitrary square-cover residues.
theorem evenCounter :
    ∃ r : ℕ → ℕ, SquareCover (fun i : ℕ => 2^i) {2,3,5} r := by
  let r := fun p : ℕ => if p=2 then 0 else if p=3 then 1 else 2
  refine ⟨r,?_⟩
  rintro (_|_|i)
  · exact ⟨3,by simp,by decide⟩
  · exact ⟨5,by simp,by decide⟩
  · refine ⟨2,by simp,?_⟩
    change 2^(i+2) ≡ 0 [MOD (2:ℕ)^2]
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))

-- The two-power condition as stated includes repeated exponents.
theorem repeatedReduction (a d : ℕ) (hd : 0 < d) (ha : Odd a)
    (hf : ∀ t : ℕ, ¬ ∃ k i j : ℕ, Squarefree k ∧ a + d*t = k + 2^i + 2^j) :
    ∃ S : Finset ℕ, 242 ≤ S.card ∧ ∀ p ∈ S, DirectAudit.W p ∧ p > 100000 ∧ p^2 ∣ d := by
  apply DirectAudit.stepFactors a d hd ha
  intro t i k hk he
  exact hf t ⟨k,i,i,hk,by rw [he,pow_succ (2:ℕ) i,mul_two,add_assoc]⟩

end ScopeAudit
#print axioms ScopeAudit.combined
#print axioms ScopeAudit.activeTwos
#print axioms ScopeAudit.evenCounter
#print axioms ScopeAudit.repeatedReduction
