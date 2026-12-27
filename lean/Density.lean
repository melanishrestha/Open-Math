module

public import Patterns

/-!
# A density criterion for an arbitrary family of shifts

Approximate the failure set from within by whole progressions of failures.
The prime two is included in the finite cutoff. No regularity or growth
condition is imposed on the family.
-/

@[expose] public section

open Finset Filter
namespace Erdos11

variable {ι : Type*}

open scoped Classical in
noncomputable def countBelow (S : ℕ → Prop) (N : ℕ) : ℕ :=
  ((range N).filter S).card

/-- Natural density zero, using the error tolerances 1/k and counting below N. -/
def Sparse (S : ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, k * countBelow S N ≤ N

def ProgressionAt (S : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ t : ℕ, S (n + d*t)

open scoped Classical in
private theorem inspect_entry {S : ℕ → Prop} {N n : ℕ}
    (h : n ∈ (range N).filter S) : n ∈ range N ∧ S n := mem_filter.mp h

private theorem count_mono {S T : ℕ → Prop} {N M : ℕ} (hn : N ≤ M)
    (h : ∀ n, S n → T n) : countBelow S N ≤ countBelow T M := by
  classical
  apply card_le_card
  intro n hmem
  obtain ⟨hr, hs⟩ := mem_filter.mp hmem
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le hn), h n hs⟩

/-- At a given cutoff the modulus can be taken to be four times the
product of all the small prime squares. -/
theorem square_tail (f : ι → ℕ) (Y : ℕ) (hy : 2 ≤ Y) :
    let d := 4 * ∏ p ∈ (range (Y+1)).filter Nat.Prime, p^2
    0 < d ∧ Even d ∧ ∃ B : ℕ, ∀ C : ℕ, d * Y < C →
      countBelow (fun n => Avoids f n ∧ ¬∀ t : ℕ, Avoids f (n+d*t)) (d*Y*C)
        ≤ B + d*(2*C) := by
  classical
  let P := (range (Y+1)).filter Nat.Prime
  let d := 4 * ∏ p ∈ P, p^2
  have hd : 0 < d := Nat.mul_pos (by decide) (prod_pos fun p hp =>
    pow_pos (mem_filter.mp hp).2.pos 2)
  have he : Even d := (show Even 4 by decide).mul_right _
  have hg (a : ℕ) : ∃ s : ℕ, (∃ i, ∀ p ∈ P, ¬ f i ≡ a [MOD p^2]) →
      (∃ i, f i = s) ∧ ∀ p ∈ P, ¬ s ≡ a [MOD p^2] := by
    by_cases h : ∃ i, ∀ p ∈ P, ¬ f i ≡ a [MOD p^2]
    · obtain ⟨i,hi⟩ := h
      exact ⟨f i, fun _ => ⟨⟨i,rfl⟩, hi⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  let s (a : ℕ) := (hg a).choose
  let B := (range d).sup s + 1
  refine ⟨hd,he,B,?_⟩
  intro C hC
  change d * Y < C at hC
  let Q := (range C).filter fun p => Y < p ∧ Nat.Coprime p d
  let bad (a : ℕ) := Q.biUnion fun p =>
    (range (Y*C)).filter fun i => a + d*i ≡ s a [MOD p^2]
  let points (a : ℕ) := (bad a).image fun i => a + d*i
  have hb (a : ℕ) : (points a).card ≤ 2*C :=
    card_image_le.trans (one_shift_hits a d (s a) Y C (by omega) Q
      ((card_filter_le ..).trans_eq (card_range C)) (fun _ hm => (mem_filter.mp hm).2))
  have hbound : ((range B) ∪ (range d).biUnion points).card ≤ B + d*(2*C) := by
    refine (card_union_le ..).trans (Nat.add_le_add (card_range B).le ?_)
    refine card_biUnion_le.trans ((sum_le_sum (fun a _ => hb a)).trans ?_)
    rw [sum_const, card_range, smul_eq_mul]
  refine le_trans (card_le_card ?_) hbound
  intro n hm
  obtain ⟨hn,hfail,hno⟩ := inspect_entry hm
  have hn' : n < d*Y*C := mem_range.mp hn
  have hfail' : Avoids f n := hfail
  change ¬∀ t : ℕ, Avoids f (n+d*t) at hno
  by_cases hsmall : n < B
  · exact mem_union_left _ (mem_range.mpr hsmall)
  let a := n % d
  have ha : a ∈ range d := mem_range.mpr (Nat.mod_lt _ hd)
  have hpd (p : ℕ) (hp : p ∈ P) : p^2 ∣ d :=
    (dvd_prod_of_mem (fun q => q^2) hp).trans (dvd_mul_left ..)
  have hlocal : ∃ i, ∀ p ∈ P, ¬ f i ≡ a [MOD p^2] := by
    by_contra! h
    apply hno
    apply (avoids_progression_iff f n hd).mpr
    intro i
    obtain ⟨p,hp,hmatch⟩ := h i
    exact ⟨p,(mem_filter.mp hp).2,hpd p hp,
      hmatch.trans ((Nat.mod_modEq n d).of_dvd (hpd p hp))⟩
  obtain ⟨⟨i,hi⟩,hs⟩ := (hg a).choose_spec hlocal
  change f i = s a at hi
  change ∀ p ∈ P, ¬ s a ≡ a [MOD p^2] at hs
  have hlt : s a < n :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := s) ha)) (le_of_not_gt hsmall)
  have hns : ¬ Squarefree (n - s a) := by
    intro hsq
    exact hfail' i (n-s a) hsq (by rw [hi, Nat.sub_add_cancel hlt.le])
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p,hp,hdiv⟩ := hns
  rw [← pow_two] at hdiv
  have hmod : s a ≡ n [MOD p^2] := (Nat.modEq_iff_dvd' hlt.le).mpr hdiv
  have hnp : p ∉ P := fun h => hs p h (hmod.trans ((Nat.mod_modEq n d).symm.of_dvd (hpd p h)))
  have hlarge : Y < p :=
    lt_of_not_ge fun h => hnp (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hp⟩)
  have hcop : Nat.Coprime p d := by
    have h2 : p ≠ 2 := by omega
    have hc2 := (Nat.coprime_primes hp Nat.prime_two).mpr h2
    exact (show p.Coprime 4 from hc2.pow_right 2).mul_right
      (Nat.Coprime.prod_right fun q hq => ((Nat.coprime_primes hp (mem_filter.mp hq).2).mpr
        (fun heq => hnp (heq ▸ hq))).pow_right 2)
  have hpc : p < C := by
    have h1 : p^2 < C^2 := by
      calc
        _ ≤ n - s a := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
        _ ≤ n := Nat.sub_le ..
        _ < d * Y * C := hn'
        _ < C^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hC (by omega)
    exact lt_of_not_ge fun hle => (Nat.pow_le_pow_left hle 2).not_gt h1
  have hq : p ∈ Q := mem_filter.mpr ⟨mem_range.mpr hpc,hlarge,hcop⟩
  have hj : n/d < Y*C := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [show Y*C*d = d*Y*C by ring]
    exact hn')
  have heq : a+d*(n/d) = n := Nat.mod_add_div ..
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨n/d,
    mem_biUnion.mpr ⟨p,hq,mem_filter.mpr ⟨mem_range.mpr hj,by rw [heq]; exact hmod.symm⟩⟩,heq⟩⟩)


/-- Whole progressions suffice up to arbitrarily small upper density. The same
step works for all the included starting points at a given tolerance. -/
theorem periodic_approximation (f : ι → ℕ) (k : ℕ) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ ∀ᶠ N : ℕ in atTop,
      k * countBelow (fun n => Avoids f n ∧ ¬∀ t : ℕ, Avoids f (n+d*t)) N ≤ N := by
  let Y := 8*k+2
  obtain ⟨hd, he, B, hB⟩ := square_tail f Y (by dsimp [Y]; omega)
  let d := 4 * ∏ p ∈ (range (Y+1)).filter Nat.Prime, p^2
  let H := d*Y
  have hH : 0 < H := Nat.mul_pos hd (by dsimp [Y]; omega)
  refine ⟨d,hd,he,eventually_atTop.mpr ⟨H*H+H+2*k*B,?_⟩⟩
  intro N hN
  let C := N/H+1
  have hC : H < C := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hH).mpr (by omega))
  have hu : N ≤ H*C := by
    have hM := Nat.mod_add_div N H
    have hl := Nat.mod_lt N hH
    dsimp [C]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hv : H*C ≤ 2*N := by
    dsimp [C]
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_div_le N H
    omega
  have hmul : 4*k*(d*(2*C)) ≤ H*C := by
    calc
      _ = d*(8*k)*C := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [Y]; omega))
  refine (Nat.mul_le_mul_left k ((count_mono hu (fun _ hs => hs)).trans (hB C hC))).trans ?_
  rw [Nat.mul_add]
  change k*B + k*(d*(2*C)) ≤ N
  nlinarith only [hv, hmul, show 2*k*B ≤ N by omega]

/-- Outside all infinite progressions of odd failures the density is zero. -/
theorem sparse_nonperiodic (f : ι → ℕ) :
    Sparse (fun n => Odd n ∧ Avoids f n ∧
      ¬ProgressionAt (fun m => Odd m ∧ Avoids f m) n) := by
  intro k
  obtain ⟨d,hd,he,h⟩ := periodic_approximation f k
  refine h.mono fun N hN => le_trans (Nat.mul_le_mul_left k (count_mono le_rfl ?_)) hN
  rintro n ⟨ho,ha,hp⟩
  exact ⟨ha, fun hw => hp ⟨d,hd,fun t => ⟨ho.add_even (he.mul_right t), hw t⟩⟩⟩

theorem sparse_no_progression {S : ℕ → Prop} (h : Sparse S) (a : ℕ) :
    ¬ProgressionAt S a := by
  classical
  rintro ⟨d,hd,hs⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (2*d+1))
  let U := N+a+1
  let M := a + d*U
  have hu : U ≤ M := (Nat.le_mul_of_pos_left U hd).trans (Nat.le_add_left ..)
  have hc : (range U).card ≤ countBelow S M := by
    apply card_le_card_of_injOn (fun t => a+d*t)
    · intro t ht
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hd) _),hs t⟩
    · intro u _ v _ he
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  rw [card_range] at hc
  have hM : (2*d+1)*U ≤ M :=
    (Nat.mul_le_mul_left _ hc).trans (hN M (by dsimp [U] at *; omega))
  have hsmall : a < U := by dsimp [U]; omega
  dsimp [M] at hM
  nlinarith

/-- The density-zero problem for odd failures of *any* family of shifts
is equivalent to the exclusion of an entire progression of odd failures. -/
theorem sparse_iff_progression (f : ι → ℕ) :
    Sparse (fun n => Odd n ∧ Avoids f n) ↔
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a+d*t) ∧ Avoids f (a+d*t) := by
  constructor
  · rintro h ⟨a,ha⟩
    exact sparse_no_progression h a ha
  · intro h k
    refine (sparse_nonperiodic f k).mono fun N hN =>
      le_trans (Nat.mul_le_mul_left k (count_mono le_rfl ?_)) hN
    exact fun n hn => ⟨hn.1,hn.2,fun hp => h ⟨n,hp⟩⟩


/-- Density zero of the odd counterexamples is equivalent to the absence
of a finite exponent-class cover by the actual orders. -/
theorem sparse_one_iff :
    Sparse (fun n => Odd n ∧ ¬One n) ↔
      ¬ ∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c := by
  have h (n : ℕ) : ¬One n ↔ Avoids (fun j : ℕ => 2 ^ j) n :=
    ⟨fun hn j k hk he => hn ⟨k,j,hk,he⟩, by
      rintro hn ⟨k,j,hk,he⟩
      exact hn j k hk he⟩
  rw [← one_progression_iff]
  simp only [h]
  exact sparse_iff_progression _

/-- The same test for two powers, with exponent zero and repetitions allowed. -/
theorem sparse_two_iff :
    Sparse (fun n => Odd n ∧ ¬Two n) ↔
      ¬ ∃ P, OddPrimes P ∧ ∃ r,
        SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r := by
  have h (n : ℕ) : ¬Two n ↔
      Avoids (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) n := by
    constructor
    · rintro hn ⟨i,j⟩ k hk he
      exact hn ⟨k,i,j,hk,he.trans (Nat.add_assoc ..).symm⟩
    · rintro hn ⟨k,i,j,hk,he⟩
      exact hn (i,j) k hk (he.trans (Nat.add_assoc ..))
  rw [← two_progression_iff]
  simp only [h]
  exact sparse_iff_progression _

end Erdos11

#print axioms Erdos11.square_tail
#print axioms Erdos11.periodic_approximation
#print axioms Erdos11.sparse_nonperiodic
#print axioms Erdos11.sparse_no_progression
#print axioms Erdos11.sparse_iff_progression
#print axioms Erdos11.sparse_one_iff
#print axioms Erdos11.sparse_two_iff
