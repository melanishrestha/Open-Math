module

public import Density
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Natural density from periodic inner approximations

The density of the odd failures exists. It is the supremum of the densities
of the periodic sets of odd failures. In particular the contribution of
progressions accounts for the entire density.
-/

@[expose] public section

open Finset Filter Topology
namespace Erdos11

variable {ι : Type*}

/-- Frequencies are measured among all natural numbers below N. -/
noncomputable def frequency (S : ℕ → Prop) (N : ℕ) : ℝ :=
  (countBelow S N : ℝ) / N

/-- Densities of finite unions of residue classes contained in S. -/
def innerDensities (S : ℕ → Prop) : Set ℝ :=
  {x | ∃ d : ℕ, 0 < d ∧ ∃ A ⊆ range d, (∀ n : ℕ, n % d ∈ A → S n) ∧
    (A.card : ℝ)/d = x}

private theorem inner_zero (S : ℕ → Prop) : (0:ℝ) ∈ innerDensities S := by
  exact ⟨1, by decide, ∅, empty_subset _, by simp, by simp⟩

private theorem inner_bdd (S : ℕ → Prop) : BddAbove (innerDensities S) := by
  refine ⟨1, ?_⟩
  rintro x ⟨d,hd,A,ha,_,rfl⟩
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hp, one_mul]
  exact_mod_cast (card_le_card ha).trans_eq (card_range d)

open scoped Classical in
private theorem entry {S : ℕ → Prop} {N n : ℕ} :
    n ∈ (range N).filter S ↔ n ∈ range N ∧ S n := mem_filter

private theorem periodic_count {d : ℕ} (hd : 0 < d)
    {A : Finset ℕ} (hA : A ⊆ range d) (N : ℕ) :
    A.card * (N/d) ≤ countBelow (fun n => n % d ∈ A) N ∧
    countBelow (fun n => n % d ∈ A) N ≤ A.card * (N/d+1) := by
  classical
  have hin : (A ×ˢ range (N/d)).card ≤ countBelow (fun n => n % d ∈ A) N := by
    refine card_le_card_of_injOn (fun t => t.1 + d*t.2) ?_ ?_
    · rintro ⟨a,t⟩ hm
      obtain ⟨ha,ht⟩ := mem_product.mp hm
      have hl : a < d := mem_range.mp (hA ha)
      have hk : t + 1 ≤ N/d := mem_range.mp ht
      have h1 : a + d*t < N := by
        calc
          _ < d*(t+1) := by rw [mul_add,mul_one]; omega
          _ ≤ d*(N/d) := Nat.mul_le_mul_left _ hk
          _ ≤ N := Nat.mul_div_le N d
      exact (entry (S := fun n => n % d ∈ A)).mpr ⟨mem_range.mpr h1, by
        change (a+d*t)%d ∈ A
        rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]⟩
    · rintro ⟨a,t⟩ hm ⟨b,u⟩ hn he
      have ha : a < d := mem_range.mp (hA (mem_product.mp hm).1)
      have hb : b < d := mem_range.mp (hA (mem_product.mp hn).1)
      change a + d*t = b + d*u at he
      have h := congrArg (· % d) he
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
      subst b
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he))
  have hout : countBelow (fun n => n % d ∈ A) N ≤ (A ×ˢ range (N/d+1)).card := by
    refine card_le_card_of_injOn (fun n => (n%d, n/d)) ?_ ?_
    · intro n hm
      obtain ⟨hn, ha⟩ := entry.mp hm
      exact mem_product.mpr ⟨ha, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hn).le))⟩
    · intro n _ m _ he
      have h := Nat.mod_add_div n d
      have he₁ : n%d = m%d := congrArg Prod.fst he
      have he₂ : n/d = m/d := congrArg Prod.snd he
      rwa [he₁, he₂, Nat.mod_add_div, eq_comm] at h
  rw [card_product,card_range] at hin hout
  exact ⟨hin,hout⟩

private theorem periodic_close {d : ℕ} (hd : 0 < d)
    {A : Finset ℕ} (hA : A ⊆ range d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (A.card : ℝ)/d - ε < frequency (fun n => n % d ∈ A) N ∧
      frequency (fun n => n % d ∈ A) N < (A.card : ℝ)/d + ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((A.card : ℝ)/ε)
  refine (eventually_gt_atTop M).mono fun N hN => ?_
  have hp : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hq : (0:ℝ) < d := by exact_mod_cast hd
  have hsmall : (A.card : ℝ) < (N : ℝ)*ε :=
    (div_lt_iff₀ he).mp (hM.trans (by exact_mod_cast hN))
  let y := countBelow (fun n => n % d ∈ A) N
  have h₁ : (A.card:ℝ)*N ≤ (y:ℝ)*d + (A.card:ℝ)*d := by
    have ha : N ≤ (N/d+1)*d := ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
    have hh := Nat.mul_le_mul_right d (periodic_count hd hA N).1
    have hh' : A.card*N ≤ y*d + A.card*d := by
      calc
        _ ≤ A.card*((N/d+1)*d) := Nat.mul_le_mul_left _ ha
        _ = A.card*(N/d)*d+A.card*d := by ring
        _ ≤ _ := Nat.add_le_add_right hh _
    exact_mod_cast hh'
  have h₂ : (y:ℝ)*d ≤ (A.card:ℝ)*N + (A.card:ℝ)*d := by
    have hh : y*d ≤ A.card*N + A.card*d := by
      calc
        _ ≤ A.card*(N/d+1)*d := Nat.mul_le_mul_right _ (periodic_count hd hA N).2
        _ = A.card*(N/d*d)+A.card*d := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self N d)) _
    exact_mod_cast hh
  change (A.card : ℝ)/d - ε < (y:ℝ)/N ∧ (y:ℝ)/N < (A.card : ℝ)/d + ε
  have h₃ := mul_lt_mul_of_pos_right hsmall hq
  constructor
  · field_simp
    linarith only [h₁,h₃]
  · field_simp
    linarith only [h₂,h₃]


private theorem frequency_mono {S T : ℕ → Prop}
    (h : ∀ n, S n → T n) (N : ℕ) : frequency S N ≤ frequency T N := by
  unfold frequency
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : countBelow S N ≤ countBelow T N := by
    refine card_le_card ?_
    intro n hn
    obtain ⟨hr,hs⟩ := entry.mp hn
    exact entry.mpr ⟨hr,h n hs⟩
  exact_mod_cast hh

private theorem upper_estimate {S T U : ℕ → Prop} {N k : ℕ}
    (h : ∀ n, S n → T n ∨ U n) (hN : 0 < N) (hk : 0 < k)
    (he : k * countBelow U N ≤ N) :
    frequency S N ≤ frequency T N + 1 / (k : ℝ) := by
  classical
  have hcnt : countBelow S N ≤ countBelow T N + countBelow U N := by
    unfold countBelow
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro n hn
    obtain ⟨hr,hs⟩ := entry.mp hn
    rcases h n hs with ht | hu
    · exact mem_union_left _ (entry.mpr ⟨hr,ht⟩)
    · exact mem_union_right _ (entry.mpr ⟨hr,hu⟩)
  have hnr : (0:ℝ) < N := by exact_mod_cast hN
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hcast : (countBelow S N : ℝ) ≤ (countBelow T N : ℝ) + countBelow U N :=
    by exact_mod_cast hcnt
  have htail : (k : ℝ)*countBelow U N ≤ (N:ℝ) := by exact_mod_cast he
  unfold frequency
  field_simp
  linarith only [htail, mul_le_mul_of_nonneg_left hcast hkr.le]

private theorem residue_inner (f : ι → ℕ) {d : ℕ} (hd : 0 < d) (he : Even d) :
    ∃ A ⊆ range d, ∀ n : ℕ, n % d ∈ A ↔ Odd n ∧ ∀ t : ℕ, Avoids f (n + d*t) := by
  classical
  let S (a : ℕ) := Odd a ∧ ∀ t : ℕ, Avoids f (a+d*t)
  refine ⟨(range d).filter S, filter_subset .., fun n => ?_⟩
  rw [mem_filter, and_iff_right (mem_range.mpr (Nat.mod_lt n hd))]
  have ho : Odd (n%d) ↔ Odd n := by
    simp only [Nat.odd_iff]
    rw [show (n%d)%2 = n%2 from (Nat.mod_modEq n d).of_dvd he.two_dvd]
  dsimp [S]
  rw [ho, avoids_progression_iff _ _ hd, avoids_progression_iff _ _ hd]
  refine and_congr_right fun _ => forall_congr' fun i => exists_congr fun p =>
    and_congr_right fun _ => and_congr_right fun hp => ?_
  have h := (Nat.mod_modEq n d).of_dvd hp
  exact ⟨fun hu => hu.trans h, fun hu => hu.trans h.symm⟩


/-- For any set of shifts the natural density of odd failures exists and
equals the supremum over periodic subsets of the failure set. -/
theorem failure_density (f : ι → ℕ) :
    let S := fun n => Odd n ∧ Avoids f n
    Tendsto (frequency S) atTop (𝓝 (sSup (innerDensities S))) := by
  let S := fun n => Odd n ∧ Avoids f n
  let v := sSup (innerDensities S)
  change Tendsto (frequency S) atTop (𝓝 v)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨z, hz, hlz⟩ := exists_lt_of_lt_csSup (s := innerDensities S)
      ⟨0,inner_zero S⟩ hl
    obtain ⟨d,hd,A,hA,hsub,rfl⟩ := hz
    refine (periodic_close hd hA (sub_pos.mpr hlz)).mono fun N hN =>
      lt_of_lt_of_le ?_ (frequency_mono (S := fun n => n%d ∈ A) hsub N)
    linarith only [hN.1]
  · intro u hu
    let ε := (u-v)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt he
    let k := j+1
    have hk : (1:ℝ)/(k:ℝ) < ε := by simpa [k] using hj
    obtain ⟨d,hd,hev,happrox⟩ := periodic_approximation f k
    obtain ⟨A,hA,hres⟩ := residue_inner f hd hev
    have hsub (n : ℕ) (hn : n%d ∈ A) : S n := by
      obtain ⟨ho,hp⟩ := (hres n).mp hn
      exact ⟨ho, by simpa using hp 0⟩
    have hle : (A.card:ℝ)/d ≤ v :=
      le_csSup (inner_bdd S) ⟨d,hd,A,hA,hsub,rfl⟩
    have hcov (n : ℕ) (hn : S n) :
        n%d ∈ A ∨ (Avoids f n ∧ ¬∀ t : ℕ, Avoids f (n+d*t)) := by
      by_cases h : ∀ t : ℕ, Avoids f (n+d*t)
      · exact Or.inl ((hres n).mpr ⟨hn.1,h⟩)
      · exact Or.inr ⟨hn.2,h⟩
    refine ((happrox.and (periodic_close hd hA he)).and (eventually_gt_atTop 0)).mono ?_
    rintro N ⟨⟨ha,hb⟩,hN⟩
    have h := upper_estimate (S := S) (T := fun n => n%d ∈ A)
      (U := fun n => Avoids f n ∧ ¬∀ t, Avoids f (n+d*t)) hcov hN (Nat.succ_pos j) ha
    have heq : ε+ε = u-v := by dsimp [ε]; ring
    linarith only [h,hle,hk,hb.2,heq]

/-- The integer test in Density is exactly convergence of frequencies to zero. -/
theorem sparse_iff_tendsto_zero (S : ℕ → Prop) :
    Sparse S ↔ Tendsto (frequency S) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro h
    constructor
    · intro l hl
      exact Eventually.of_forall fun N => hl.trans_le (by unfold frequency; positivity)
    · intro u hu
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt hu
      refine ((h (j+1)).and (eventually_gt_atTop 0)).mono ?_
      rintro N ⟨hn,hp⟩
      have hn' : ((j:ℝ)+1)*countBelow S N ≤ N := by exact_mod_cast hn
      have hp' : (0:ℝ) < N := by exact_mod_cast hp
      refine lt_of_le_of_lt ?_ hj
      unfold frequency
      rw [div_le_div_iff₀ hp' (by positivity), one_mul, mul_comm]
      exact hn'
  · intro h k
    have ht : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
    refine ((h.2 _ ht).and (eventually_gt_atTop 0)).mono ?_
    rintro N ⟨hn,hp⟩
    have hp' : (0:ℝ) < N := by exact_mod_cast hp
    unfold frequency at hn
    rw [div_lt_div_iff₀ hp' (by positivity), one_mul, mul_comm] at hn
    have hlt : (k+1)*countBelow S N < N := by exact_mod_cast hn
    exact (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans hlt.le

/-- Natural density zero for one power is equivalent to the nonexistence
of any finite one-class cover by the specified prime-square orders. -/
theorem density_one_power_iff :
    Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0) ↔
    ¬ ∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c :=
  (sparse_iff_tendsto_zero _).symm.trans sparse_one_iff

/-- Natural density zero for two powers with repeated exponents allowed. -/
theorem density_two_powers_iff :
    Tendsto (frequency fun n => Odd n ∧ ¬Two n) atTop (𝓝 0) ↔
    ¬ ∃ P, OddPrimes P ∧ ∃ r,
      SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r :=
  (sparse_iff_tendsto_zero _).symm.trans sparse_two_iff

end Erdos11

#print axioms Erdos11.failure_density
#print axioms Erdos11.sparse_iff_tendsto_zero
#print axioms Erdos11.density_one_power_iff
#print axioms Erdos11.density_two_powers_iff
