module

import BinaryDensity
import BoundedCovers
import Certificates
import CoverPeriods
import Covers
import Diagonals
import Erdos11
import Events
import ExponentSieve
import FailureDensity
import FermatSteps
import Grids
import GrowingCaps
import LiftSlope
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Moments
import Obstructions
import OrderChains
import OrderFront
import Orders
import Pairs
import Patterns
import PeriodGrids
import PowerSquares
import PrimeAggregate
import PrimeBands
import PrimeIncidence
import PrimeRows
import ShortWindows
import Sift
import SmallOrders
import SquareWindows
import Stepanov
import WitnessCost
import Witnesses

namespace Checks.Clip

open Finset Erdos11
noncomputable section

private def p (a : Bool) : ℝ := if a then 1 / 8 else 7 / 8
private def x (a : Bool) (_ : ℕ) : ℝ := if a then 4 else 0
private def z (a b : Bool) : ℝ := if a || b then 0 else 1
private def k (_ _ : ℕ) : ℝ := 1
private def w (_ : ℕ) : ℝ := 1 / 2
private def outcomes : Finset Bool := {true, false}

theorem check1 : z true true < crossBound {0} {0} k (x true) (x true) := by
  norm_num [z, crossBound, k, x]

theorem check2 : (1 : ℝ) / 4 ≤ ∑ a ∈ outcomes, p a * ∑ b ∈ outcomes, p b * z a b := by
  have unit : ∑ a ∈ outcomes, p a = 1 := by norm_num [outcomes, p]
  have pw : ∀ a ∈ outcomes, 0 ≤ p a := by
    intro a _
    cases a <;> norm_num [p]
  have pos : ∀ a ∈ outcomes, ∀ i ∈ ({0} : Finset ℕ), 0 ≤ x a i := by
    intro a _ i _
    cases a <;> norm_num [x]
  have price : ∀ i ∈ ({0} : Finset ℕ), ∑ a ∈ outcomes, p a * x a i ≤ w i := by
    intro i _
    norm_num [outcomes, p, x, w]
  have fac : ∑ i ∈ ({0} : Finset ℕ), w i ≤ 1 := by norm_num [w]
  have lower : (1 : ℝ) / 4 = crossBound {0} {0} k w w := by norm_num [crossBound, k, w]
  rw [lower]
  refine clipped_cross_bound {0} {0} k (fun _ _ _ _ ↦ le_rfl)
    outcomes outcomes p p unit unit pw pw x x pos pos w w price price fac fac z ?_ ?_
  · intro a _ b _
    cases a <;> cases b <;> norm_num [z]
  · intro a _ ha b _
    cases a
    · cases b <;> norm_num [x, k, z, crossBound]
    · norm_num [x] at ha

end

end Checks.Clip

namespace Checks.Clique

open Erdos11 Finset

theorem check1 (p : ℕ) [Fact p.Prime] (μ : ZMod (p ^ 2) → ℝ)
    (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (s : Finset (ZMod (p ^ 2))) (hs : s.Nonempty) (a : ZMod p)
    (hc : ∀ i ∈ s, ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) i = a)
    (w D : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ D)
    (he : ∀ i : ZMod (p ^ 2), i ≠ 0 →
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) i = 0 → ‖cyclicSum μ i‖ ≤ D)
    (ha : ∀ i ∈ s, w ≤ ‖cyclicSum μ i‖ ^ 2)
    (large : 2 < w * s.card) (many : 16 * D ^ 2 < s.card * w ^ 3) :
    (s.card : ℝ) ^ 4 * w ^ 6 ≤
      4 * fourCliqueMass s (fun i j ↦ if i = j then 0 else ‖cyclicSum μ (i - j)‖) := by
  have h := cyclic_clique μ hp hm (dvd_pow_self p (by decide : 2 ≠ 0)) s hs
    (fun i hi j hj ↦ (hc i hi).trans (hc j hj).symm) w D hw hd he ha
  exact (h.resolve_left (not_le_of_gt large)).resolve_left (not_le_of_gt many)

theorem check2 {ι : Type*} (s : Finset ι) (hs : 16 < s.card) :
    (s.card : ℝ) ^ 4 ≤ 4 * fourCliqueMass s (fun _ _ ↦ 1) := by
  have h16 : (16 : ℝ) < s.card := by exact_mod_cast hs
  have hp : s.Nonempty := card_pos.mp (lt_trans (by decide : 0 < 16) hs)
  have h := four_clique_projections (𝕜 := ℝ) s hp (fun _ ↦ (1 : ℝ)) 1 (fun _ _ ↦ 1)
    (by simp) (by simp) (fun _ _ _ _ ↦ zero_le_one)
    (fun _ _ _ _ _ ↦ by simp) 1 1 zero_le_one (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp)
  rw [one_mul, one_pow, one_pow, one_pow, mul_one,mul_one,mul_one] at h
  exact (h.resolve_left (by linarith)).resolve_left h16.not_ge

theorem check3 {ι : Type*} (a : ι) (h : ι → ι → ℝ) (ha : h a a = 0) :
    fourCliqueMass {a} h = 0 := by
  simp [fourCliqueMass, ha]

end Checks.Clique

namespace Checks.Common

set_option autoImplicit false
open Finset Erdos11

theorem check1 {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (P H : Finset G) :
    ∑ s, ∑ t, (∑ x ∈ P, (if s-x ∈ H then (1:ℝ) else 0) *
      (if t-x ∈ H then (1:ℝ) else 0))^2 =
    ∑ z, diffWeight (fun a ↦ if a ∈ P then 1 else 0) z *
      diffWeight (fun b ↦ if b ∈ H then 1 else 0) z ^ 2 :=
  sharedWeight_reverse P (fun b ↦ if b ∈ H then 1 else 0)

theorem check2 {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (P H S : Finset G) (d : ℕ)
    (hn : ∀ a ∈ P, d ≤ #{h ∈ H | a+h ∈ S}) :
    let p : G → ℝ := fun x ↦ if x ∈ P then 1 else 0
    let w : G → ℝ := fun x ↦ if x ∈ S then 1 else 0
    (d:ℝ)^2 * (∑ z, diffWeight p z ^ 2) ≤
      (H.card:ℝ) * ∑ s, ∑ t, w s * w t * sharedWeight H p s t * diffWeight p (s-t) := by
  intro p w
  apply sharedWeight_lower H p w d
  · intro a
    simp only [p]
    split <;> norm_num
  · positivity
  · intro a ha
    have ha' : a ∈ P := by simpa [p] using ha
    have h := hn a ha'
    simpa [w] using (Nat.cast_le.mpr h : (d:ℝ) ≤ (#{h ∈ H | a+h ∈ S} : ℝ))

end Checks.Common

namespace Checks.Cost

open Filter Erdos11

namespace CostRef

theorem distinct_progression {P : Finset ℕ} {c : ℕ → ℕ} {L r : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p)
    (hc : ∀ j, 1 ≤ j → j ≤ L → ∃ p ∈ P, 2^j ≡ 2^(c p) [MOD p^2])
    (hr : 1 ≤ r) (hs : (4 * ∏ p ∈ P, p ^ 2) * r ≤ 2^L) :
    ∃ f : Fin r → ℕ, Function.Injective f ∧ ∀ i,
      1 < f i ∧ 2 ^ L < f i ∧ f i < 2 ^ (L+1) ∧ Odd (f i) ∧
      ∀ k j : ℕ, Squarefree k → f i ≠ k + 2 ^ j := by
  have hrun : RunCover P c L := by
    intro j hj hj'
    obtain ⟨p,h,he⟩ := hc j hj hj'
    exact ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mp he⟩
  obtain ⟨a,ha,hd,H⟩ := exceptions_of_run hp hrun hr hs
  refine ⟨fun i => a + (4 * ∏ p ∈ P, p ^ 2)*i.val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij))
  · intro i
    obtain ⟨hb,ho,hc'⟩ := H i.val i.isLt
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
    have h2 := lt_of_lt_of_le ha (Nat.le_add_right a ((4 * ∏ p ∈ P, p ^ 2)*i.val))
    exact ⟨lt_of_le_of_lt h1 h2,h2,hb,ho,fun k j hk he => hc' ⟨k,j,hk,he⟩⟩

theorem counterexamples_of_frequent_runs
    (h : ∃ᶠ L : ℕ in atTop, ∃ P c, OddPrimes P ∧ RunCover P c L ∧
      4 * ∏ p ∈ P, p ^ 2 ≤ 2 ^ L) :
    ¬ (∀ᶠ n : ℕ in atTop, Odd n → ∃ k j : ℕ, Squarefree k ∧ n = k + 2 ^ j) := by
  intro he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (run_cost_of_erdos_11 he)
  obtain ⟨L,hL,P,c,hp,hc,hcost⟩ := frequently_atTop.mp h N
  exact Nat.not_lt_of_ge hcost (hN L hL P c hp hc)

theorem free_powers {P : Finset ℕ} {c : ℕ → ℕ} {L : ℕ}
    (hp : OddPrimes P) (hc : RunCover P c L)
    (hm : ∃ h, 1 ≤ h ∧ ∀ p ∈ P, ¬ (2^h ≡ 2^(c p) [MOD p^2])) :
    ∃ b : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ L → ∃ p ∈ P, 2^j ≡ 2^(b p) [MOD p^2]) ∧
      ∀ p ∈ P, ¬ (2^(L+1) ≡ 2^(b p) [MOD p^2]) := by
  have hn : ¬ExponentCover P c := by
    intro h
    obtain ⟨j,_,hj⟩ := hm
    obtain ⟨p,hp',he⟩ := h j
    exact hj p hp' ((pow_two_modEq_iff (hp p hp').1 (hp p hp').2 _ _).mpr he)
  obtain ⟨b,hb,hb'⟩ := free_after_run hp hc hn
  refine ⟨b,?_,?_⟩
  · intro j hj hj'
    obtain ⟨p,h,he⟩ := hb j hj hj'
    exact ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr he⟩
  · intro p h he
    exact hb' ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mp he⟩

end CostRef

end Checks.Cost

namespace Checks.Cover

open Filter Erdos11
variable {I : Type*} (f : I → ℕ) (P : Finset ℕ) (r c : ℕ → ℕ)
abbrev Good (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ Odd p
abbrev Hit {I : Type*} (f : I → ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ i, ∃ p ∈ P, f i ≡ r p [MOD p^2]
abbrev Miss {I : Type*} (f : I → ℕ) (n : ℕ) :=
  ∀ i k, Squarefree k → n ≠ k + f i
noncomputable abbrev period (p : ℕ) := orderOf (2 : ZMod (p^2))
abbrev Classes (P : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD period p]
abbrev single (n : ℕ) := ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l
abbrev pair (n : ℕ) := ∃ k l m : ℕ, Squarefree k ∧ n = k + 2^l + 2^m
abbrev sums (ij : ℕ × ℕ) : ℕ := 2^ij.1 + 2^ij.2
theorem check1 : erdos_11 = (∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l) := rfl
theorem check2 (n : ℕ) : One n = single n := rfl
theorem check3 (n : ℕ) : Two n = pair n := rfl
theorem check4 (hp : Good P) (hc : Hit f P r) :
    let d := 4 * ∏ p ∈ P, p^2
    ∃ a < d, a ≡ 1 [MOD 4] ∧ ∀ t : ℕ, Odd (a+d*t) ∧ Miss f (a+d*t) :=
  square_cover_progression hp hc
theorem check5 (hp : Good P) (hc : Hit f P r) : ∃ᶠ n in atTop, Odd n ∧ Miss f n :=
  square_cover_frequently hp hc
theorem check6 (p i j : ℕ) (hp : p.Prime) (ho : Odd p) :
    2^i ≡ 2^j [MOD p^2] ↔ i ≡ j [MOD period p] :=
  pow_two_modEq_iff hp ho i j
theorem check7 (hp : Good P) : Classes P c ↔
    ∀ j, 1 ≤ j → j ≤ P.lcm period → ∃ p ∈ P, j ≡ c p [MOD period p] :=
  exponent_cover_iff_period hp c
theorem check8 (hp : Good P) : Hit sums P r ↔
    ∀ i j, 1 ≤ i → i ≤ P.lcm period → 1 ≤ j → j ≤ P.lcm period →
      ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2] :=
  two_cover_iff_period hp r
theorem check9 (hp : Good P) : (∃ a, Hit (fun i : ℕ => 2^i) P a) ↔ ∃ b, Classes P b :=
  square_cover_iff_exponent_cover hp
theorem check10 (hp : Good P) (hc : Classes P c) :
    ¬ (∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l) :=
  not_erdos_11_of_cover hp hc
theorem check11 (hp : Good P) (hc : Hit sums P r) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ¬ (∃ k l m : ℕ, Squarefree k ∧ n = k + 2^l + 2^m) :=
  two_cover_frequently hp hc
theorem check12 (a d : ℕ) (hd : 0 < d) :
    (∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ a [MOD d]) ↔ Squarefree (Nat.gcd a d) :=
  squarefree_residue_iff a hd
theorem check13 (a d : ℕ) (hd : 0 < d) :
    (∀ t, Miss f (a+d*t)) ↔ ∀ i, ∃ p : ℕ, Nat.Prime p ∧ p^2 ∣ d ∧ f i ≡ a [MOD p^2] :=
  avoids_progression_iff f a hd
theorem check14 :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a+d*t) ∧ ¬ single (a+d*t)) ↔
    ∃ Q, Good Q ∧ ∃ b, Classes Q b := one_progression_iff
theorem check15 :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a+d*t) ∧ ¬ pair (a+d*t)) ↔
    ∃ Q, Good Q ∧ ∃ a, Hit sums Q a := two_progression_iff
theorem check16 (S : Finset ℕ) (T : ℕ) (h : T ∉ S) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k, Squarefree k ∧ n = k + T) ∧
      ∀ s ∈ S, ¬ ∃ k, Squarefree k ∧ n = k + s :=
  prescribed_shift_frequently S T h
theorem check17 (L : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧
    IsLeast {i : ℕ | ∃ k, Squarefree k ∧ n = k + 2^i} L :=
  least_exponent_frequently L
theorem check18 (L : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧
    IsLeast {m : ℕ | ∃ i j k : ℕ, max i j = m ∧ Squarefree k ∧ n = k + 2^i + 2^j} L :=
  least_max_exponent_frequently L
private theorem sixFree : Squarefree (6:ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.squarefree_two, (Nat.prime_iff.mp Nat.prime_three).squarefree⟩
theorem check19 : coverPeriod ∅ = 1 := by simp [coverPeriod]
theorem check20 : ¬ ExponentCover ∅ c := by intro h; simpa using h 0
theorem check21 : ¬ SquareCover sums ∅ r := by intro h; simpa using h (0,0)
theorem check22 : ∃ a < 4, a ≡ 1 [MOD 4] ∧ ∀ t : ℕ, Odd (a+4*t) ∧
    Avoids (fun _ : Empty => 0) (a+4*t) := by
  have h1 : OddPrimes ∅ := by simp [OddPrimes]
  have h2 : SquareCover (fun _ : Empty => 0) ∅ (fun _ => 0) := fun i => nomatch i
  simpa using square_cover_progression h1 h2
theorem check23 : 0 ≡ 6 [MOD orderOf (2 : ZMod (3^2))] :=
  (pow_two_modEq_iff Nat.prime_three (by decide) 0 6).mp (by decide)
theorem check24 : (2:ℕ)^2 ≡ 2^3 [MOD 2^2] ∧ ¬ ((2:ℕ)^0 ≡ 2^1 [MOD 2^2]) := by decide
theorem check25 : ∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 0 [MOD 1] :=
  (squarefree_residue_iff 0 (by decide : 0 < 1)).mpr (by simp)
theorem check26 : ∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 0 [MOD 6] :=
  (squarefree_residue_iff 0 (by decide : 0 < 6)).mpr (by simpa using sixFree)
theorem check27 : ∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 6 [MOD 12] :=
  (squarefree_residue_iff 6 (by decide : 0 < 12)).mpr (by rw [show Nat.gcd 6 12 = 6 by decide]; exact sixFree)
theorem check28 : ¬ (∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 0 [MOD 4]) := by
  rw [squarefree_residue_iff 0 (by decide : 0 < 4)]
  decide
theorem check29 : Squarefree (Nat.gcd 1 0) ∧ ¬ (∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 1 [MOD 0]) := by
  refine ⟨by simp, fun h => ?_⟩
  obtain ⟨k, hk, _, he⟩ := frequently_atTop.mp h 2
  simp [Nat.ModEq] at he
  omega
theorem check30 : ∀ t : ℕ, Avoids (fun _ : Unit => 1) (1+4*t) :=
  (avoids_progression_iff _ 1 (by decide : 0 < 4)).mpr fun _ =>
    ⟨2, Nat.prime_two, by decide, Nat.ModEq.refl _⟩
theorem check31 : ∀ t : ℕ, Avoids (fun _ : Unit => 10) (1+9*t) :=
  (avoids_progression_iff _ 1 (by decide : 0 < 9)).mpr fun _ =>
    ⟨3, Nat.prime_three, by decide, by decide⟩
theorem check32 : ¬ (∀ t : ℕ, Avoids (fun _ : Unit => 12) (1+1*t)) := by
  intro h
  exact h 12 () 1 squarefree_one rfl
theorem check33 : ∃ᶠ n : ℕ in atTop, Odd n ∧ Squarefree n := by
  apply (prescribed_shift_frequently ∅ 0 (by simp)).mono
  rintro n ⟨ho, ⟨k, hk, rfl⟩, _⟩
  exact ⟨ho, hk⟩
theorem check34 : ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k, Squarefree k ∧ n = k + 1) ∧ ¬ Squarefree n := by
  apply (prescribed_shift_frequently {0, 2} 1 (by decide)).mono
  rintro n ⟨ho, hk, h⟩
  exact ⟨ho, hk, fun hn => h 0 (by decide) ⟨n, hn, rfl⟩⟩
theorem check35 : ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k : ℕ, Squarefree k ∧ n = k + 1) :=
  (least_exponent_frequently 0).mono fun _ h => ⟨h.1, h.2.1⟩
theorem check36 : ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k : ℕ, Squarefree k ∧ n = k + 1 + 1) := by
  apply (least_max_exponent_frequently 0).mono
  rintro n ⟨ho, ⟨i, j, k, h0, hk, he⟩, _⟩
  rw [show i=0 by omega, show j=0 by omega] at he
  exact ⟨ho, k, hk, he⟩
theorem check37 : ∃ᶠ n : ℕ in atTop, Odd n ∧ pair n ∧ ¬ (∃ k : ℕ, Squarefree k ∧ n = k + 1 + 1) := by
  apply (least_max_exponent_frequently 1).mono
  rintro n ⟨ho, ⟨i, j, k, _, hk, he⟩, hmin⟩
  refine ⟨ho, ⟨k, i, j, hk, he⟩, ?_⟩
  rintro ⟨l, hl, hl'⟩
  exact Nat.not_succ_le_zero 0 (hmin (show (0:ℕ) ∈ _ from ⟨0, 0, l, rfl, hl, hl'⟩))
theorem check38 (hp : Good P) (hc : Hit sums P r) :
    ¬ (∀ n : ℕ, Odd n → 1 < n → ∃ k l m : ℕ, Squarefree k ∧ n = k + 2^l + 2^m) := by
  intro h
  obtain ⟨n, hn, ho, h2⟩ := frequently_atTop.mp (two_cover_frequently hp hc) 2
  exact h2 (h n ho hn)

end Checks.Cover

namespace Checks.Density

open Erdos11 Filter Finset Topology
namespace DensityCheck

theorem single :
    Tendsto (frequency (fun n => Odd n ∧ ¬∃ s j : ℕ, Squarefree s ∧ n = s + 2^j))
      atTop (𝓝 0) ↔ ¬∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧
      ∃ c : ℕ → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD orderOf (2 : ZMod (p^2))] :=
  density_one_power_iff

theorem pairs :
    Tendsto (frequency (fun n => Odd n ∧
        ¬∃ s a b : ℕ, Squarefree s ∧ n = s + 2^a + 2^b)) atTop (𝓝 0) ↔
      ¬∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧
        ∃ r : ℕ → ℕ, ∀ ij : ℕ × ℕ, ∃ p ∈ P,
          2^(ij.1) + 2^(ij.2) ≡ r p [MOD p^2] :=
  density_two_powers_iff

theorem prescribed :
    Tendsto (frequency (fun n => Odd n ∧
      ∀ i s : ℕ, Squarefree s →
        n ≠ s + (2^(i+1) + 2^(i+1+(if 3 ∣ n ∧ ¬9 ∣ n then 3 else 1)))))
      atTop (𝓝 0) ↔
      ¬∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧ 3 ∉ P ∧
        ∃ c : ℕ → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD orderOf (2 : ZMod (p^2))] :=
  diagonal_density_iff

theorem all_shifts (A : Set ℕ) :
    ∃ z : ℝ, Tendsto (frequency (fun n => Odd n ∧
      ∀ i : A, ∀ k, Squarefree k → n ≠ k + i.val)) atTop (𝓝 z) :=
  ⟨_,failure_density (fun i : A => i.val)⟩

theorem no_periodic_residue (A : Set ℕ) :
    Tendsto (frequency (fun n => Odd n ∧ Avoids (fun i : A => i.val) n ∧
      ¬∃ d : ℕ, 0 < d ∧ ∀ t, Odd (n+d*t) ∧ Avoids (fun i : A => i.val) (n+d*t)))
      atTop (𝓝 0) :=
  (sparse_iff_tendsto_zero _).mp (sparse_nonperiodic (fun i : A => i.val))

theorem conditional_cardinality (h : ∀ S : Finset ℕ, (∀ p ∈ S,
    Wieferich p ∧ 100000 < p) → S.card ≤ 313) :
    Tendsto (frequency diagonalFailure) atTop (𝓝 0) := by
  by_contra hb
  obtain ⟨S,hS,hs⟩ := diagonal_density_fiber hb
  exact (h S hs).not_gt hS
end DensityCheck

end Checks.Density

namespace Checks.DirectSupport

open Finset Erdos11
namespace ReviewerSupport
theorem direct {P : Finset ℕ} {r : ℕ → ℕ} {k B : ℕ} (hb : gapThreshold B)
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hc : ∀ e : Fin (k+1) → ℕ, ∃ p ∈ P, (∑ i, 2^e i) ≡ r p [MOD p^2])
    (hn : ∀ p ∈ P, ¬ ∀ e : Fin (k+1) → ℕ, ∃ q ∈ P.erase p, (∑ i, 2^e i) ≡ r q [MOD q^2]) :
    ∀ p ∈ P, p^2 < 2^B ∧ p < 2^B := by
  intro p hm
  have ho := squareOrder_pos (hp p hm).1 (hp p hm).2
  have hle := max_order_of_threshold (k := k) (r := r) hb hp ⟨hc,hn⟩ p hm
  have hh : 1 < 2 ^ squareOrder p := Nat.one_lt_pow ho.ne' (by decide)
  have hpow := (pow_two_modEq_iff (hp p hm).1 (hp p hm).2 (squareOrder p) 0).mpr
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  rw [pow_zero] at hpow
  have hd : p^2 ∣ 2^squareOrder p - 1 := (Nat.modEq_iff_dvd' hh.le).mp hpow.symm
  have hp2 : p ≤ p^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right p (hp p hm).1.pos
  have hsize := Nat.le_of_dvd (by omega : 0 < 2^squareOrder p - 1) hd
  have hend := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  omega

end ReviewerSupport

end Checks.DirectSupport

namespace Checks.DoubleRoot

set_option autoImplicit false
open Erdos11 Finset Polynomial

theorem check1 : 2 * ({1, 7} : Finset (ZMod 25)).card ≤ 4 + 1 := by
  let : Fact (1 < (25 : ℕ)) := ⟨by decide⟩
  have hr : IsUnit (8 : ZMod 25) := (ZMod.isUnit_iff_coprime 8 25).mpr (by decide)
  have ha : IsUnit ((1 : ZMod 25) - 7) := by
    rw [show (1 : ZMod 25) - 7 = (19 : ℕ) by decide]
    exact (ZMod.isUnit_iff_coprime 19 25).mpr (by decide)
  apply shifted_root_bound (t := 4) _ (by decide) (by decide) hr
  · intro x hx y hy hne
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact ha
    · simpa only [neg_sub] using ha.neg
    · exact (hne rfl).elim
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide

theorem check2 : (7 : ZMod 7) = 0 ∧
    (∀ x ∈ ({2, 3, 4, 5, 6} : Finset (ZMod 7)), x^6 = 1 ∧ (1 - x)^6 = 1) ∧
    6 + 1 < 2 * ({2, 3, 4, 5, 6} : Finset (ZMod 7)).card := by
  refine ⟨by decide, ?_, by decide⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

end Checks.DoubleRoot

namespace Checks.Entropy

open Erdos11

#print Erdos11.bitEntropy
#check @Erdos11.word_entropy_bounds
#check @Erdos11.four_block_weight

theorem check1 (x : ℝ) :
    bitEntropy x = ((-x * Real.log x) - ((1-x) * Real.log (1-x))) / Real.log 2 := rfl

theorem direct_entropy :
    bitEntropy (0.11003 : ℝ) > 1/2 ∧
    bitEntropy (0.09 : ℝ) > 24/55 ∧
    bitEntropy (0.07246 : ℝ) > 3/8 ∧
    bitEntropy (0.03571 : ℝ) > 2/9 := by
  have hb := word_entropy_bounds
  norm_num at hb ⊢
  exact hb

theorem direct_cost :
    ((2:ℝ)/7 * 0.11003 + (31/81-2/7)*0.09 + (5/11-31/81)*0.07246 +
      (1/2-5/11)*0.03571) < 0.047 := by
  have hb := four_block_weight
  norm_num at hb ⊢

theorem check2 :
    (1 : ℝ)/2 < bitEntropy (11003/100000) ∧
    (24 : ℝ)/55 < bitEntropy (9/100) ∧
    (3 : ℝ)/8 < bitEntropy (3623/50000) ∧
    (2 : ℝ)/9 < bitEntropy (3571/100000) :=
  Erdos11.word_entropy_bounds

theorem check3 :
    ((2:ℝ)/7 * (11003/100000) + (31/81-2/7)*(9/100) +
     (5/11-31/81)*(3623/50000) + (1/2-5/11)*(3571/100000)) < 47/1000 :=
  Erdos11.four_block_weight

#check @Erdos11.sphere_entropy_bounds
#check @Erdos11.sphere_weight
#check @Erdos11.rounded_sphere_weight

theorem check4 :
    bitEntropy (0.08:ℝ) > 2/5 ∧
    bitEntropy (0.078:ℝ) > 0.395 ∧
    bitEntropy (0.0941:ℝ) > 0.45 ∧
    bitEntropy (0.0615:ℝ) > 1/3 := by
  have h := sphere_entropy_bounds
  norm_num at h ⊢
  exact h

theorem check5 : (10/21:ℝ) * 0.0941 + (1/42)*0.0615 < 0.04628 := by
  have h := sphere_weight
  linarith

theorem check6 {M : ℝ} {l m u v : ℕ} (hlm : l ≤ m)
    (hl : (l:ℝ) ≤ 10*M/21) (hm : (m:ℝ) ≤ M/2)
    (hu : (u:ℝ) ≤ (941/10000)*(l:ℝ))
    (hv : (v:ℝ) ≤ (123/2000)*((m-l:ℕ):ℝ)) :
    ((u+v:ℕ):ℝ) ≤ 3887/84000*M :=
  rounded_sphere_weight hlm hl hm hu hv

end Checks.Entropy

namespace Checks.Fiber

open Erdos11
namespace FiberCheck

variable (P : Finset ℕ) (c r : ℕ → ℕ) (a d : ℕ)
abbrev wf (p : ℕ) := p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]
abbrev primes (P : Finset ℕ) := ∀ p ∈ P, p.Prime ∧ Odd p
abbrev cover (P : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ i : ℕ, ∃ p ∈ P, i ≡ c p [MOD orderOf (2 : ZMod (p^2))]
abbrev large (P : Finset ℕ) (N : ℕ) :=
  ∃ S ⊆ P, N ≤ S.card ∧ ∀ p ∈ S, wf p ∧ p > 100000

theorem check1 (h : ∀ p ∈ P, wf p ∧ p > 100000) :
    (∑ p ∈ P, 1 / (orderOf (2 : ZMod (p^2)) : ℚ)) ≤ ((P.card : ℚ) + 351/33)/390 :=
  large_fiber_weight P h
theorem check2 : ∃ S ⊆ P, (∀ p ∈ S, wf p ∧ p > 100000) ∧
    wieferichMass P ≤ ((S.card : ℚ) + 351/33)/390 + 1/364 + 1/1755 := mass_fiber_bound P
theorem check3 (hp : primes P) (hc : cover P c) : large P 249 := cover_fiber_count hp hc
theorem check4 (hp : primes P) (hn : 3 ∉ P) (hc : cover P c) : large P 314 :=
  cover_without_three_fiber_count hp hn hc
theorem check5 (hp : primes P) (hc : ∀ i j : ℕ, ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) :
    large P 314 := two_cover_fiber_count (r := r) hp (fun z => hc z.1 z.2)
theorem check6 (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ ∃ m i : ℕ, Squarefree m ∧ a+d*t = m+2^i) :
    10^2490 < d := one_step_fiber hd ha h
theorem check7 (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ ∃ m i j : ℕ, Squarefree m ∧ a+d*t = m+2^i+2^j) :
    10^3140 < d := two_step_fiber hd ha h

theorem check8 : (2:ℕ)^33 < 100001^2 ∧ 100001^2 < 2^34 := by decide
theorem check9 : (∑ i ∈ Finset.Ico (364:ℕ) 390, (390 - i)) = 351 := by decide +kernel
theorem check10 : (667:ℚ)/1000 - 1/364 - 1/1755 - (248+351/33)/390 = 13859/27027000 := by norm_num
theorem check11 : (2501:ℚ)/3000 - 1/364 - 1/1755 - (313+351/33)/390 = 13859/27027000 := by norm_num

end FiberCheck

end Checks.Fiber

namespace Checks.Flex

open Erdos11 Finset
namespace FlexCheck

variable (P W : Finset ℕ) (r c : ℕ → ℕ) (a d s i j q : ℕ)

abbrev oddPrimes (S : Finset ℕ) := ∀ p ∈ S, p.Prime ∧ Odd p
abbrev wf (p : ℕ) := p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]
noncomputable abbrev period (p : ℕ) := orderOf (2 : ZMod (p^2))
abbrev classes (S : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ j : ℕ, ∃ p ∈ S, j ≡ e p [MOD period p]
abbrev pairHits (S : Finset ℕ) (t : ℕ → ℕ) :=
  ∀ i j : ℕ, ∃ p ∈ S, 2^i + 2^j ≡ t p [MOD p^2]
abbrev fails (a d : ℕ) :=
  ∀ t : ℕ, ¬ ∃ m i j : ℕ, Squarefree m ∧ a + d*t = m + 2^i + 2^j
abbrev stepGap (n : ℕ) := if 3 ∣ n ∧ ¬9 ∣ n then 3 else 1
abbrev many (S : Finset ℕ) :=
  ∃ T ⊆ S, 303 ≤ T.card ∧ ∀ p ∈ T, wf p ∧ 100000 < p
open scoped Classical in
noncomputable abbrev mass (S : Finset ℕ) := ∑ p ∈ S.filter wf, 1 / (period p : ℚ)
noncomputable abbrev missing (S : Finset ℕ) (e : ℕ → ℕ) :=
  let L := S.lcm period
  (((range L \ S.biUnion (fun p => (range L).filter
    fun j => j ≡ e p [MOD period p])).card : ℚ) / (L : ℚ))

theorem check1 : oddGap a = stepGap a := rfl
theorem check2 : squareOrder q = period q := rfl
theorem check3 : gap P c = missing P c := rfl
theorem mass_eq : wieferichMass P = mass P := by
  classical
  unfold wieferichMass mass
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  rw [mem_filter, mem_filter]
  exact Iff.rfl
theorem check4 : Two a ↔ ∃ m i j : ℕ, Squarefree m ∧ a = m + 2^i + 2^j := Iff.rfl
theorem check5 : ¬ (2^i + 2^(i + stepGap a) ≡ a [MOD 9]) := oddGap_avoids_three a i
theorem check6 (hp : oddPrimes P)
    (h : ∀ j : ℕ, ∃ p ∈ P, 2^(j+s) + 2^(j+s + stepGap (r 3)) ≡ r p [MOD p^2]) :
    ∃ e, classes (P.erase 3) e := diagonal_erase_three (r := r) hp s h
theorem check7 (hp : oddPrimes P) (h : pairHits P r) : ∃ e, classes (P.erase 3) e :=
  two_cover_erase_three (r := r) hp (fun z => h z.1 z.2)
theorem check8 (hd : 0 < d) (ha : Odd a) (h : fails a d) :
    ∃ S, oddPrimes S ∧ 3 ∉ S ∧ (∀ p ∈ S, p^2 ∣ d) ∧ ∃ e, classes S e :=
  two_progression_erase_three hd ha h
theorem check9 (hp : oddPrimes P) (hne : 3 ∉ P) :
    2501 / 3000 - mass P < missing P c := by
  rw [← mass_eq]
  exact gap_without_three hp hne c
theorem check10 (hp : oddPrimes P) (hne : 3 ∉ P) (h : classes P c) :
    2501 / 3000 < mass P := by
  rw [← mass_eq]
  exact mass_without_three hp hne h
theorem check11 (hp : oddPrimes P) (hne : 3 ∉ P) (h : classes P c) : many P :=
  cover_without_three_further hp hne h
theorem check12 (hp : oddPrimes P) (h : pairHits P r) : many P :=
  two_cover_three_hundred_three (r := r) hp (fun z => h z.1 z.2)
theorem check13 (hd : 0 < d) (ha : Odd a) (h : fails a d) : 10^3030 < d :=
  two_step_three_thousand hd ha h

theorem check14 (hp : oddPrimes P) : 1 - (∑ p ∈ P, 1 / (period p : ℚ)) ≤ missing P c :=
  missing_weight P c hp
theorem check15 (hp : oddPrimes P) (hn : ∀ p ∈ P, ¬ wf p) :
    (∑ p ∈ P, 1 / (period p : ℚ)) < 333 / 1000 := ordinary_mass hp hn
theorem check16 (hw : ∀ p ∈ W, wf p) :
    (∑ p ∈ W, 1 / (period p : ℚ)) ≤ (W.card : ℚ) * (1/364) := count_weight W hw
theorem check17 : (∑ p ∈ W, 1 / (period p : ℚ)) ≤
    (∑ p ∈ W.erase q, 1 / (period p : ℚ)) + 1 / (period q : ℚ) := weight_erase W q
theorem check18 (hp : ∀ p ∈ W, p.Prime) (hd : ∀ p ∈ W, p^2 ∣ d) : (∏ p ∈ W, p^2) ∣ d :=
  prime_sq_product W hp hd

theorem check19 (hp : oddPrimes P) (h : ∀ i j : ℕ, 0 < i → i < j →
    ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) : ∃ e, classes (P.erase 3) e := by
  apply diagonal_erase_three (r := r) hp 1
  intro n
  exact h (n+1) _ (by omega) (by unfold oddGap; split <;> omega)
theorem check20 (hp : oddPrimes P) (h : ∀ i j : ℕ, 1 ≤ i → i ≤ P.lcm period →
    1 ≤ j → j ≤ P.lcm period → ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) :
    ∃ e, classes (P.erase 3) e :=
  two_cover_erase_three hp ((two_cover_iff_period hp r).mpr h)
theorem check21 (hp : oddPrimes P) (hn : 3 ∉ P) (h : pairHits P r) : ∃ e, classes P e := by
  have hh := two_cover_erase_three (r := r) hp (fun z => h z.1 z.2)
  rwa [erase_eq_of_notMem hn] at hh
theorem check22 (hp : oddPrimes P) (h : pairHits P r) :
    ∃ t : ℕ → ℕ, ∀ i : ℕ, ∃ p ∈ P.erase 3, 2^i ≡ t p [MOD p^2] :=
  (square_cover_iff_exponent_cover (P := P.erase 3)
    (fun p hm => hp p (mem_erase.mp hm).2)).mpr
      (two_cover_erase_three (r := r) hp (fun z => h z.1 z.2))

theorem many_factor (hd : 0 < d) (ha : Odd a) (h : fails a d) :
    ∃ T : Finset ℕ, 303 ≤ T.card ∧ (∀ p ∈ T, wf p ∧ 100000 < p) ∧ (∏ p ∈ T, p^2) ∣ d := by
  obtain ⟨S,hp,hn,hdv,e,hc⟩ := two_progression_erase_three hd ha h
  obtain ⟨T,hs,hc',hw⟩ := cover_without_three_further hp hn hc
  exact ⟨T, hc', hw, prime_sq_product T (fun p h => (hp p (hs h)).1)
    (fun p h => hdv p (hs h))⟩
theorem check23 (hd : 0 < d) (hle : d ≤ 10^3030) (ha : Odd a) :
    ∃ t m i j : ℕ, Squarefree m ∧ a + d*t = m + 2^i + 2^j := by
  by_contra h
  exact (not_lt_of_ge hle) (two_step_three_thousand hd ha (fun t hk => h ⟨t,hk⟩))

theorem total_count (hp : oddPrimes P) (h : pairHits P r) :
    ∃ T ⊆ P, 304 ≤ T.card ∧ ∀ p ∈ T, wf p := by
  classical
  obtain ⟨e,hc⟩ := two_cover_erase_three (r := r) hp (fun z => h z.1 z.2)
  have hw := mass_without_three (fun p hm => hp p (mem_erase.mp hm).2) (notMem_erase _ _) hc
  let T := (P.erase 3).filter Wieferich
  have ht : ∀ p ∈ T, Wieferich p := fun _ h => (mem_filter.mp h).2
  have hb : 2501 / 3000 < (T.card : ℚ) * (1/364) := lt_of_lt_of_le hw (count_weight T ht)
  refine ⟨T, fun _ h => (mem_erase.mp (mem_filter.mp h).1).2, ?_, ht⟩
  by_contra! hh
  have hi : (T.card : ℚ) ≤ 303 := by exact_mod_cast (by omega : T.card ≤ 303)
  linarith

theorem check24 : (List.range 9).map oddGap = [1,1,1,3,1,1,3,1,1] := by decide
theorem check25 : oddGap 0 = 1 ∧ oddGap 9 = 1 ∧ oddGap 12 = 3 ∧ oddGap 18 = 1 := by decide
theorem check26 : gap ∅ c = 1 := by simp [gap, missed, coverPeriod]
theorem check27 : ¬ pairHits {3} r := by
  intro h
  obtain ⟨p, hp, hm⟩ := h 0 (0 + oddGap (r 3))
  rw [mem_singleton.mp hp] at hm
  exact oddGap_avoids_three (r 3) 0 hm
theorem check28 : period 1093 = 364 ∧ period 3511 = 1755 := known_square_orders
theorem check29 : (1 : ℚ) - 333/1000 + 1/6 = 2501/3000 := by norm_num
theorem check30 : (2501 : ℚ)/3000 - 1/364 - 1/1755 - 302/364 = 1669/2457000 := by norm_num
theorem check31 : (2501 : ℚ)/3000 < 1/364 + 1/1755 + 303/364 := by norm_num
theorem check32 : (10 : ℕ)^3030 = 100000^(2*303) ∧ 100000^(2*303) < 100001^(2*303) := by
  decide +kernel

theorem check33 : 9 * 2^0 ≡ 9 * 2^1 [MOD 9] ∧ ¬ (2^0 ≡ 2^1 [MOD 9]) := by decide

theorem check34 : (2^0 + 2^1) ≡ 3 [MOD 4] ∧ ¬ (2^1 + 2^2 ≡ 3 [MOD 4]) := by decide

end FlexCheck

end Checks.Flex

namespace Checks.FullFiber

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

end
end ReviewerFiber

end Checks.FullFiber

namespace Checks.FullW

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

end
end ReviewerWord

end Checks.FullW

namespace Checks.GcdGrid

open Erdos11 Finset
set_option autoImplicit false

theorem check1 (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / ↑(m * n)) ≤
      min ((M : ℝ) * (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^2) (4 * M) := by
  simp only [Nat.cast_mul]
  exact le_min (gcd_grid_le_harmonic M) (gcd_grid_le_four_mul M)

theorem check2 (M : ℕ) (A B : Finset ℕ) (ha : A ⊆ Icc 1 M) (hb : B ⊆ Icc 1 M) :
    (∑ m ∈ A, ∑ n ∈ B, (m.gcd n : ℝ)^2 / (m * (n : ℝ))) ≤
      (M : ℝ) * (1 + Real.log M)^2 := by
  refine le_trans ?_ (gcd_grid_le_log M)
  calc
    _ ≤ ∑ m ∈ A, ∑ n ∈ Icc 1 M, (m.gcd n : ℝ)^2 / (m * (n : ℝ)) :=
      sum_le_sum fun _ _ ↦ sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ ↦ by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha
      (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)

theorem check3 : (∑ m ∈ Icc 1 (0 : ℕ), ∑ n ∈ Icc 1 (0 : ℕ),
    (m.gcd n : ℝ)^2 / (m * (n : ℝ))) = 0 := by simp

theorem check4 : (∑ m ∈ Icc 1 (1 : ℕ), ∑ n ∈ Icc 1 (1 : ℕ),
    (m.gcd n : ℝ)^2 / (m * (n : ℝ))) = 1 := by simp

end Checks.GcdGrid

namespace Checks.GraphGrid

open Erdos11 Finset
set_option autoImplicit false

theorem check1 (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) (f : ZMod 4 → ZMod 4) (b : ZMod 6) :
    residuePairMean (fun p ↦ residueGraph f (residuePair h₄ p) *
      residueGraph (fun _ ↦ b) (residuePair h₆ p)) ≤ 1 / 12 ∧
    residuePairMean (fun p ↦ residueGraph id (residuePair h₄ p) *
      residueGraph id (residuePair h₆ p)) = 1 / 12 := by
  have h := residueGraph_overlap_le_lcm h₄ h₆ f (fun _ ↦ b)
  have he := residueGraph_overlap_id h₄ h₆
  norm_num [show Nat.lcm 4 6 = 12 by decide] at h he
  exact ⟨h, he⟩

theorem check2 (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (fun p ↦ residueGraphCount {4,6} f p ^ 2) ≤ 7 / 12 ∧
    residuePairMean (m := 24) (fun p ↦ residueGraphCount {4,6} (fun _ ↦ id) p ^ 2) =
      7 / 12 := by
  have hs : ∀ m ∈ ({4,6} : Finset ℕ), m ∣ 24 := by decide
  have h := residueGraphCount_secondMoment_lcm_grid _ hs f
  have he := residueGraphCount_secondMoment_id _ hs
  norm_num [show Nat.lcm 4 6 = 12 by decide, show Nat.lcm 6 4 = 12 by decide] at h he
  exact ⟨h, he⟩

theorem check3 (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (fun p ↦ residueGraphCount (Icc 1 4) f p ^ 2) ≤
      15625 / 1728 := by
  have h := residueGraphCount_secondMoment_harmonic_cube 4
    (L := 24) (by decide) f
  norm_num [show Icc 1 (4 : ℕ) = {1,2,3,4} by decide] at h
  exact h

theorem check4 {L : ℕ} [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      min (4 * (M : ℝ)) ((1 + Real.log M)^3) :=
  le_min (residueGraphCount_secondMoment M hL f)
    (residueGraphCount_secondMoment_log_cube M hL f)

theorem check5 : (∑ m ∈ Icc 1 (0 : ℕ), ∑ n ∈ Icc 1 (0 : ℕ), (1 : ℝ) / (m.lcm n : ℝ)) ≤ 0 := by
  exact (lcm_grid_le_harmonic_cube 0).trans (by simp)

end Checks.GraphGrid

namespace Checks.Kernel

open Finset Erdos11

namespace KernelCheck

variable {N a b c d r x y z v m s t : ℕ}

theorem check1 (hN : Odd N) (hab : a < r+1) (hbc : r+1 < c)
    (ha : N = m*x^2 + 2^a) (hb : N = m*y^2 + 2^(r+1)) (hc : N = m*z^2 + 2^c) :
    a = 0 ∧ m = 1 ∧ 2 ≤ r ∧ c = 2*r ∧ N = 2^(2*r)+1 ∧
    x = 2^r ∧ y+1 = 2^r ∧ z = 1 :=
  three_equal_multipliers hN hab hbc ha hb hc

theorem check2 (r : ℕ) (h : 2 ≤ r) :
    let n := 2^(2*r)+1
    Odd n ∧ 0 < r+1 ∧ r+1 < 2*r ∧ n = (2^r)^2+2^0 ∧
      n = (2^r-1)^2+2^(r+1) ∧ n = 1^2+2^(2*r) :=
  equal_multiplier_family r h

theorem check3 (A : Finset ℕ) (hn : Odd N)
    (h : ∀ j ∈ A, ∃ u, N = m*u^2+2^j) (h₀ : 0 ∉ A ∨ m ≠ 1) :
    A.card ≤ 2 := multiplier_card_le_two hn A h h₀

theorem check4 (A M : Finset ℕ) (hn : Odd N)
    (h : ∀ j ∈ A, ∃ k ∈ M, ∃ u, N = k*u^2+2^j) (h₀ : 0 ∉ A ∨ 1 ∉ M) :
    A.card ≤ 2*M.card := multipliers_cover_bound hn A M h h₀

theorem check5 (hst : s < t) (hs : N = m*x^2+s) (ht : N = m*y^2+t) :
    N ∈ collisionCandidates s t ∧ (collisionCandidates s t).card ≤ (t-s).divisors.card^2 :=
  ⟨collision_mem hst hs ht, collision_candidates_card s t⟩

theorem check6 (A S : Finset ℕ)
    (h : ∀ n ∈ A, ∃ i ∈ S, ∃ j ∈ S, i < j ∧ ∃ k u w, n = k*u^2+i ∧ n = k*w^2+j) :
    A.card ≤ ∑ i ∈ S, ∑ j ∈ S, (j-i).divisors.card^2 := collision_union_bound A S h

theorem check7 (hst : s < t) :
    ∃ A : Finset ℕ, (∀ n : ℕ, n ∈ A ↔ t < n ∧ ∃ u : ℕ, (n-s)*(n-t) = u^2) ∧
      2*A.card+1 = (((t-s)/(t-s).gcd 4)^2).divisors.card :=
  ⟨exactInputs s t,fun _ => mem_exactInputs hst,card_exactInputs hst⟩

abbrev P (n i j u : ℕ) : Prop :=
  0 < i ∧ i < j ∧ 2^j < n ∧ (n-2^i)*(n-2^j) = u^2

theorem check8 (hN : Odd N) (h₁ : P N a b x) (h₂ : P N c d y)
    (hs : c+d = a+b+2*r)
    (hr : ((2^r*x : ℕ) : ZMod N) = y ∨ ((2^r*x : ℕ) : ZMod N) = -(y : ZMod N)) :
    a = c ∧ b = d ∧ r = 0 := normalized_pairs_injective hN h₁ h₂ hs hr

theorem check9 (hN : Odd N) (h : P N a b x) (hk : a+b = 2*r) :
    ¬ ((x : ZMod N) = (↑(2^r : ℕ)) ∨ (x : ZMod N) = -(↑(2^r : ℕ))) :=
  normalized_pair_nontrivial hN h hk

theorem check10 {p : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h₁ : P (p^m) a b x) (h₂ : P (p^m) c d y) :
    Odd (a+b) ∧ a = c ∧ b = d :=
  ⟨prime_power_pair_odd hp ho hm h₁,prime_power_pair_unique hp ho hm h₁ h₂⟩

end KernelCheck

end Checks.Kernel

namespace Checks.Late

open Erdos11
namespace LateCheck

def minOne (n j : ℕ) := IsLeast {e : ℕ | ∃ k : ℕ, Squarefree k ∧ n = k + 2^e} j

theorem closed {n j : ℕ} (hs : ∃ k : ℕ, Squarefree k ∧ n = k + 2^j)
    (h : ∀ u : ℕ, u < j → ¬ ∃ k : ℕ, Squarefree k ∧ n = k + 2^u) : minOne n j :=
  ⟨hs, fun u hu => le_of_not_gt fun bad => h u bad hu⟩

theorem endpoints :
    minOne 1125957815426641 10 ∧
    minOne 1142409838064777 12 ∧
    minOne 11387974042225030813901381 16 ∧
    minOne o256Input 256 ∧ jointMinima d32Input 33 32 := by
  obtain ⟨_,_,ha,hb⟩ := least_exponent_ten
  obtain ⟨_,_,_,hc,hd⟩ := least_exponent_twelve
  obtain ⟨_,_,he,hf⟩ := least_exponent_sixteen
  obtain ⟨_,_,_,⟨k,_,hk,hk'⟩,hg⟩ := o256First
  obtain ⟨_,_,_,⟨w,_,hw,hw'⟩,hh⟩ := d32First
  obtain ⟨⟨z,_,hz,hz'⟩,hi⟩ := d32Pair
  refine ⟨closed ha hb, closed hc hd, closed he hf, closed ⟨k,hk,hk'⟩ hg,
    closed ⟨w,hw,hw'⟩ hh, ⟨32,32,rfl,z,hz,hz'⟩, ?_⟩
  rintro m ⟨a,b,rfl,h⟩
  by_contra! bad
  exact hi a b (by omega) (by omega) h

theorem witness_compatibility : One o256Input ∧ One d32Input ∧ Two d32Input := by
  obtain ⟨_,_,_,⟨k,_,hk,hk'⟩,_⟩ := o256First
  obtain ⟨_,_,_,⟨w,_,hw,hw'⟩,_⟩ := d32First
  obtain ⟨⟨z,_,hz,hz'⟩,_⟩ := d32Pair
  exact ⟨⟨k,256,hk,hk'⟩, ⟨w,33,hw,hw'⟩, ⟨z,32,32,hz,by rwa [add_assoc]⟩⟩

theorem four_digit_minimum : minOne o1024Input 1024 ∧ One o1024Input := by
  obtain ⟨_,_,_,⟨k,_,hk,he⟩,hf⟩ := o1024First
  exact ⟨closed ⟨k,hk,he⟩ hf, ⟨k,1024,hk,he⟩⟩

end LateCheck

end Checks.Late

namespace Checks.LiftSieve

open Erdos11 Finset
set_option autoImplicit false

theorem check1 (s : ℕ) : LocalPatterns 1 (fun n => worksAt n s) (fun n => worksAt n s) := by
  intro n hn P hp
  refine ⟨{s}, by simp, ?_, fun m hm => hm s (mem_singleton_self s)⟩
  intro b hb p ph he
  have e := mem_singleton.mp hb
  subst b
  obtain ⟨k, hk, rfl⟩ := hn
  rw [Nat.right_modEq_add_iff] at he
  exact Nat.squarefree_iff_prime_squarefree.mp hk p (hp p ph) (by rwa [← pow_two])

theorem check2 (f g : ℕ → ℕ) :
    let F := fun A : Finset ℕ => ∃ j, A = {f j, g j}
    Sparse (fun n => ¬ProgressionAt (fun m => ¬hasPattern F m) n ∧ ¬hasPattern F n) := by
  apply sparse_pattern_nonperiodic (M := 2)
  rintro A ⟨j, rfl⟩
  by_cases e : f j = g j <;> simp [e]

theorem check3 : LocalPatterns 0 (fun _ => True) (fun _ => True) :=
  fun _ _ _ _ => ⟨∅, by simp, by simp, by simp⟩

end Checks.LiftSieve

namespace Checks.LocalBudget

open Erdos11.Ordered Finset

noncomputable section

private def law (_ b : Bool) : ℝ := if b then 1 / 8 else 7 / 8
private def scope (_ : Bool) : Finset Bool := {true}
private def score (_ : Bool) (y : Bool → Bool) : ℝ :=
  if y true = true ∧ y false = true then 1 / 2 else 0

private theorem law_nonneg (a b : Bool) : 0 ≤ law a b := by
  cases b <;> norm_num [law]

private theorem law_mass (a : Bool) : ∑ b, law a b = 1 := by
  norm_num [Fintype.univ_bool, law]

private theorem score_nonneg (i : Bool) (y : Bool → Bool) : 0 ≤ score i y := by
  unfold score
  split <;> norm_num

private theorem bound (i : Bool) :
    OrderedScore (B := fun _ ↦ Bool) law [false, true] (scope i) (score i) (1 / 16) := by
  refine ⟨[false], true, [], rfl, by simp [scope], by simp [scope], by simp [Stable], ?_⟩
  intro y
  cases h : y false <;> norm_num [mean, Fintype.univ_bool, score, law, h]

private theorem load (a : Bool) : ∑ j with a ∈ scope j, (1 : ℝ) / 4 ≤ 1 / 2 := by
  cases a <;> norm_num [scope, Fintype.univ_bool]

theorem check1 (y : Bool → Bool) :
    9 / 16 ≤ success (B := fun _ ↦ Bool) (compatible scope) law score [false, true] y := by
  have h := ordered_local_lemma_of_budget (B := fun _ ↦ Bool)
    (w := fun _ ↦ 1 / 4) (c := fun _ ↦ 1 / 2) (p := fun _ ↦ 1 / 16)
    (S := scope) (F := score) law_nonneg law_mass score_nonneg bound
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    load (by intros; norm_num [scope]) y
  norm_num [Fintype.univ_bool] at h
  exact h

private theorem exp_bound (i : Bool) :
    1 / 16 ≤ 1 / 4 * Real.exp (-(∑ _a ∈ scope i, 2 * (1 / 2 : ℝ))) := by
  have h : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2))]
  have hh := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h
  rw [← Real.exp_add] at hh
  norm_num [scope] at hh ⊢
  linarith

theorem check2 : ∃ y : Bool → Bool, ¬ (y true = true ∧ y false = true) := by
  obtain ⟨y, hy⟩ := exists_ordered_assignment_of_exp_budget (B := fun _ ↦ Bool)
    (w := fun _ ↦ 1 / 4) (c := fun _ ↦ 1 / 2) (p := fun _ ↦ 1 / 16)
    (S := scope) (F := score) law_nonneg law_mass score_nonneg bound
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    load exp_bound
  refine ⟨y, fun he ↦ ?_⟩
  have hc : Clique (compatible scope) univ := by simp [Clique, compatible, scope]
  have h := hy univ hc
  norm_num [Fintype.univ_bool, score, he] at h

theorem check3 {ι A : Type*} [Fintype ι] [DecidableEq A] {S : ι → Finset A}
    {w : ι → ℝ} {c : A → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i < 1)
    (hc : ∀ a, c a < 1) (hl : ∀ a, ∑ j with a ∈ S j, w j ≤ c a)
    (a b : A) (hab : a ≠ b) {t : Finset ι} (ht : ∀ j ∈ t, a ∈ S j ∨ b ∈ S j) :
    (1 - c a) * (1 - c b) ≤ ∏ j ∈ t, (1 - w j) := by
  have hh (j : ι) (hj : j ∈ t) : ¬ Disjoint ({a, b} : Finset A) (S j) := by
    rw [not_disjoint_iff]
    rcases ht j hj with ha | hb
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩
  simpa [hab] using budget_product hw hw' hc hl hh

end

end Checks.LocalBudget

namespace Checks.Moment

open Erdos11

theorem check1 (p : ℕ) [Fact p.Prime] (μ : ZMod (p ^ 2) → ℝ)
    (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) (s : (ZMod (p ^ 2))ˣ)
    (d B : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod (p ^ 2), i ≠ 0 →
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) i = 0 →
      ‖cyclicSum μ i‖ ≤ d ^ 2)
    (hb : ∀ i : ZMod (p ^ 2), i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    (∑ x, ∑ y, μ x * μ y * μ (s.val * (x + y))) ≤
      d * (∑ x, μ x ^ 2) + B / p + 1 / (p : ℝ) ^ 2 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  change rotatedHit μ s ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ) ^ 2 by positivity)
  apply (square_hit_moment μ hp hm s d B hd hd1 hB hs hb).trans
  have hm₁ : (p : ℝ) ^ 2 * (B / p) = p * B := by field_simp
  have hm₂ : (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) = 1 := by field_simp
  rw [mul_add, mul_add, hm₁, hm₂]
  nlinarith only [mul_nonneg (mul_nonneg hp'.le hB) (sq_nonneg d)]

theorem check2 (μ : ZMod 1 → ℝ) (hm : μ 0 = 1) (s : (ZMod 1)ˣ) :
    rotatedHit μ s = 1 := by
  have hh (i : ZMod 1) : μ i = 1 := (congrArg μ (Subsingleton.elim i 0)).trans hm
  simp [rotatedHit, hh]

theorem check3 (N m : ℕ) [NeZero N] [NeZero m] (hmN : m ∣ N)
    (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (δ B : ℝ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ i : ZMod N, i ≠ 0 → ZMod.castHom hmN (ZMod m) i = 0 → ‖cyclicSum μ i‖ ≤ δ)
    (hb : ∀ i : ZMod N, i ≠ 0 → ‖cyclicSum μ i‖ ≤ B) :
    ∑ i, ‖cyclicSum μ i‖ ^ 4 ≤ δ * (N * ∑ x, μ x ^ 2) + m * (B ^ 2 * (1 - δ)) + 1 := by
  rw [← cyclic_plancherel]
  exact cyclic_moment μ hp hm hmN δ B 2 hd hd1 hB hs hb

end Checks.Moment

namespace Checks.OrderedLemma

open Erdos11.Ordered Finset

theorem check1 {ι : Type*} [DecidableEq ι] [Fintype ι]
    {K : ι → Finset ι} (hk : ∀ i j, j ∈ K i ↔ i ∈ K j)
    {J T : Finset ι} (hc : Clique K J) (ht : Clique K T)
    {w v : ι → ℝ} (he : ∀ i ∉ J, v i = w i)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hz : ∀ s, 0 < Z K w s)
    (hbad : 1 ≤ ∑ i ∈ T, v i) : Z K v univ ≤ 0 := by
  by_contra! h
  have hp := Z_clique_positive hk hc he hw hv hz h T (subset_univ _)
  rw [Z_clique hk ht] at hp
  exact (sub_pos.mp hp).not_ge hbad

noncomputable section

private def coin (_ _ : Bool) : ℝ := 1 / 2

private def support (_ : Bool) : Finset Bool := {true}

private def score (_ : Bool) (y : Bool → Bool) : ℝ :=
  if y true = y false then 1 / 2 else 0

private theorem coin_mass (a : Bool) : ∑ b, coin a b = 1 := by
  simp [Fintype.univ_bool, coin]

private theorem score_bound (i : Bool) :
    OrderedScore (B := fun _ ↦ Bool) coin [false, true] (support i) (score i) (1 / 4) := by
  refine ⟨[false], true, [], rfl, by simp [support], by simp [support], by simp [Stable], ?_⟩
  intro y
  cases h : y false <;> norm_num [mean, Fintype.univ_bool, score, coin, h]

private theorem product_bound (i : Bool) :
    (1 : ℝ) / 4 ≤ 1 / 2 * ∏ _j ∈ univ.erase i \ compatible support i, (1 - (1 : ℝ) / 2) := by
  have h : compatible support i = ∅ := by
    ext j
    simp [compatible, support]
  cases i <;> norm_num [h, Fintype.univ_bool]

theorem check2 (y : Bool → Bool) :
    1 / 4 ≤ success (B := fun _ ↦ Bool) (compatible support) coin score [false, true] y := by
  have h := ordered_local_lemma (B := fun _ ↦ Bool) (x := fun _ ↦ 1 / 2)
    (p := fun _ ↦ 1 / 4) (S := support) (F := score)
    (by intros; norm_num [coin]) coin_mass (by intros; unfold score; split <;> norm_num)
    score_bound (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    product_bound y
  norm_num [Fintype.univ_bool] at h
  exact h

theorem check3 : ∃ y : Bool → Bool, y true ≠ y false := by
  obtain ⟨y, hy⟩ := exists_ordered_assignment (B := fun _ ↦ Bool) (x := fun _ ↦ 1 / 2)
    (p := fun _ ↦ 1 / 4) (S := support) (F := score)
    (by intros; norm_num [coin]) coin_mass (by intros; unfold score; split <;> norm_num)
    score_bound (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    product_bound
  refine ⟨y, fun he ↦ ?_⟩
  have hc : Clique (compatible support) univ := by
    simp [Clique, compatible, support]
  have h := hy univ hc
  norm_num [Fintype.univ_bool, score, he] at h

end

end Checks.OrderedLemma

namespace Checks.PairCost

open Erdos11 Finset
set_option autoImplicit false

theorem check1 : (182 : ℚ) / 364^2 = 1 / 728 ∧ (183 : ℚ) / 365^2 < 1 / 728 := by
  norm_num

theorem check2 (t : ℕ) (ht : 364 ≤ t) :
    (↑((t + 1) / 2 : ℕ) : ℚ) / (t : ℚ)^2 ≤ 1 / 728 :=
  pairCost_nonzero_le ht (by omega)

theorem check3 :
    ∃ (W Z : Finset ℕ) (t : ℕ → ℕ) (c : ℕ → ℚ),
      W.card = 415 ∧ Z ⊆ W ∧ (∀ p ∈ W, 364 ≤ t p) ∧
      (∀ p ∈ Z, 2 ∣ t p) ∧ Set.InjOn t ↑Z ∧
      (∀ p ∈ Z, c p ≤ 1 / (t p : ℚ)) ∧
      (∀ p ∈ W, p ∉ Z → c p ≤ 1 / 728) ∧
      667 / 1000 < ∑ p ∈ W, c p := by
  let W := Ico (182 : ℕ) 597
  let Z := Ico (182 : ℕ) 364
  let t := fun p => if p ∈ Z then 2 * p else 364
  let c := fun p => if p ∈ Z then (1 : ℚ) / (2 * (p : ℚ)) else 1 / 728
  have hs : Z ⊆ W := by
    intro p hp
    obtain ⟨a, b⟩ := mem_Ico.mp hp
    exact mem_Ico.mpr (by omega)
  have hW : W.card = 415 := by simp [W, Nat.card_Ico]
  have ht (p : ℕ) (_ : p ∈ W) : 364 ≤ t p := by
    by_cases hp : p ∈ Z
    · have hp' := (mem_Ico.mp hp).1
      simp only [t, ite_eq_left hp]
      omega
    · simp [t, hp]
  have he (p : ℕ) (hp : p ∈ Z) : 2 ∣ t p := by simp [t, hp]
  have hi : Set.InjOn t ↑Z := by
    intro p hp q hq h
    simp only [t, ite_eq_left (show p ∈ Z from hp), ite_eq_left (show q ∈ Z from hq)] at h
    omega
  have hz (p : ℕ) (hp : p ∈ Z) : c p ≤ 1 / (t p : ℚ) := by simp [c, t, hp]
  have hn (p : ℕ) (_ : p ∈ W) (hp : p ∉ Z) : c p ≤ 1 / 728 := by simp [c, hp]
  have heq : (∑ p ∈ W, c p) = (415 : ℚ) / 728 +
      ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) := by
    have hf : W.filter (· ∈ Z) = Z := by
      ext p
      exact mem_filter.trans ⟨And.right, fun hp => ⟨hs hp, hp⟩⟩
    calc
      _ = ∑ p ∈ W, ((1 : ℚ) / 728 +
          if p ∈ Z then 1 / (2 * (p : ℚ)) - 1 / 728 else 0) := by
        refine sum_congr rfl fun p _ => ?_
        by_cases h : p ∈ Z <;> simp [c, h]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, hf, sum_const, nsmul_eq_mul, hW,
          ← mul_div_assoc, mul_one, Nat.cast_ofNat]
  have hm : 667 / 1000 < ∑ p ∈ W, c p := by
    rw [heq]
    linarith only [pairCost_excess_bounds.1]
  have hc := pairCost_card hs ht he hi hz hn hm
  exact ⟨W, Z, t, c, le_antisymm hW.le hc, hs, ht, he, hi, hz, hn, hm⟩

theorem check4 :
    (∑ p ∈ ({364,726,728,730} : Finset ℕ), 1 / (p : ℚ)) ≤ (4 : ℚ) / 728 +
      ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) := by
  let W : Finset ℕ := {364,726,728,730}
  have h := pairCost_sum_le (Z := W) (W := W) (t := id) (c := fun p => 1 / (p : ℚ))
    (Subset.refl W) (by decide) (by decide) (fun _ _ _ _ h => h)
    (fun _ _ => le_rfl) (fun _ hp h => (h hp).elim)
  rw [show W.card = 4 by decide, Nat.cast_ofNat] at h
  exact h

end Checks.PairCost

namespace Checks.PairCover

set_option autoImplicit false
open Erdos11 Finset

theorem check1 (P : Finset ℕ) (hp : OddPrimes P) (r : ℕ → ℕ)
    (hc : ∀ i j : ℕ, ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) :
    ∃ W ⊆ P, 415 ≤ W.card ∧
      ∀ p ∈ W, p.Prime ∧ Odd p ∧ 2 ^ (p-1) ≡ 1 [MOD p^2] :=
  pair_cover_many_wieferich hp (r := r) fun a => hc a.1 a.2

theorem check2 (P : Finset ℕ) (hp : OddPrimes P) (r : ℕ → ℕ)
    (h : ∀ W ⊆ P, (∀ p ∈ W, Wieferich p) → W.card ≤ 414) :
    ∃ i j : ℕ, ∀ p ∈ P, ¬2^i + 2^j ≡ r p [MOD p^2] := by
  by_contra! hn
  obtain ⟨W, sub, hw, hb⟩ := pair_cover_many_wieferich hp (r := r) fun a => hn a.1 a.2
  have := h W sub hb
  omega

theorem check3 : ((pairHits 364 1093 2).card : ℚ) ≤ 182 := by
  have hw : Wieferich 1093 := ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩
  have h := pairHits_nonzero_cost (b := 2) (L := 364) hw
    (by rw [known_square_orders.1]) (by decide)
  exact h.trans_eq (by norm_num)

theorem check4 (p : ℕ) (hp : p.Prime) (ho : Odd p) (he : 2 ∣ squareOrder p) :
    (pairHits (squareOrder p) p 0).card = squareOrder p := by
  have h := pair_zero_card hp ho (dvd_refl (squareOrder p))
  rw [ite_eq_left he, pow_two (squareOrder p)] at h
  have h' := Nat.eq_of_mul_eq_mul_right (squareOrder_pos hp ho) h
  exact h'

end Checks.PairCover

namespace Checks.PairField

open Erdos11
set_option autoImplicit false

private theorem w1093 : Wieferich 1093 :=
  ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩

private theorem w3511 : Wieferich 3511 :=
  ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩

theorem check1 : orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod 3511) = 1755 :=
  ⟨(wieferich_prime_order_eq w1093).trans known_square_orders.1,
    (wieferich_prime_order_eq w3511).trans known_square_orders.2⟩

theorem check2 : IsUnit ((2 : ZMod (1093 ^ 2)) ^ 363 - 2 ^ 364) := by
  apply wieferich_isUnit_pow_sub_pow w1093
  rw [known_square_orders.1]
  decide

theorem check3 : 2 ^ 182 + 2 ^ 0 ≡ 0 [MOD 1093 ^ 2] := by
  apply (wieferich_hit_isUnit_or_zero w1093 (i := 182) (j := 0) (Nat.ModEq.refl _)).resolve_left
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow w1093.1 (by decide)]
  decide +kernel

theorem check4 : IsUnit ((3511 ^ 2 + 2 : ℕ) : ZMod (3511 ^ 2)) := by
  have hit : 2 ^ 0 + 2 ^ 0 ≡ 3511 ^ 2 + 2 [MOD 3511 ^ 2] := by decide
  exact (wieferich_hit_isUnit_or_zero w3511 hit).resolve_right (by decide)

theorem check5 (i j : ℕ) : ¬ 2 ^ i + 2 ^ j ≡ 1093 [MOD 1093 ^ 2] := by
  intro h
  have hu := (wieferich_hit_isUnit_or_zero w1093 h).resolve_right (by decide)
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow w1093.1 (by decide)).mp hu dvd_rfl

theorem check6 : 2 ^ 0 + 2 ^ 1 ≡ 3 [MOD 3 ^ 2] ∧
    ¬ (IsUnit ((3 : ℕ) : ZMod (3 ^ 2)) ∨ 3 ≡ 0 [MOD 3 ^ 2]) := by
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3) (by decide)]
  decide

theorem check7 (p : ℕ) (hw : Wieferich p) :
    squareOrder p + 1 ≤ p ∧ ((squareOrder p + 1 : ℕ) : ZMod (p ^ 2)) ≠ 0 := by
  refine ⟨?_, wieferich_squareOrder_succ_ne_zero hw⟩
  have hle := wieferich_squareOrder_le hw
  have hp := hw.1.one_lt
  omega

end Checks.PairField

namespace Checks.PairGrid

open Erdos11 Finset
set_option autoImplicit false

theorem check1 : (pairHits 12 3 0).card = 24 ∧ (pairValues 12 3 0).card = 6 := by
  unfold pairValues pairHits
  decide +kernel

theorem check2 : (pairValues 6 3 3).card = 6 ∧ (pairValues 6 3 1).card = 3 := by
  unfold pairValues pairHits
  decide +kernel

theorem check3 : (pairValues 0 1093 2).card = 0 := by
  simp [pairValues, pairHits]

theorem check4 : pairHits 1 1093 2 = {(0,0)} := by
  unfold pairHits
  decide +kernel

theorem check5 (L : ℕ) : (pairValues L 1093 2).card ≤ 182 := by
  have hw : Wieferich 1093 := ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩
  have h := pairValues_le_half (r := 2) hw (by decide +kernel) L
  rw [known_square_orders.1] at h
  omega

end Checks.PairGrid

namespace Checks.PairObstruction

set_option autoImplicit false
open Erdos11

theorem check1 (a d : ℕ) (ha : Odd a) (h : d ∈ Set.Icc 1 (10^4143 : ℕ)) :
    ∃ t k b c : ℕ, Squarefree k ∧ a + d*t = k + 2^b + 2^c := by
  obtain ⟨t, k, b, c, hk, he⟩ := pair_exists_of_step_le h.1 ha h.2
  exact ⟨t, k, b, c, hk, he⟩

theorem check2 (a d : ℕ) (ha : Odd a) (hd : 0 < d) (he : Even d) (hb : d ≤ 10^4143) (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ Two (a + d*t) := by
  obtain ⟨t, ht⟩ := pair_exists_of_step_le hd (ha.add_even (he.mul_right N)) hb
  exact ⟨N+t, Nat.le_add_right .., by rwa [mul_add, ← add_assoc]⟩

end Checks.PairObstruction

namespace Checks.PairProgression

open Erdos11 Finset
set_option autoImplicit false

theorem check1 {a d : ℕ} (hd : 0 < d) (ha : Odd a) (h : ∀ t : ℕ, ¬ Two (a + d * t)) :
    ∃ r : ℕ → ℕ, ∀ i : ℕ, ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ p ^ 2 ∣ d ∧ 2 ^ i + 1 ≡ r p [MOD p ^ 2] := by
  obtain ⟨P, hp, hdiv, r, he⟩ := two_progression_cover hd ha h
  refine ⟨r, fun i => ?_⟩
  obtain ⟨p, hm, hi⟩ := he (i, 0)
  exact ⟨p, (hp p hm).1, (hp p hm).2, hdiv p hm, by simpa using hi⟩

private theorem known : Wieferich 1093 ∧ Wieferich 3511 := by
  constructor <;> exact ⟨by norm_num, Nat.odd_iff.mpr (by decide), by decide +kernel⟩

theorem check2 : 10 ^ 6 < (1093 : ℕ) ^ 2 := by
  have h := wieferich_step_gt_exact (d := 1093 ^ 2) (W := {1093}) (by decide)
    (by simpa using known.1) (by simp) (by simp)
  simpa only [card_singleton, mem_singleton, ite_true,
    ite_eq_right (by decide : (3511 : ℕ) ≠ 1093)] using h

theorem check3 : 10 ^ 7 < (3511 : ℕ) ^ 2 := by
  have h := wieferich_step_gt_exact (d := 3511 ^ 2) (W := {3511}) (by decide)
    (by simpa using known.2) (by simp) (by simp)
  simpa only [card_singleton, mem_singleton, ite_true,
    ite_eq_right (by decide : (1093 : ℕ) ≠ 3511)] using h

theorem check4 : 10 ^ 13 < (1093 : ℕ) ^ 2 * 3511 ^ 2 ∧
    (1093 : ℕ) ^ 2 * 3511 ^ 2 < 10 ^ 14 := by
  refine ⟨?_, by decide⟩
  exact wieferich_step_gt_of_card (W := {1093, 3511}) (N := 2) (by decide)
    (by simpa using known) (by simp) (by decide) (by decide)

theorem check5 {d : ℕ} (hd : 0 < d) {W : Finset ℕ} (hw : ∀ p ∈ W, Wieferich p)
    (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hne : W.Nonempty) (h1 : 1093 ∉ W) (h2 : 3511 ∉ W) :
    10 ^ (W.card * 10) < d := by
  simpa [h1, h2] using wieferich_step_gt_exact hd hw hdiv hne

theorem check6 {d : ℕ} (hd : 0 < d) {W : Finset ℕ} (hw : ∀ p ∈ W, Wieferich p)
    (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hc : 2 ≤ W.card) :
    10 ^ ((W.card - 2) * 10 + 12) < d := by
  refine lt_of_le_of_lt ?_ (wieferich_step_gt_of_card hd hw hdiv hc le_rfl)
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem check7 {d : ℕ} (hd : 0 < d) {W : Finset ℕ} (hw : ∀ p ∈ W, Wieferich p)
    (hdiv : ∀ p ∈ W, p ^ 2 ∣ d) (hc : 415 ≤ W.card) :
    10 ^ 4142 < d ∧ 10 ^ 4143 < d := by
  have h := wieferich_step_gt_of_card hd hw hdiv (by decide) hc
  rw [show (415 - 2 : ℕ) * 10 + 13 = 4143 by decide] at h
  exact ⟨wieferich_step_gt_415 hd hw hdiv hc, h⟩

end Checks.PairProgression

namespace Checks.PairZero

set_option autoImplicit false
open Finset Erdos11

theorem check1 : ∃ k, squareOrder 3 = 2 * k ∧ 0 ≡ 9 + k [MOD 2 * k] :=
  pair_zero_half_period Nat.prime_three (by decide) (by decide)

theorem check2 {p i : ℕ} (hp : p.Prime) (ho : Odd p) :
    ¬ 2 ^ i + 2 ^ i ≡ 0 [MOD p ^ 2] := by
  intro h
  obtain ⟨k, hk, he⟩ := pair_zero_half_period hp ho h
  have hd : 2 * k ∣ k := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_left_cancel' i (by rw [Nat.add_zero]; exact he.symm)
  have := squareOrder_pos hp ho
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd

theorem check3 {k L : ℕ} (hd : 2 * k ∣ L) :
    #{a ∈ range L ×ˢ range L | a.1 ≡ a.2 + k [MOD 2 * k]} * (2 * k) ≤ L ^ 2 :=
  (pair_half_period_card hd).le

theorem check4 : #{a ∈ range 0 ×ˢ range 0 | a.1 ≡ a.2 + 0 [MOD 2 * 0]} * (2 * 0) = 0 ^ 2 :=
  pair_half_period_card (dvd_zero _)

theorem check5 : #{a ∈ range 12 ×ˢ range 12 | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD 3 ^ 2]} = 24 := by
  decide +kernel

theorem check6 : #{a ∈ range 728 ×ˢ range 728 | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD 1093 ^ 2]} = 1456 := by
  have h := pair_zero_card (p := 1093) (L := 728) (by norm_num)
    (by decide) (by rw [known_square_orders.1]; decide)
  rw [known_square_orders.1, ite_eq_left (by decide : 2 ∣ 364)] at h
  exact (show ∀ n : ℕ, n * 364 = 728 ^ 2 → n = 1456 by omega) _ h

theorem check7 (i j : ℕ) : ¬ 2 ^ i + 2 ^ j ≡ 0 [MOD 3511 ^ 2] := by
  intro h
  obtain ⟨k, hk, _⟩ := pair_zero_half_period (by norm_num) (by decide) h
  rw [known_square_orders.2] at hk
  omega

theorem check8 {p L : ℕ} (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) :
    #{a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} * squareOrder p ≤ L ^ 2 := by
  rw [pair_zero_card hp ho hd]
  split <;> simp

end Checks.PairZero

namespace Checks.PatternClass

open Erdos11 Finset Filter
set_option autoImplicit false

theorem check1 (A : Finset ℕ) (a d : ℕ) (hd : 0 < d) (ha : ∀ s ∈ A, worksAt a s) :
    ∃ᶠ t : ℕ in atTop, ∀ s ∈ A, worksAt (a+d*t) s := by
  suffices h : LocalPatterns A.card (fun n => n = a) (fun m => ∀ s ∈ A, worksAt m s) from
    h.frequently rfl hd
  rintro n rfl P hp
  refine ⟨A, le_rfl, ?_, fun _ hh => hh⟩
  intro s hs p ph he
  obtain ⟨k,hk,eq⟩ := ha s hs
  rw [eq, Nat.right_modEq_add_iff] at he
  exact Nat.squarefree_iff_prime_squarefree.mp hk p (hp p ph) (by rwa [← pow_two])

theorem check2 (C : ℕ) (hC : 0 < C) :
    ∃ I : Finset ℕ, I ⊆ range (2*C) ∧ 2*C ≤ 2*I.card ∧
      ∀ i ∈ I, ∀ s ∈ (∅ : Finset ℕ), worksAt (0+0*i) s :=
  pattern_class_many (Y := 2) (by simp) (by simp) (by simpa using hC) (by simp)

end Checks.PatternClass

namespace Checks.Patterns

open Filter Erdos11 Finset
namespace PatternsCheck

abbrev hit (n s : ℕ) := ∃ m : ℕ, Squarefree m ∧ n = m + s
abbrev pattern (A B : Finset ℕ) (n : ℕ) :=
  Odd n ∧ (∀ s ∈ A, hit n s) ∧ ∀ s ∈ B, ¬ hit n s
abbrev ok (A : Finset ℕ) :=
  ∀ p : ℕ, Nat.Prime p → ∃ r : ℕ, Odd r ∧ ∀ s ∈ A, ¬ r ≡ s [MOD p^2]

variable (A B : Finset ℕ)

theorem check1 (hd : Disjoint A B) (ha : ok A) (N : ℕ) :
    let y := 4 * A.card + 2
    ∃ a d : ℕ, N < a ∧ 0 < d ∧ ∀ C : ℕ, a + d*y < C →
      ∃ I ⊆ range (y*C), y*C ≤ 2*I.card ∧
        ∀ i ∈ I, pattern A B (a+d*i) := pattern_many hd ha N

theorem check2 : (∃ᶠ n : ℕ in atTop, pattern A B n) ↔ Disjoint A B ∧ ok A :=
  shift_pattern_iff A B
theorem check3 {n : ℕ} (h : pattern A B n) :
    ∃ᶠ m : ℕ in atTop, pattern A B m := shift_pattern_frequently h
theorem check4 (g : ℕ → Prop) : ∃ᶠ n : ℕ in atTop,
    Odd n ∧ ∀ i ∈ A, (hit n (2^i) ↔ g i) := binary_pattern_frequently A g
theorem check5 (k : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧ hit n 2 ∧ hit n 3 ∧
    ∀ s ≤ k, hit n s → s = 2 ∨ s = 3 := two_successes (Or.inl ⟨1,rfl⟩) k

theorem check6 : ¬ ∃ᶠ n : ℕ in atTop, pattern {1,3} B n := by
  intro hf
  obtain ⟨r,ho,h⟩ := ((shift_pattern_iff {1,3} B).mp hf).2 2 Nat.prime_two
  have a := h 1 (by simp)
  have b := h 3 (by simp)
  simp only [Nat.ModEq, Nat.odd_iff] at a b ho
  omega

abbrev minima (n J M : ℕ) :=
  IsLeast {j : ℕ | ∃ m : ℕ, Squarefree m ∧ n = m + 2^j} J ∧
  IsLeast {k : ℕ | ∃ a b : ℕ, max a b = k ∧ ∃ m : ℕ,
    Squarefree m ∧ n = m + (2^a + 2^b)} M

theorem check7 (n J M : ℕ) (h : minima n J M) :
    J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := joint_minima_necessary h
theorem check8 (J M : ℕ) : (∃ᶠ n : ℕ in atTop, Odd n ∧ minima n J M) ↔
    J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := joint_minima_iff J M
theorem check9 (M : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧ minima n 0 M :=
  (joint_minima_iff 0 M).mpr (Or.inl rfl)
theorem check10 : ∃ᶠ n : ℕ in atTop, Odd n ∧ minima n 2026 11 :=
  (joint_minima_iff 2026 11).mpr (by decide)
theorem check11 : ¬ ∃ᶠ n : ℕ in atTop, Odd n ∧ minima n 2 0 := by
  rw [show (fun n => Odd n ∧ minima n 2 0) = (fun n => Odd n ∧ jointMinima n 2 0) from rfl,
    joint_minima_iff]
  decide

end PatternsCheck

end Checks.Patterns

namespace Checks.Pressure

set_option autoImplicit false
noncomputable section
open Finset Erdos11.Ordered

theorem check1 : splitScore (1/8) (fun _ : Unit ↦ 1) (fun _ ↦ 1/8) none = 1 := by
  norm_num [splitScore]

theorem check2 :
    splitScore (3/4) (fun i : Bool ↦ if i then 1 else 0)
      (fun _ ↦ 1/2) none = 0 ∧
    ∑ p : Bool × Bool, splitScore (3/4) (fun i : Bool ↦ if i then 1 else 0)
      (fun _ ↦ 1/2) (some p) = 4/3 := by
  rw [splitScore_overflow]
  norm_num [splitScore, Fintype.univ_bool]

private def law (_ b : Bool) : ℝ := if b then 1/8 else 7/8
private def f (_ : Unit) (z : Bool → Bool) : ℝ :=
  if z true then (if z false then 1 else 1/4) else 0
private def h (_ : Unit) (z : Bool → Bool) : ℝ :=
  if z false then 1/8 else 1/32
private def cost (v : Option (Unit × Unit)) (z : Bool → Bool) : ℝ :=
  splitScore (1/16) (fun i ↦ f i z) (fun i ↦ h i z) v
private def bound : Option (Unit × Unit) → ℝ
  | none => 1/16
  | some _ => 23/512
private def support : Option (Unit × Unit) → Finset Bool
  | none => {true}
  | some _ => univ

private theorem h_nonneg (i : Unit) (z : Bool → Bool) : 0 ≤ h i z := by
  unfold h
  split <;> norm_num

private theorem law_nonneg (a b : Bool) : 0 ≤ law a b := by
  cases b <;> norm_num [law]

private theorem stable (i : Unit) (k : Bool) (hk : k ∈ [true]) (z : Bool → Bool) (b : Bool) :
    h i (Function.update z k b) = h i z := by
  simp at hk
  simp [h, hk]

private theorem first (i : Unit) (z : Bool → Bool) :
    mean (B := fun _ ↦ Bool) law (f i) [true] z ≤ h i z := by
  cases hz : z false <;> norm_num [mean, law, h, f, hz, Fintype.univ_bool]

private theorem ordered (v : Option (Unit × Unit)) :
    OrderedScore (B := fun _ ↦ Bool) law [false,true] (support v) (cost v) (bound v) := by
  rcases v with _ | ⟨i,j⟩
  · exact ordered_light (u := [false]) (t := []) (a := true) rfl
      (by simp [support]) (by simp [support]) (by norm_num [bound])
      (fun i ↦ by simp [Stable]) stable first
  · refine ordered_pair (u := []) (t := [true]) (a := false) (v := [false]) (r := [true])
      rfl (by simp [support]) (by simp) rfl law_nonneg (by norm_num) stable h_nonneg
      first i j (by simp [support, Stable]) (by simp [support, Stable]) ?_
    intro z
    norm_num [mean, Fintype.univ_bool, h, law, bound]

private theorem hit_nonneg (i : Unit) (z : Bool → Bool) : 0 ≤ f i z := by
  unfold f
  split_ifs <;> norm_num

private theorem both (v : Option (Unit × Unit)) : true ∈ support v := by
  cases v <;> simp [support]

private theorem neighbor (i : Option (Unit × Unit)) :
    bound i ≤ 1/4 * ∏ _j ∈ univ.erase i \ compatible support i, (1 - (1 : ℝ)/4) := by
  have he : compatible support i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact disjoint_left.mp (mem_filter.mp hj).2 (both i) (both j)
  rw [he, sdiff_empty, prod_const, card_erase_of_mem (mem_univ _), card_univ]
  cases i <;> norm_num [bound, Fintype.card_option, Fintype.card_prod]

theorem check3 : cost none (fun b ↦ b) = 1/4 ∧ cost none (fun _ ↦ true) = 0 := by
  norm_num [cost, splitScore, f, h]

theorem check4 (y : Bool → Bool) :
    mean (B := fun _ ↦ Bool) law (cost (some ((),()))) [false,true] y = 23/512 := by
  norm_num [mean, Fintype.univ_bool, cost, splitScore, f, h, law]

theorem check5 : ∃ y : Bool → Bool, ¬(y false = true ∧ y true = true) := by
  obtain ⟨y, _, hy⟩ := exists_split_avoidance (B := fun _ ↦ Bool) (I := Unit)
    (K := Unit) (μ := law) (l := [false,true]) (U := support) (F := cost)
    (p := bound) (x := fun _ ↦ 1/4) (v := fun _ ↦ id) (a := fun _ ↦ true)
    (d := fun _ ↦ 1/16) (f := fun _ ↦ f) (h := fun _ ↦ h)
    law_nonneg (by intro a; norm_num [Fintype.univ_bool, law])
    (fun j z ↦ splitScore_nonneg (by norm_num) (fun i ↦ hit_nonneg i z) (fun i ↦ h_nonneg i z) j)
    ordered (by intro i; cases i <;> norm_num [bound]) (by intros; norm_num)
    (by intros; norm_num) neighbor (fun _ ↦ Function.injective_id) (fun _ ↦ both)
    (by intros; norm_num) (fun _ ↦ hit_nonneg) (fun _ ↦ h_nonneg) (fun _ _ _ ↦ rfl)
  refine ⟨y, fun bad ↦ ?_⟩
  simpa [f, bad.1, bad.2] using hy () ()

end

end Checks.Pressure

namespace Checks.ProgressionBlock

open Finset Erdos11
set_option autoImplicit false

#check @Erdos11.convolution_power_exists
#check @Erdos11.cyclic_even_restriction
#check @Erdos11.unnormalized_even_restriction

theorem progression_block {p n : ℕ} [NeZero p] (hn : 0 < n)
    (g : ZMod p) (h : ℕ) (Y : Finset (ZMod p)) (k : ℕ) (hk : 0 < k) :
    (∑ i : ↥Y, ‖∑ t : Fin n, ZMod.stdAddChar (i.val * g^(h+t.val))‖ ^ k)^4 ≤
      (n:ℝ)^(2*k) *
      (∑ z : ZMod p, (#{a : (↥Y) × (↥Y) | a.1.val - a.2.val = z} : ℝ) ^ 2) *
      ∑ j : ZMod p, ‖∑ t : Fin n, ZMod.stdAddChar (j * g^(h+t.val))‖ ^ (2*k) := by
  let f : Fin n → ZMod p := fun t ↦ g^(h+t.val)
  let μ : ZMod p → ℝ := fun x ↦ multiplicityOf f x / n
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hp : ∀ x, 0 ≤ μ x := by intro x; dsimp only [μ, multiplicityOf]; positivity
  have hm : ∑ x, μ x = 1 := by
    have hv : ∑ x, multiplicityOf f x = (n:ℝ) := by
      simpa using multiplicity_sum f (fun _ ↦ 1)
    simp only [μ, ← sum_div, hv, div_self hn']
  have hs (x : ZMod p) : (n:ℝ) * μ x = multiplicityOf f x :=
    mul_div_cancel₀ _ hn'
  have hφ (j : ZMod p) : (n:ℝ) * ‖cyclicSum μ j‖ =
      ‖∑ t : Fin n, ZMod.stdAddChar (j * f t)‖ := by
    have he : ((n:ℝ):ℂ) * cyclicSum μ j = ∑ t : Fin n, ZMod.stdAddChar (j * f t) := by
      rw [← sum_fiberwise' univ f (fun x ↦ ZMod.stdAddChar (j*x)), cyclicSum, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, hs, sum_const, nsmul_eq_mul]
      simp [multiplicityOf]
    rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  have he := unnormalized_even_restriction μ hp hm (fun i : ↥Y ↦ i.val) k hk n
  simp only [hφ] at he
  exact he

end Checks.ProgressionBlock

namespace Checks.Refined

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

end Checks.Refined

namespace Checks.ResidueGrid

open Erdos11 Finset
set_option autoImplicit false

theorem check1 (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (residueGraphCount (Icc 1 4) f) = 25 / 12 ∧
      residuePairMean (m := 24) (fun p ↦ residueGraphCount (Icc 1 4) f p ^ 2) ≤ 16 := by
  have h : ∀ m ∈ Icc 1 4, m ∣ 24 := by decide
  constructor
  · rw [residueGraphCount_mean _ h]
    norm_num [show Icc 1 (4 : ℕ) = {1,2,3,4} by decide]
  · have ht := residueGraphCount_secondMoment 4 h f
    norm_num at ht
    exact ht

theorem check2 (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (fun p ↦ residueGraphCount {4,6} f p ^ 2) ≤ 7 / 3 := by
  have h : ∀ m ∈ ({4,6} : Finset ℕ), m ∣ 24 := by decide
  have ht := residueSum_secondMoment_grid _ h (fun m ↦ residueGraph (f m)) 1
    (by intro m _ p; unfold residueGraph; split <;> simp)
    (by intro m _ _; rw [residuePairMean_graph])
  norm_num [show Nat.gcd 4 6 = 2 by decide, show Nat.gcd 6 4 = 2 by decide] at ht
  exact ht

theorem check3 {L : ℕ} [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (f g : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦
      (residueGraphCount (Icc 1 M) f p + residueGraphCount (Icc 1 M) g p)^2) ≤
      16 * (M : ℝ) := by
  let F (m : ℕ) (p : ZMod m × ZMod m) := residueGraph (f m) p + residueGraph (g m) p
  have hp (m : ℕ) (p : ZMod m × ZMod m) : 0 ≤ F m p := by
    unfold F residueGraph
    split <;> split <;> norm_num
  have hm (m : ℕ) [NeZero m] : residuePairMean (F m) ≤ 2 / (m : ℝ) := by
    unfold residuePairMean F
    rw [sum_add_distrib, add_div]
    change residuePairMean (residueGraph (f m)) + residuePairMean (residueGraph (g m)) ≤ _
    rw [residuePairMean_graph, residuePairMean_graph, ← add_div, one_add_one_eq_two]
  have h := residueSum_secondMoment M hL F 2 (fun m _ ↦ hp m) (fun m _ _ ↦ hm m)
  rw [show 4 * (M : ℝ) * 2^2 = 16 * M by ring] at h
  simpa only [residueGraphCount, residueSum, F, sum_add_distrib] using h

theorem check4 {L : ℕ} [NeZero L] (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 0) f p ^ 2) = 0 := by
  simp [residuePairMean, residueGraphCount, residueSum]

end Checks.ResidueGrid

namespace Checks.ResidueOverlap

open Erdos11 Finset

theorem check1 (q : ZMod 24 × ZMod 24) (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) :
    residuePairMean (fun p ↦
      if residuePair h₄ p = residuePair h₄ q ∧ residuePair h₆ p = residuePair h₆ q
        then 1 else 0) = 4 * (1 / 16) * (1 / 36) := by
  rw [residuePairMean_point]
  norm_num [show Nat.lcm 4 6 = 12 by decide]

theorem check2 (a b : ZMod 4) (c d : ZMod 6) (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) :
    residuePairMean (fun p ↦ residueRectangle {a} {b} (residuePair h₄ p) *
      residueRectangle {c} {d} (residuePair h₆ p)) ≤ 1 / 144 := by
  have h := residueRectangle_overlap h₄ h₆ {a} {b} {c} {d}
  norm_num [show Nat.gcd 4 6 = 2 by decide] at h
  exact h

theorem check3 (f : ZMod 4 → ZMod 4) (b : ZMod 6) (h₄ : 4 ∣ 24) (h₆ : 6 ∣ 24) :
    residuePairMean (fun p ↦ residueGraph f (residuePair h₄ p) *
      residueGraph (fun _ ↦ b) (residuePair h₆ p)) ≤ 1 / 6 := by
  have h := residueGraph_overlap h₄ h₆ f (fun _ ↦ b)
  norm_num [show Nat.gcd 4 6 = 2 by decide] at h
  exact h

theorem check4 {m n L : ℕ} [NeZero m] [NeZero n] [NeZero L]
    (hm : m ∣ L) (hn : n ∣ L) (hc : Nat.Coprime m n)
    (F : ZMod m × ZMod m → ℝ) (G : ZMod n × ZMod n → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) :
    residuePairMean (fun p ↦ F (residuePair hm p) * G (residuePair hn p)) ≤
      residuePairMean F * residuePairMean G := by
  simpa only [hc.gcd_eq_one, Nat.cast_one, one_pow, one_mul] using
    residuePairMean_overlap hm hn F G hF hG

theorem check5 {ι : Type*} [Fintype ι] {L : ℕ} [NeZero L]
    (r : ι → ℕ) [∀ i, NeZero (r i)] (h : ∀ i, r i ∣ L)
    (f : ∀ i, ZMod (r i) → ZMod (r i)) :
    residuePairMean (fun p ↦ ∏ i, residueGraph (f i) (residuePair (h i) p)) ≤
      ((∏ i, (r i : ℝ)) / (↑(univ.lcm r) : ℝ))^2 * ∏ i, (1 : ℝ) / r i := by
  simpa only [residuePairMean_graph] using
    residuePairMean_prod r h (fun i ↦ residueGraph (f i))
      (by intro i p; unfold residueGraph; split <;> simp)

end Checks.ResidueOverlap

namespace Checks.Restriction

open Erdos11 Finset
set_option autoImplicit false

theorem check1 {N : ℕ} [NeZero N] (μ : ZMod N → ℝ) (hp : ∀ x, 0 ≤ μ x)
    (hm : ∑ x, μ x = 1) (n : ℕ) (X : Finset (ZMod N)) :
    (∑ i : ↥X, ((n:ℝ) * ‖cyclicSum μ i.val‖)^6)^4 ≤
    (n:ℝ)^12 * spectrumEnergy (fun i : ↥X ↦ i.val) *
      ∑ j, ((n:ℝ) * ‖cyclicSum μ j‖)^12 :=
  unnormalized_even_restriction μ hp hm (fun i : ↥X ↦ i.val) 6 (by decide) n

end Checks.Restriction

namespace Checks.Run

open Erdos11 Filter
namespace RunCheck

abbrev works (n j : ℕ) := ∃ m : ℕ, Squarefree m ∧ n = m + 2^j
abbrev good (n r : ℕ) := (∀ j < r, ¬ works n j) ∧ ∀ j, r ≤ j → j < 2*r → works n j

theorem check1 (r : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧ good n r := paired_run_frequently r
theorem check2 {r n p : ℕ} (h : good n r) (hp : p.Prime) (i j : Fin r)
    (hi : 2^i.val ≡ n [MOD p^2]) (hj : 2^j.val ≡ n [MOD p^2]) : i = j :=
  run_no_repeat h hp hi hj
theorem check3 {r n : ℕ} (h : good n r) : ∃ f : Fin r → ℕ, Function.Injective f ∧
    ∀ i : Fin r, Nat.Prime (f i) ∧ 2^i.val ≡ n [MOD (f i)^2] := run_distinct_primes h
theorem check4 {a d r : ℕ} (hd : 0 < d) (h : ∀ t : ℕ, ∀ j < r, ¬ works (a+d*t) j)
    (hk : ∃ t : ℕ, ∀ j, r ≤ j → j < 2*r → works (a+d*t) j) :
    (r+1).factorial^2 ≤ d := run_step hd h hk
theorem check5 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (P.card+1).factorial ≤ ∏ p ∈ P, p := factorial_prime_product P hp
theorem check6 : ∃ᶠ n : ℕ in atTop, Odd n ∧ good n 0 := paired_run_frequently 0
theorem check7 {a d : ℕ} (hd : 0 < d) (h : ∀ t : ℕ, ¬ works (a+d*t) 0)
    (hk : works a 1) : 4 ≤ d := by
  have bound := run_step (a := a) (d := d) (r := 1) hd
    (fun t j hj => by rw [show j = 0 by omega]; exact h t)
    ⟨0,fun j h1 h2 => by simpa [show j = 1 by omega,worksAt,works] using hk⟩
  exact bound

end RunCheck

end Checks.Run

namespace Checks.Saturation

open Erdos11

variable (p q k L : ℕ) (P : Finset ℕ) (c r : ℕ → ℕ)
noncomputable abbrev m (p : ℕ) := orderOf (2 : ZMod (p^2))
abbrev oddprimes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ Odd p
abbrev wf (p : ℕ) := p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]
abbrev topPrime (p q : ℕ) :=
  q.Prime ∧ q ∣ m p ∧ ∀ d : ℕ, d.Prime → d ∣ m p → d ≤ q
abbrev classes (P : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD m p]
abbrev minimalClasses (P : Finset ℕ) (c : ℕ → ℕ) :=
  classes P c ∧ ∀ T ⊂ P, ¬ classes T c
noncomputable abbrev high (P : Finset ℕ) (q k : ℕ) :=
  P.filter fun p => k < (m p).factorization q
abbrev pairs (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ i j : ℕ, ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]
abbrev cluster (P : Finset ℕ) :=
  ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, max 2 (q-1) ≤ W.card ∧
    ∀ w ∈ W, wf w ∧ topPrime w q ∧ q < w ∧ q ∣ w-1
abbrev further (P : Finset ℕ) :=
  ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, 2 ≤ W.card ∧
    (if q = 13 then 10 else q-1) ≤ W.card ∧
    ∀ w ∈ W, wf w ∧ w ≠ 1093 ∧ w ≠ 3511 ∧ topPrime w q

theorem check1 (hp : p.Prime) (ho : Odd p) : m p ∣ p * (p-1) := squareOrder_dvd hp ho
theorem check2 (hp : p.Prime) (ho : Odd p) : 0 < m p := squareOrder_pos hp ho
theorem check3 (hp : p.Prime) (ho : Odd p) : orderOf (2 : ZMod p) ∣ p-1 := prime_order_dvd hp ho
theorem check4 (hp : p.Prime) (ho : Odd p) : wf p ↔ ¬ p ∣ m p := wieferich_iff hp ho
theorem check5 (hp : p.Prime) (ho : Odd p) (hw : ¬ wf p) :
    p * orderOf (2 : ZMod p) ∣ m p := ordinary_order_dvd hp ho hw
theorem check6 (hc : classes P c) : ∃ S ⊆ P, S.Nonempty ∧ minimalClasses S c :=
  minimal_exponent_subcover hc
theorem check7 (hp : oddprimes P) (hc : minimalClasses P c) (hq : q.Prime)
    (hs : (high P q k).Nonempty) :
    q^(L-k) ≤ ∑ p ∈ high P q k, q^(L-(m p).factorization q) :=
  weighted_saturation hp hc hq hs L
theorem check8 (hp : oddprimes P) (hc : minimalClasses P c) (hq : q.Prime)
    (hs : (high P q k).Nonempty) : q ≤ (high P q k).card :=
  slice_saturation hp hc hq hs
theorem check9 (hp : oddprimes P) (hc : minimalClasses P c) (hq : q.Prime)
    (hs : ∃ p ∈ P, q ∣ m p) : q ≤ (P.filter fun p => q ∣ m p).card :=
  prime_saturation hp hc hq hs
theorem check10 (hp : oddprimes P) (hc : classes P c) : cluster P := cover_wieferich_cluster hp hc
theorem check11 (hp : oddprimes P) (hc : pairs P r) : ∃ c, classes P c :=
  exponent_cover_of_two_cover hp (r := r) (fun ij => hc ij.1 ij.2)
theorem check12 (hp : oddprimes P) (hc : pairs P r) : cluster P :=
  two_cover_wieferich_cluster hp (r := r) (fun ij => hc ij.1 ij.2)
theorem check13 : m 1093 = 364 ∧ m 3511 = 1755 := known_square_orders
theorem check14 (hp : oddprimes P) (hc : classes P c) : further P := cover_new_wieferich hp hc
theorem check15 (hp : oddprimes P) (hc : pairs P r) : further P :=
  two_cover_new_wieferich hp (r := r) (fun ij => hc ij.1 ij.2)

theorem check16 (hp : oddprimes P) (hn : ∀ w ∈ P, wf w → w = 1093 ∨ w = 3511) : ¬ classes P c := by
  intro hc
  obtain ⟨_, _, W, hsub, hsize, _, h⟩ := cover_new_wieferich hp hc
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨hf, h1, h2, _⟩ := h w hw
  exact (hn w (hsub hw) hf).elim h1 h2

end Checks.Saturation

namespace Checks.SignedLift

set_option autoImplicit false
open Finset Erdos11

theorem check1 {G : Type*} [Fintype G] [AddCommGroup G] (D : G → ℝ) (x : G) :
    diffWeight (fun v ↦ ∑ a, D a * D (v-a)) x =
    ∑ z, diffWeight D z * diffWeight D (x-z) :=
  signedPairWeight_diff false D x

theorem check2 {G : Type*} [Fintype G] [AddCommGroup G] (D : G → ℝ) (x : G) :
    diffWeight (diffWeight D) x = ∑ z, diffWeight D z * diffWeight D (x-z) :=
  signedPairWeight_diff true D x

theorem check3 {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (D H : G → ℝ) (hd : ∀ a, 0 ≤ D a) (hdh : ∀ a, D a ≤ H a) :
    (∑ a, D a ^ 2) ^ 2 ≤ quadWeight H 0 := by
  let p := fun v : G ↦ if v = 0 then (1 : ℝ) else 0
  have hp (v : G) : 0 ≤ p v := by unfold p; split <;> norm_num
  have hlev (v : G) : (∑ a, D a ^ 2) * p v ≤ signedPairWeight true D v := by
    by_cases hv : v = 0
    · simp [p, hv, signedPairWeight, sq]
    · simp only [p, ite_eq_right hv, mul_zero]
      exact sum_nonneg fun a _ ↦ mul_nonneg (hd a) (hd _)
  obtain ⟨hl, he, hu⟩ := signed_pair_lift true D H p _ hd hdh hp
    (sum_nonneg fun _ _ ↦ sq_nonneg _) hlev 0
  have h0 : diffWeight p 0 = 1 := by simp [diffWeight, p]
  rw [h0, mul_one] at hl
  exact hl.trans (he.le.trans hu)

theorem check4 {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (neg : Bool) (D H P : Finset G) (h : ℕ) (hdh : D ⊆ H)
    (hlev : ∀ v ∈ P, h ≤ #{a ∈ D | (if neg then a-v else v-a) ∈ D}) :
    let w : G → ℝ := fun a ↦ if a ∈ H then 1 else 0
    ((h : ℝ)^2 * ∑ s, ∑ t, sharedWeight P w s t ^ 2) ^ 3 ≤
    (∑ x, diffWeight w x ^ 3) ^ 2 * ∑ x, quadWeight w x ^ 3 := by
  intro w
  let d := fun a ↦ if a ∈ D then (1 : ℝ) else 0
  apply signed_sharedWeight_cube neg d w P h
  · intro a
    unfold d
    split <;> norm_num
  · intro a
    by_cases ha : a ∈ D
    · simp [w, d, ha, hdh ha]
    · unfold d w
      split_ifs <;> norm_num
  · positivity
  · intro v hv
    simpa only [d, signedPairWeight, ite_mul, one_mul, zero_mul, sum_ite_mem,
      univ_inter, sum_boole] using
      (Nat.cast_le.mpr (hlev v hv) :
        (h : ℝ) ≤ (#{a ∈ D | (if neg then a-v else v-a) ∈ D} : ℝ))

theorem check5 (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/108) :
    let a := 1/144 - 11*c/4
    let δ := a + 2*c
    let m := 5/3 - δ
    let E := 13/3 + δ + 4*a + 12*c
    let q := 52/9 - δ/3
    (16/9 + 2*m - 5*δ/3 - 2*a - 8*c = (E+q)/2) ∧ 1/144 - 11*c/4 ≤ a := by
  intro a δ m E q
  let μ := 13/9 + δ/3
  let u := 2 - m
  constructor
  · unfold q E m δ a
    ring
  apply signed_family_from_triangle a c δ 0 μ m u 0 0 c E q
  · unfold δ a
    linarith
  · unfold δ
    ring
  · exact le_rfl
  · intro _
    have h := le_max_right ((15 : ℝ)/2) ((11 + 3*μ - 3*δ)/2)
    unfold μ at *
    linarith only [h]
  · unfold u
    ring
  · unfold μ u m
    exact le_of_eq (by ring)
  · exact le_rfl
  · exact le_rfl
  · exact hc
  · simp
  · apply le_max_of_le_left
    simp [E]
  · apply le_max_of_le_left
    unfold q μ
    exact le_of_eq (by ring)
  · unfold q E u m δ a
    exact le_of_eq (by ring)

theorem check6 :
    (13/3 + 4*(1/18 + 1/18) : ℝ) < 89/18 ∧ (1/144 : ℝ) ≤ 1/18 := by
  constructor
  · norm_num
  have h := signed_family_exponents (1/18) 0 0 (1/18) (133/72) 0 0 0 (89/18) (52/9)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
    (le_max_of_le_right (by norm_num)) (by norm_num) (by norm_num)
  simpa using h

theorem check7 (a δ m E q : ℝ) (ha : δ ≤ a) (hm : 5/3 - δ ≤ m)
    (hE : E ≤ max (13/3 + δ + 4*a) (11/12 + δ/2 + 3*a + 2*m))
    (hq : q ≤ 52/9 - δ/3)
    (hrev : 16/9 + 2*m - 5*δ/3 - 2*a ≤ (E+q)/2) :
    1/144 ≤ a := by
  have h := signed_family_exponents a 0 δ (a - δ) m 0 0 0 E q
    (by ring) (sub_nonneg.mpr ha) le_rfl le_rfl le_rfl (by norm_num)
    (by simpa using hm)
    (hE.trans (max_le_max (by linarith only [ha]) (by linarith only [ha]))) hq
    (by simpa using hrev)
  simpa using h

end Checks.SignedLift

namespace Checks.Slots

open Finset Erdos11
open scoped Classical

namespace SlotsCheck

theorem labels {k : ℕ} (P : Finset ℕ) (r : ℕ → ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p)
    (hc : ∀ u : Fin (k+1) → ℕ, ∃ p ∈ P, (∑ i, 2^(u i)) ≡ r p [MOD p^2])
    (hi : ∀ p ∈ P, ∃ u : Fin (k+1) → ℕ,
      ∀ t ∈ P, (∑ i, 2^(u i)) ≡ r t [MOD t^2] → t = p) :
    (∑ p ∈ P with ¬(2^(p-1) ≡ 1 [MOD p^2]), (p-2)) <
      (P.filter fun p => 2^(p-1) ≡ 1 [MOD p^2]).card := by
  have hmin : minimalTupleCover (k+1) P r := by
    refine ⟨hc,fun p h h' => ?_⟩
    obtain ⟨u,hu⟩ := hi p h
    obtain ⟨q,hq,he⟩ := h' u
    exact (mem_erase.mp hq).1 (hu q (mem_erase.mp hq).2 he)
  have hw : ∀ p ∈ P, Wieferich p ↔ 2^(p-1) ≡ 1 [MOD p^2] :=
    fun p h => ⟨fun e => e.2.2, fun e => ⟨(hp p h).1,(hp p h).2,e⟩⟩
  have h₁ : (P.filter fun p => ¬Wieferich p) =
      (P.filter fun p => ¬(2^(p-1) ≡ 1 [MOD p^2])) :=
    filter_congr fun p h => not_congr (hw p h)
  have h₂ : P.filter Wieferich = (P.filter fun p => 2^(p-1) ≡ 1 [MOD p^2]) :=
    filter_congr hw
  rw [← h₁,← h₂]
  exact tuple_ordinary_budget hp hmin

theorem two_sites {P : Finset ℕ} {c : ℕ → ℕ} (hp : OddPrimes P)
    (hc : MinimalExponentCover P c) (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hd : q ≠ r)
    (hu : ∃ p ∈ P, q ∣ orderOf (2 : ZMod (p^2)))
    (hv : ∃ p ∈ P, r ∣ orderOf (2 : ZMod (p^2))) :
    q+r ≤ P.card+1 := by
  have hn : (q,0) ≠ (r,0) := fun h => hd (congrArg Prod.fst h)
  have hm := simultaneous_saturation hp hc {(q,0),(r,0)}
    ⟨(q,0),mem_insert_self ..⟩ (by
      intro z h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · simpa only [Nat.zero_add,pow_one,squareOrder] using And.intro hq hu
      · simpa only [Nat.zero_add,pow_one,squareOrder] using And.intro hr hv)
  have hlt := hm.trans_le (card_le_card (filter_subset ..))
  rw [sum_insert (by simpa using hn : (q,0) ∉ ({(r,0)} : Finset (ℕ × ℕ))),
    sum_singleton] at hlt
  dsimp at hlt
  omega

end SlotsCheck

end Checks.Slots

namespace Checks.Spectrum

open Finset Erdos11
set_option autoImplicit false

theorem check1 {N : ℕ} [NeZero N] (x : ZMod N) :
    spectrumEnergy (fun _ : Bool ↦ x) = 16 := by
  unfold spectrumEnergy
  rw [sum_eq_single (0 : ZMod N)]
  · norm_num [multiplicityOf, Fintype.card_prod]
  · intro y _ hy
    simp [multiplicityOf, Ne.symm hy]
  · simp

theorem check2 {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (X : Finset (ZMod N)) (r C : ℝ) (hr : 0 ≤ r)
    (hc : ∑ j, ‖cyclicSum μ j‖ ^ 6 ≤ N*C)
    (hs : ∀ i ∈ X, r ≤ ‖cyclicSum μ i‖) :
    ((X.card : ℝ) * r^3)^4 ≤
      (∑ z : ZMod N, (#{a : (↥X) × (↥X) | a.1.val - a.2.val = z} : ℝ) ^ 2) *
        (N*C) := by
  have h := spectrum_level_bound μ hp hm (fun i : ↥X ↦ i.val) r hr (fun i ↦ hs _ i.property)
  rw [Fintype.card_coe] at h
  exact h.trans (mul_le_mul_of_nonneg_left hc (sum_nonneg fun _ _ ↦ sq_nonneg _))

end Checks.Spectrum

namespace Checks.Support

open Finset Erdos11
namespace IndependentSupportCheck

variable {k p B t a : ℕ} {P Q : Finset ℕ} {r c : ℕ → ℕ}
noncomputable def period (p : ℕ) := orderOf (2 : ZMod (p^2))
noncomputable def per (Q : Finset ℕ) := Q.lcm period
def good (Q : Finset ℕ) := ∀ p ∈ Q, Nat.Prime p ∧ Odd p
def covers (m : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ e : Fin m → ℕ, ∃ p ∈ P, (∑ i, 2 ^ e i) ≡ r p [MOD p ^ 2]
def tight (m : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  covers m P r ∧ ∀ p ∈ P, ¬covers m (P.erase p) r
def row (Q : Finset ℕ) (c : ℕ → ℕ) (j : ℕ) := ∃ p ∈ Q, j ≡ c p [MOD period p]

noncomputable def holes (Q : Finset ℕ) (c : ℕ → ℕ) : ℚ :=
  (((range (per Q) \ Q.biUnion (fun p =>
    (range (per Q)).filter (fun j => j ≡ c p [MOD period p]))).card : ℚ) / per Q)

def threshold (B : ℕ) :=
  ∀ T : ℕ, B < T → ∀ Q : Finset ℕ, good Q → (∀ p ∈ Q, period p ≤ T) →
    ∀ c, 0 < holes Q c → 1 / (T : ℚ) < holes Q c

theorem check1 (hp : 0 < period p) (hd : period p ∣ t) :
    (((range t).filter (fun i => i ≡ a [MOD period p])).card : ℚ) ≤
      (t : ℚ) * (1 / period p) := hitClass_bound hp a hd
theorem check2 (hp : p.Prime) (ho : Odd p) (hq : good Q) (hn : ¬∀ i, row Q c i)
    (h : ∀ i : ℕ, row Q c i ∨ i ≡ a [MOD period p]) :
    period p ∣ per Q ∧ 0 < holes Q c ∧ holes Q c ≤ 1 / (period p : ℚ) :=
  completes_gap hp ho hq hn h
theorem check3 (hp : good P) (hm : p ∈ P) (h : covers (k+1) P r)
    (hn : ¬covers (k+1) (P.erase p) r) :
    ∃ Q ⊆ P.erase p, ∃ c : ℕ → ℕ, period p ∣ per Q ∧
      0 < holes Q c ∧ holes Q c ≤ 1 / (period p : ℚ) :=
  indispensable_gap hp hm h hn
theorem check4 (hb : threshold B) (hp : good P) (hc : tight (k+1) P r) :
    ∀ p ∈ P, period p ≤ B := max_order_of_threshold hb hp hc
theorem check5 (hb : threshold B) :
    ∃ S : Finset ℕ, good S ∧
      ∀ k : ℕ, ∀ P : Finset ℕ, ∀ r, good P → tight (k+1) P r → P ⊆ S :=
  finite_support_of_threshold hb
theorem check6 (h : covers k P r) : ∃ Q ⊆ P, tight k Q r := minimal_subcover h
theorem check7 (h : k ≤ a) (h' : a + 2 ≤ 2^(k+1)) :
    ∃ e : Fin k → ℕ, (∑ i, 2 ^ e i) = a := powerSum_interval k a h h'
theorem check8 (hp : good P) (h : covers k P r) : 2^(k+1) ≤ (∏ p ∈ P, p^2) + k :=
  tuple_cover_product hp h
theorem check9 (hb : threshold B) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ P : Finset ℕ, good P → ∀ r, ¬covers k P r :=
  no_large_arity_of_threshold hb
end IndependentSupportCheck

end Checks.Support

namespace Checks.Third

open Erdos11
open Filter

theorem check1 (H : erdos_11) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ k a b l : ℕ, 0 < k ∧ Squarefree k ∧
    1 ≤ a ∧ a < b ∧ b ≤ 57 ∧ l ≠ a ∧ l ≠ b ∧ n = k + 2^a + 2^b + 2^l := by
  refine (eventually_three H).mono ?_
  intro n hn ho
  obtain ⟨k,a,b,l,hk,ha,hab,hb,hla,hlb,he⟩ := hn ho
  exact ⟨k,a,b,l, Nat.pos_of_ne_zero hk.ne_zero,hk,ha,hab,hb,hla,hlb,he⟩

theorem check2 (n : ℕ) (hn : Odd n) (B : ℕ) (hB : B + 2^57 + 2 ≤ n)
    (H : ∀ m : ℕ, Odd m → B ≤ m → m < n → n ≤ m + 2^57 + 2 →
        ∃ k l : ℕ, Squarefree k ∧ 1 ≤ l ∧ m = k + 2^l) :
    ∃ k a b l : ℕ, 0 < k ∧ Squarefree k ∧ 1 ≤ a ∧ a < b ∧ b ≤ 57 ∧
    1 ≤ l ∧ l ≠ a ∧ l ≠ b ∧ n = k + 2^a + 2^b + 2^l := by
  obtain ⟨k,a,b,l,hk,_,ha,hab,hb,hl,hla,hlb,he⟩ :=
    three_transfer (d:=1) (by decide) hn hB H
  exact ⟨k,a,b,l,Nat.pos_of_ne_zero hk.ne_zero,hk,ha,hab,hb,hl,hla,hlb,he⟩

end Checks.Third

namespace Checks.Transfer

open Erdos11

theorem check1 : ShortRange 50 ↔ HercherBound := Iff.rfl
theorem check2 (h : HercherBound) (n : ℕ) (hn : Odd n) (lo : 7 ≤ n) (hi : n < 2^51) :
    ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ b < (n-2).log2 ∧ (n-2).log2 ≤ 50 ∧
    n = k + 2^(n-2).log2 + 2^b :=
  distinct_of_short (T := 50) h hn lo hi

theorem check3 (h : ∀ m, Odd m → 1 < m → Erdos11.One m) (n : ℕ) (ho : Odd n) (hl : 7 ≤ n) :
    ∃ k a b : ℕ, Squarefree k ∧ b < a ∧ n = k + 2^a + 2^b := by
  obtain ⟨k,a,b,hk,_,hba,_,he⟩ := distinct_transfer (T:=n.log2) (d:=0) (by decide)
    (fun m hm ht _ => by
      obtain ⟨k,b,hk,he⟩ := h m hm ht
      exact ⟨k,b,hk,Nat.zero_le _,he⟩) ho hl Nat.lt_log2_self
  exact ⟨k,a,b,hk,hba,he⟩

theorem check4 (h : HercherBound) (n : ℕ) (hn : Odd n) (hl : 2^50+3 ≤ n+2^14) (hi : n < 2^86) :
    ∃ (k : ℕ) (S : Finset ℕ), Squarefree k ∧ S.card = 37 ∧
      (∀ j ∈ S, 1 ≤ j ∧ j < 86) ∧ (S.filter (fun i => i ≤ 13)).card = 1 ∧
      n = k + ∑ i ∈ S, 2^i := prescribed_distinct (T:=50) (r:=36) h (by decide) hn hl hi

end Checks.Transfer

namespace Checks.Walk

open Erdos11 Finset

theorem check1 {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] (v : I → ZMod (p^2))
    (c : I × I → ZMod (p^2)) (hc : ∀ i j, c (i,j) = v i + v j)
    (B : ℝ) (hb : 0 ≤ B)
    (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf c) i‖ ≤ B) :
    (↑(p^2 : ℕ) : ℝ) * (Fintype.card (I × I) : ℝ)^6 ≤
      (Fintype.card I : ℝ)^4 *
      ((∑ z, multiplicityOf (walkOutput Prod.fst (Equiv.prodComm I I) id) z ^ 2) *
        (Fintype.card (I × I) * (Fintype.card ((I × I) × I) : ℝ)^2 +
          B * (↑(p^2 : ℕ) * Fintype.card ((I × I) × I)))) := by
  exact edge_collision_bound Prod.fst (Equiv.prodComm I I) (fun _ ↦ rfl)
    id v c (fun i ↦ hc i.1 i.2) B hb hB

theorem check2 (N : ℕ) [NeZero N] (x : ZMod N) :
    multiplicityOf (fun _ : Bool ↦ x) x = 2 := by
  simp [multiplicityOf]

theorem check3 {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (src : E → V) (flip : E ≃ E) :
    (Fintype.card E : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 2 *
       Fintype.card (ThreeWalk src flip) := by
  rw [three_walk_count]
  exact three_edge_degree_lower src flip

end Checks.Walk

namespace Checks.WalkIndices

open Erdos11 Finset
namespace FiniteKeys
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
abbrev Edge := Bool × Bool
def opposite : Edge ≃ Edge where
  toFun e := (!e.1, e.2)
  invFun e := (!e.1, e.2)
  left_inv := by rintro ⟨b,k⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,k⟩; cases b <;> rfl

def countQ {W K : Type} [Fintype W] [Fintype K] [DecidableEq K] (k : W → K) : ℕ :=
  ∑ z, (#{w | k w = z}) ^ 2

theorem countQ_is_moment {W K : Type} [Fintype W] [Fintype K] [DecidableEq K] (k : W → K) :
    (countQ k : ℝ) = ∑ z, multiplicityOf k z ^ 2 := by
  simp only [countQ, multiplicityOf, Nat.cast_sum, Nat.cast_pow]

abbrev Vertex := Unit ⊕ Unit
def part (e : Edge) : Vertex := if e.1 then .inr () else .inl ()
def label (e : Edge) : Bool := e.2
def same (_ : Edge) : Bool := false

theorem two_parts :
    Fintype.card (ThreeWalk part opposite) = 16 ∧
    countQ (walkOutput part opposite label) = 32 ∧
    countQ (walkOutput part opposite same) = 128 := by
  decide +kernel

theorem two_parts_moment :
    (∑ z, multiplicityOf (walkOutput part opposite label) z ^ 2) = 32 ∧
    (∑ z, multiplicityOf (walkOutput part opposite same) z ^ 2) = 128 := by
  rw [← countQ_is_moment, ← countQ_is_moment, two_parts.2.1, two_parts.2.2]
  norm_num

theorem two_parts_bound :
    (1 : ℝ) * (Fintype.card Edge : ℝ) ^ 6 ≤
      (Fintype.card Vertex : ℝ) ^ 4 *
      ((∑ z, multiplicityOf (walkOutput part opposite label) z ^ 2) *
        (Fintype.card Bool * (Fintype.card (Bool × Vertex) : ℝ)^2 +
          0 * (1 * Fintype.card (Bool × Vertex)))) := by
  simpa only [Nat.cast_one] using
    edge_collision_bound part opposite (fun e ↦ opposite.symm_apply_apply e) label
      (fun _ ↦ (0 : ZMod 1)) (fun _ ↦ 0) (by simp) 0 le_rfl
      (fun i h ↦ False.elim (h (Subsingleton.elim i _)))

theorem raw_cap_required :
    (9 : ℕ) * 16 ^ 2 ≤ 32 * (2 * 4 ^ 2 + 2 * (9 * 4)) ∧
    (9 : ℕ) * 16 ^ 2 > 32 * (2 * 4 ^ 2 + 1 * (9 * 4)) ∧
    (9 : ℕ) * 4 ^ 6 > 2 ^ 4 * (32 * (2 * 4 ^ 2 + 1 * (9 * 4))) := by
  decide

abbrev Star := Unit ⊕ Bool
def star (e : Edge) : Star := if e.1 then .inr e.2 else .inl ()
def starLab (e : Edge) : Bool := e.1 && e.2
def along (w : ThreeWalk star opposite) : (Bool × Star) × Bool :=
  ((starLab (opposite w.2.1), star (opposite w.2.2)), starLab w.1)

theorem star_counts :
    Fintype.card (ThreeWalk star opposite) = 8 ∧
    countQ (walkOutput star opposite starLab) = 20 ∧ countQ along = 12 := by
  decide +kernel

end FiniteKeys

end Checks.WalkIndices

namespace Checks.Weight

open Finset Erdos11
open scoped Classical
set_option autoImplicit false
namespace WeightAudit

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

theorem repeatedReduction (a d : ℕ) (hd : 0 < d) (ha : Odd a)
    (hf : ∀ t : ℕ, ¬ ∃ k i j : ℕ, Squarefree k ∧ a + d*t = k + 2^i + 2^j) :
    ∃ S : Finset ℕ, 242 ≤ S.card ∧ ∀ p ∈ S, DirectAudit.W p ∧ p > 100000 ∧ p^2 ∣ d := by
  apply DirectAudit.stepFactors a d hd ha
  intro t i k hk he
  exact hf t ⟨k,i,i,hk,by rw [he,pow_succ (2:ℕ) i,mul_two,add_assoc]⟩

end ScopeAudit

end Checks.Weight

namespace Checks.WordCover

open Finset Erdos11
namespace IndependentWordCheck
variable {k d p i H s : ℕ} {P S : Finset ℕ} {r : ℕ → ℕ}

def powers (k s : ℕ) := ∃ j ≤ k, ∃ e : Fin j → ℕ, (∑ i, 2^(e i)) = s
def oddPrimes (P : Finset ℕ) := ∀ q ∈ P, q.Prime ∧ Odd q
def hits (k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ e : Fin k → ℕ, ∃ p ∈ P, (∑ i, 2^(e i)) ≡ r p [MOD p^2]
def extra (p : ℕ) := (p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]) ∧ 100000 < p
theorem check1 (hm : 0 < k) (hp : ∀ j ∈ S, k < j) :
    (∑ j ∈ S, 1 / (j : ℚ)^2) ≤ 1 / (k : ℚ) := reciprocal_squares S k hm hp
theorem check2 (h : s < 2^(2*k+1)) : powers k s ∨ powers k (2^(2*k+1)-1-s) :=
  complementary_shifts k s h
theorem check3 (hp : oddPrimes P) (h : hits (k+1) P r) (hi : i ≤ k) :
    hits (i+1) P r := tuple_cover_mono hp h hi
theorem check4 (hp : oddPrimes P) (h : hits (k+1) P r)
    (hn : S.Nonempty) (hs : S ⊆ range H) (hw : ∀ i ∈ S, powers k i) :
    (66368 : ℚ) * S.card < 100000 * ((moreW P).card : ℚ) + H :=
  sparse_shift_count hp h hn hs hw
theorem check5 (hp : oddPrimes P) (h : hits (k+1) P r) :
    ∃ W ⊆ P, (∀ q ∈ W, extra q) ∧ 66366 * 4^k < 100000 * W.card :=
  exponential_coverage_cost hp h
theorem check6 : ∃ S : Finset ℕ, S ⊆ range (2^d) ∧ (∀ s ∈ S, powers k s) ∧
    S.card = ∑ j ∈ range (k+1), d.choose j :=
  sparse_block_count d k
theorem check7 (hd : d ≤ 33) (hp : oddPrimes P) (h : hits (k+1) P r) :
    ∃ W ⊆ P, (∀ q ∈ W, extra q) ∧
      66368 * (∑ j ∈ range (k+1), d.choose j) < 100000 * W.card :=
  binomial_coverage_cost hd hp h
theorem check8 (hp : oddPrimes P) (h : hits 5 P r) :
    ∃ W ⊆ P, (∀ q ∈ W, extra q) ∧ 31152 ≤ W.card := by
  obtain ⟨W, hs, hm, hl⟩ := binomial_coverage_cost (k := 4) (d := 33) (by decide) hp h
  have he : (∑ j ∈ range (4+1), (33:ℕ).choose j) = 46938 := by decide +kernel
  rw [he] at hl
  exact ⟨W, hs, hm, by omega⟩

end IndependentWordCheck

end Checks.WordCover

namespace Checks.Zero

namespace ZeroCheck

open Erdos11

abbrev P (N a b v : ℕ) := a < b ∧ 2^b < N ∧ (N-2^a)*(N-2^b) = v^2

variable {N p m r a b c d v y h : ℕ}

theorem check1 (hN : Odd N) (h₁ : P N a b v) (h₂ : P N c d y) (ho : Odd (a+b))
    (hs : c+d = a+b+2*h)
    (hr : ((2^h*v : ℕ) : ZMod N) = y ∨ ((2^h*v : ℕ) : ZMod N) = -(y : ZMod N)) :
    (a = c ∧ b = d) ∨
    (2 ≤ h ∧ N = 2^(2*h)+1 ∧ a=0 ∧ b=h+1 ∧ c=h+1 ∧ d=2*h) :=
  normalized_odd_binary_pairs hN h₁ h₂ ho hs hr

theorem check2 (hp : p.Prime) (ho : Odd p) (hm : 0 < m) (h₁ : P (p^m) a b v)
    (h₂ : P (p^m) c d y) :
    (a=c ∧ b=d) ∨ ∃ s, 2 ≤ s ∧ p^m=2^(2*s)+1 :=
  prime_power_binary_pairs hp ho hm h₁ h₂

theorem check3 (hp : p.Prime) (ho : Odd p) (hm : 0 < m) (hr : 2 ≤ r) (hn : p^m=2^(2*r)+1) :
    (∃ x, P (p^m) a b x) ↔
      (a=0 ∧ b=r+1) ∨ (a=0 ∧ b=2*r) ∨ (a=r+1 ∧ b=2*r) :=
  prime_power_binary_family hp ho hm hr hn

end ZeroCheck

end Checks.Zero

namespace Checks.BlockLift

set_option autoImplicit false
open Erdos11 Filter

theorem check1 : Two 3 ∧ ¬powerGrid 3 1 0 := by
  refine ⟨⟨1,0,0,squarefree_one,rfl⟩,?_⟩
  rintro ⟨a,b,L,ha,_,hb,h⟩
  obtain ⟨k,_,hk⟩ := h 0 (by decide) 0 (by decide)
  simp only [zero_mul, add_zero] at hk
  have h₁ : 2^1 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
  have h₂ : 2^1 ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem check2 (n B : ℕ) : powerRun n 0 B ∧ powerGrid n 0 B :=
  ⟨⟨B+1,B+1,by omega,by omega,by simp⟩,⟨B+1,B+2,B+1,by omega,by omega,by simp,by simp⟩⟩

theorem check3 (n K B : ℕ) (h : powerGrid n (K+1) B) :
    ∃ k a b : ℕ, B < a ∧ a < b ∧ Squarefree k ∧ n = k + 2^a + 2^b := by
  obtain ⟨a,b,L,ha,_,hb,he⟩ := h
  obtain ⟨k,hk,eq⟩ := he 0 (by omega) 0 (by omega)
  simp only [zero_mul, add_zero, ← add_assoc] at eq
  exact ⟨k,a,b,ha,by omega,hk,eq⟩

end Checks.BlockLift

namespace Checks.BlockProgressions

set_option autoImplicit false
open Erdos11 Finset Filter

theorem check1 {a d : ℕ} (ha : Odd a) (hd : 0 < d) (hs : Squarefree d) (K B : ℕ) :
    (∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerRun (a+d*t) K B) ∧
    (∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerGrid (a+d*t) K B) := by
  have h (r : ℕ) (hr : 0 < r) : fewWieferichSquares d r := by
    intro W hw hdiv
    have hempty : W = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p ph
      exact Nat.squarefree_iff_prime_squarefree.mp hs p (hw p ph).1
        (by rw [← pow_two]; exact hdiv p ph)
    rwa [hempty, card_empty]
  exact ⟨frequent_run_of_few hd ha (h _ (by decide)) K B,
    frequent_grid_of_few hd ha (h _ (by decide)) K B⟩

theorem check2 (a K B N : ℕ) (ha : Odd a) :
    ∃ t, N ≤ t ∧ Odd (a+10^4143*t) ∧ powerGrid (a+10^4143*t) K B :=
  frequently_atTop.mp (frequent_grid_of_step
    (pow_pos (by decide : 0 < (10 : ℕ)) 4143) ha le_rfl K B) N

theorem check3 (a d N B : ℕ) (ha : Odd a) (hd : 0 < d) (hb : d ≤ 10^2423) :
    ∃ t k i : ℕ, N ≤ t ∧ B < i ∧ Squarefree k ∧ a+d*t = k+2^i := by
  obtain ⟨t,ht,_,b,L,hb',_,hh⟩ :=
    frequently_atTop.mp (frequent_run_of_step hd ha hb 1 B) N
  obtain ⟨k,hk,he⟩ := hh 0 (by decide)
  exact ⟨t,k,b,ht,hb',hk,by simpa using he⟩

end Checks.BlockProgressions

namespace Checks.Gaps

open Erdos11 Finset

private theorem exact_order {p n : ℕ} (hn : 0 < n) (h : 2 ^ n ≡ 1 [MOD p ^ 2])
    (h' : ∀ q ∈ n.primeFactors, ¬ 2 ^ (n / q) ≡ 1 [MOD p ^ 2]) :
    squareOrder p = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    exact h
  intro q hq hd he
  apply h' q (Nat.mem_primeFactors.mpr ⟨hq, hd, hn.ne'⟩)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact he

private theorem ord3 : squareOrder 3 = 6 := by
  apply exact_order (by decide) <;> decide +kernel

private theorem ord5 : squareOrder 5 = 20 := by
  apply exact_order (by decide) <;> decide +kernel

private theorem primes35 : OddPrimes {3, 5} := by
  simp only [OddPrimes, forall_mem_insert, mem_singleton, forall_eq]
  decide

private theorem gap35 (c : ℕ → ℕ) :
    gap {3, 5} c =
      (↑((range 60).filter fun j => ¬ j ≡ c 3 [MOD 6] ∧ ¬ j ≡ c 5 [MOD 20]).card : ℚ) / 60 := by
  have hL : coverPeriod {3, 5} = 60 := by
    change ({3, 5} : Finset ℕ).lcm squareOrder = _
    rw [lcm_insert, lcm_singleton, ord3, ord5]
    decide
  have hm : missed {3, 5} c =
      ((range 60).filter fun j => ¬ j ≡ c 3 [MOD 6] ∧ ¬ j ≡ c 5 [MOD 20]) := by
    ext j
    rw [missed_criterion, mem_filter, mem_range, hL]
    simp only [forall_mem_insert, mem_singleton, forall_eq, ord3, ord5]
  rw [gap, hm, hL, Nat.cast_ofNat]

theorem check1 (c : ℕ → ℕ) : gap ∅ c = 1 := by
  simp [gap, missed, coverPeriod]

theorem check2 : gap {2} (fun _ => 0) = 0 ∧ ¬ ExponentCover {2} (fun _ => 0) := by
  have hz : squareOrder 2 = 0 := by
    apply orderOf_eq_zero_iff'.mpr
    intro n hn he
    have h : 2 ^ n ≡ 1 [MOD 2 ^ 2] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact he
    have h' : 2 ^ n ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 hn.ne')
    exact (by decide : ¬ 0 ≡ 1 [MOD 2]) (h'.symm.trans (h.of_dvd (by decide)))
  have hL : coverPeriod {2} = 0 := by
    change ({2} : Finset ℕ).lcm squareOrder = _
    simp [hz]
  refine ⟨by simp [gap, hL], ?_⟩
  intro hc
  obtain ⟨p,hp,hj⟩ := hc 1
  obtain rfl := mem_singleton.mp hp
  change 1 ≡ 0 [MOD squareOrder 2] at hj
  rw [hz] at hj
  exact (by decide : ¬ 1 ≡ 0 [MOD 0]) hj

theorem check3 (c : ℕ → ℕ) (h : c 3 = 12) : 0 ∉ missed {3, 5} c := by
  exact fun hm => (missed_criterion.mp hm).2 3 (by simp) (by rw [h, ord3]; decide)

theorem check4 : (∃ c, gap {3, 5} c ≤ 19 / 24) ∧ (19 : ℚ) / 24 < gap {3, 5} (fun _ => 0) := by
  constructor
  · obtain ⟨c,h⟩ := greedy_gap primes35
    refine ⟨c, h.trans ?_⟩
    rw [prod_insert (by decide : 3 ∉ ({5} : Finset ℕ)), prod_singleton, ord3, ord5]
    norm_num
  · rw [gap35]
    decide +kernel

private theorem disjoint_hits : gap {3, 5} (fun p => if p = 3 then 12 else 21) = 47 / 60 := by
  rw [gap35]
  decide +kernel

theorem check5 {d : ℚ} (h : GapFloor d) : d ≤ 47 / 60 := by
  rw [← disjoint_hits]
  exact h _ primes35 _ (by rw [disjoint_hits]; norm_num)

theorem check6 : ∀ c, (5 : ℚ) / 6 ≤ gap {3, 5} c + 1 / 20 := by
  intro c
  have h := gap_drop_le (A := {3}) (by simp) primes35 c
  have m := missing_weight {3} c (by simp only [OddPrimes, mem_singleton, forall_eq]; decide)
  rw [show ({3, 5} : Finset ℕ) \ {3} = {5} by decide, sum_singleton, ord5] at h
  rw [sum_singleton, ord3] at m
  norm_num at h m ⊢
  linarith

theorem check7 {ε : ℚ} (h : OrderTail 2 ε) : 13 / 60 ≤ ε := by
  have h' := h {3, 5} primes35 (by simp)
  rw [sum_insert (by decide : 3 ∉ ({5} : Finset ℕ)), sum_singleton, ord3, ord5] at h'
  exact le_trans (by norm_num) h'

theorem check8 {ε : ℚ} (h : OrderTail 3 ε) : 1 / 20 ≤ ε := by
  have h' := h {5} (by simp only [OddPrimes, mem_singleton, forall_eq]; decide) (by simp)
  rw [sum_singleton, ord5, Nat.cast_ofNat] at h'
  exact h'

theorem check9 {N : ℕ} {ε : ℚ} (h : OrderTail N ε) : 0 ≤ ε := by
  simpa using h ∅ (by simp [OddPrimes]) (by simp)

theorem check10 {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ) :
    0 < gap P c ↔ ∃ j : ℕ, ∀ p ∈ P, ¬ 2 ^ j ≡ 2 ^ c p [MOD p ^ 2] := by
  rw [gap_pos_iff_not_cover hp, ExponentCover]
  push Not
  exact exists_congr fun j => forall_congr' fun p => forall_congr' fun ph =>
    not_congr (pow_two_modEq_iff (hp p ph).1 (hp p ph).2 j (c p)).symm

end Checks.Gaps

namespace Checks.OrderTails

open Erdos11 Finset

theorem check1 (h : ¬Summable orderReciprocal) (N : ℕ) :
    ∃ p, N < p ∧ Wieferich p := by
  obtain ⟨P,b,hP,_,_,hlt⟩ := divergent_iff_dense_tails.mp h ∅
    (by simp [OddPrimes]) (fun _ => 0) N 0 1 le_rfl zero_lt_one
    (by norm_num [gap, missed, coverPeriod])
  have hn : P.Nonempty := by
    by_contra! he
    norm_num [he, gap, missed, coverPeriod] at hlt
  obtain ⟨p,hp⟩ := hn
  exact ⟨p,(hP p hp).1,(hP p hp).2.2⟩

theorem check2 : orderReciprocal 0 = 0 ∧ orderReciprocal 1 = 0 ∧ orderReciprocal 2 = 0 ∧
    orderReciprocal 9 = 0 := by
  have ht : ¬ Odd (2 : ℕ) := by rw [Nat.odd_iff]; decide
  have hn : ¬ Nat.Prime 9 := by decide
  simp [orderReciprocal, ht, hn, show ¬ Nat.Prime 1 by decide]

theorem check3 (N : ℕ) {d : ℚ} (h : d < 0) : ¬ OrderTail N d := by
  intro ht
  have he := ht ∅ (by simp [OddPrimes]) (by simp)
  simp at he
  exact h.not_ge he

theorem check4 (d : ℚ) (h : 1 < d) : ¬ GapFloor d := by
  intro ht
  have he := ht ∅ (by simp [OddPrimes]) id (by norm_num [gap, missed, coverPeriod])
  norm_num [gap, missed, coverPeriod] at he
  exact h.not_ge he

theorem check5 (A : Finset ℕ) (ha : OddPrimes A) (c : ℕ → ℕ) (hg : 0 < gap A c)
    (N : ℕ) (h : ¬Summable orderReciprocal) :
    ∃ (P : Finset ℕ) (b : ℕ → ℕ), P.Nonempty ∧
      (∀ p ∈ P, N < p ∧ p ∉ A ∧ Wieferich p) ∧
      (∀ q ∈ A, b q = c q) ∧ gap A c / 2 < gap (A ∪ P) b ∧ gap (A ∪ P) b < gap A c := by
  obtain ⟨P,b,hP,he,h₁,h₂⟩ := divergent_iff_dense_tails.mp h A ha c N (gap A c / 2)
    (gap A c) (by linarith) (by linarith) le_rfl
  refine ⟨P,b,?_,hP,he,h₁,h₂⟩
  by_contra! h0
  have hm : missed A b = missed A c := by
    ext j
    rw [missed_criterion,missed_criterion]
    exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => by rw [he p hp]
  simp [h0, gap, hm] at h₂

theorem check6 (h : ¬Summable orderReciprocal) :
    ¬ ∃ N : ℕ, ∃ d ε : ℚ, 0 < ε ∧ ε < d ∧ SmallGapFloor N d ∧ OrderTail N ε := by
  intro ht
  obtain ⟨d,hd,hg⟩ := uniform_positive_gap_iff.mpr ht
  exact h (hg.summable hd)

theorem check7 (h : ¬Summable orderReciprocal) :
    ¬ ∃ N : ℕ, ∃ d ε : ℚ, 0 < ε ∧ ε < d ∧
      (∀ P, OddPrimes P → (∀ p ∈ P, p ≤ N) → ∀ c, d ≤ gap P c) ∧ OrderTail N ε := by
  intro ht
  obtain ⟨d,hd,hg⟩ := uniform_gap_iff.mpr ht
  exact h ((show GapFloor d from fun P hp c _ => hg P hp c).summable hd)

theorem check8 (h : Summable orderReciprocal) (ε : ℚ) (he : 0 < ε) :
    ∃ N, ∀ P : Finset ℕ, OddPrimes P → (∀ p ∈ P, N < p) → ∀ c, 1 - ε ≤ gap P c := by
  obtain ⟨_,_,hm⟩ := order_tail_iff_summable.mpr h
  obtain ⟨N,hN⟩ := hm.cauchy he
  exact ⟨N,fun P hp hP c => (sub_le_sub_left (hN P hp hP) 1).trans (missing_weight P c hp)⟩

theorem check9 (h : ¬ Summable orderReciprocal) (c : ℕ → ℕ) (N : ℕ) :
    ∃ (P : Finset ℕ) (b : ℕ → ℕ), (∀ p ∈ P, N < p ∧ p ≠ 3 ∧ Wieferich p) ∧
      b 3 = c 3 ∧ 1 / 2 < gap ({3} ∪ P) b ∧ gap ({3} ∪ P) b < 2 / 3 := by
  have ha : OddPrimes {3} := by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    exact ⟨by decide, ⟨1,rfl⟩⟩
  have hw : ¬Wieferich 3 := fun w => (by decide : ¬ 2^(3-1) ≡ 1 [MOD 3^2]) w.2.2
  have hg := gap_lower ha c
  simp [wieferichMass, filter_singleton, hw] at hg
  obtain ⟨P,b,hP,he,hl,hu⟩ := divergent_iff_dense_tails.mp h _ ha c N (1/2) (2/3)
    (by norm_num) (by norm_num) (by linarith)
  exact ⟨P,b,by simpa using hP,he 3 (mem_singleton_self _),hl,hu⟩

end Checks.OrderTails

namespace Checks.Dyadic

open Erdos11 Finset Filter

theorem exactDyadicException (k : ℕ) (hk : 3 ≤ k) (P : Finset ℕ) (hp : OddPrimes P)
    (ht : ∀ p ∈ P, squareOrder p ≤ 2^k) (A : Finset ℕ) (ha : A ⊆ P) (c : ℕ → ℕ)
    (hm : (32:ℝ)*k*(gap A c:ℝ) ≤ Real.exp (∑ p ∈ P \ A, 1/(squareOrder p:ℝ))) :
    ∃ n : ℕ, 2^(2^(3*k)) < n ∧ n < 2^(2^(3*k)+1) ∧ Odd n ∧
      ∀ x j : ℕ, Squarefree x → n ≠ x + 2^j := by
  obtain ⟨B,b,hB,hcover,hw⟩ := cheap_run_of_gap_mass hk P hp ht A ha c hm
  obtain ⟨n,hl,_,h⟩ := exceptions_of_run (r := 1) hB hcover le_rfl (by simpa)
  obtain ⟨hu,ho,hn⟩ := h 0 (by decide)
  rw [mul_zero, add_zero] at hu ho hn
  exact ⟨n,hl,hu,ho,fun x j hx he => hn ⟨x,j,hx,he⟩⟩

theorem excludeAllFiniteCovers (h : erdos_11) (P : Finset ℕ) (hp : OddPrimes P)
    (c : ℕ → ℕ) : ¬ExponentCover P c := by
  obtain ⟨k,hk,hk'⟩ := ((gap_of_erdos_11 h).and (eventually_ge_atTop (P.sup squareOrder))).exists
  have hm := hk P hp (fun p ph => (le_sup (f := squareOrder) ph).trans
    (hk'.trans Nat.lt_two_pow_self.le)) c
  intro hc
  rw [gap_eq_zero_of_cover hc] at hm
  norm_num at hm

theorem check1 (h : erdos_11) :
    ∃ B : ℕ, ∀ T : ℕ, B < T → ∀ P : Finset ℕ, OddPrimes P →
      (∀ p ∈ P, squareOrder p ≤ T) → ∀ c, 0 < gap P c → 1/(T:ℚ) < gap P c :=
  threshold_of_erdos_11 h

theorem check2 : ∃ p : ℕ, p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) = 163 :=
  primitive_two (by decide) (by decide)

theorem check3 : (2:ℕ)^2 ∣ ∑ i ∈ range 2, 3^i := by
  norm_num [sum_range_succ]

theorem check4 : ¬(3:ℕ)^2 ∣ ∑ i ∈ range 3, 1^i :=
  geometric_square Nat.prime_three (by decide) (by decide) le_rfl

end Checks.Dyadic

namespace Checks.Cyclotomic

open Erdos11 Finset Filter Polynomial

theorem check1 : Real.log (Real.log (1+1:ℝ)) - 1 ≤ 0 := by
  simpa using prime_reciprocal_lower (N:=1) le_rfl

theorem check2 : (freeOrders 0).card = 0 := by simp [freeOrders]

theorem check3 : ∃ p : ℕ, p.Prime ∧ Odd p ∧ orderOf (2:ZMod p) = 10 :=
  primitive_two (by decide) (by decide)

theorem squarefreeButSupported : Squarefree (cycloTwo 6) ∧ ¬freeOrder 6 := by
  have ho : Odd 3 := by decide
  have hd : orderOf (2 : ZMod 3) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (prime_order_dvd Nat.prime_three ho) with h|h
    · have hv := (order_dvd_mersenne 3 1).mp (dvd_of_eq h)
      norm_num at hv
    exact h
  have hu := ordinary_order_dvd Nat.prime_three ho (by unfold Wieferich; decide)
  rw [hd] at hu
  have he : squareOrder 3 = 6 := Nat.dvd_antisymm (squareOrder_dvd Nat.prime_three ho) hu
  have h6 : cycloTwo 6 = 3 := by
    norm_num [cycloTwo,cyclotomic_six]
  rw [h6]
  exact ⟨Nat.prime_three.squarefree,fun hf => hf 3 Nat.prime_three ho he⟩

theorem unboundedOddOrders (h : ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ k j : ℕ, Squarefree k ∧ n = k + 2^j) (N : ℕ) :
    ∃ p q r : ℕ, p.Prime ∧ Odd p ∧ ¬ (2^(p-1) ≡ 1 [MOD p^2]) ∧
      q.Prime ∧ r.Prime ∧ N < q ∧ q < r ∧ r < p ∧ orderOf (2:ZMod p) = q*r ∧ Squarefree (cycloTwo (q*r)) := by
  obtain ⟨p,q,r,hp,ho,hw,hq,hr,h1,h2,h3,he,hs⟩ := unbounded_ordinary_semiprime h N
  exact ⟨p,q,r,hp,ho,fun he => hw ⟨hp,ho,he⟩,hq,hr,h1,h2,h3,he,hs⟩

theorem nonCoprimeProgression (h : erdos_11) (N : ℕ) :
    ∃ p j : ℕ, N < j ∧ N < p ∧ p.Prime ∧ Odd p ∧ ¬Wieferich p ∧
      orderOf (2:ZMod p) = 6*j ∧ Squarefree (cycloTwo (6*j)) := by
  obtain ⟨p,j,hj,hp,ho,hw,he,hs⟩ := progression_ordinary h (m:=6) (by decide) 0 N
  rw [zero_add] at he hs
  have hd := prime_order_dvd hp ho
  rw [he] at hd
  have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  exact ⟨p,j,hj,by omega,hp,ho,hw,he,hs⟩

theorem supplyContrapositive (hs : ∀ᶠ k : ℕ in atTop,
    32*k*((freeOrders (2^k)).card+1) ≤ 2^k+1) : ¬erdos_11 := by
  intro h
  obtain ⟨k,hk,hb⟩ := (hs.and (order_supply_of_erdos_11 h)).exists
  exact hk.not_gt hb

theorem cycloContrapositive (hs : ∃ᶠ k : ℕ in atTop,
    32*k*((squarefreeCyclo (2^k)).card+1) ≤ 2^k+1) : ¬erdos_11 := by
  intro h
  exact hs ((cyclo_supply_of_erdos_11 h).mono fun _ hk => hk.1.not_ge)

end Checks.Cyclotomic

namespace Checks.Six

open Erdos11

theorem no_primitive_six (p : ℕ) (hp : Nat.Prime p) : orderOf (2 : ZMod p) ≠ 2*3 := by
  intro h
  have hd : p ∣ 2^(2*3)-1 := (order_dvd_mersenne p (2*3)).mp (dvd_of_eq h)
  rw [show (2:ℕ)^(2*3)-1 = 3^2*7 by decide] at hd
  rcases hp.dvd_mul.mp hd with h1|h1
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (hp.dvd_of_dvd_pow h1)
    subst p
    have hh := (order_dvd_mersenne 3 2).mpr (by decide)
    rw [h] at hh
    exact (by decide : ¬(2:ℕ)*3 ∣ 2) hh
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h1
  subst p
  have hh := (order_dvd_mersenne 7 3).mpr (by decide)
  rw [h] at hh
  exact (by decide : ¬(2:ℕ)*3 ∣ 3) hh

end Checks.Six

namespace Checks.Supply

open Erdos11 Finset Filter Polynomial

theorem arbitrarily_many (h : ∀ᶠ n : ℕ in atTop,
    Odd n → ∃ m i : ℕ, Squarefree m ∧ n = m+2^i) (N : ℕ) :
    ∃ S D : Finset ℕ, N < S.card ∧ N < D.card ∧
    (∀ p ∈ S, p.Prime ∧ Odd p ∧ ¬(2^(p-1) ≡ 1 [MOD p^2])) ∧
    (∀ d ∈ D, 1 ≤ d ∧ Squarefree ((cyclotomic d ℤ).eval 2).natAbs) := by
  classical
  obtain ⟨k,⟨hs,ho⟩,hk⟩ := ((cyclo_supply_of_erdos_11 h).and
    (eventually_ge_atTop (32*(N+2)))).exists
  have hp (d : ℕ) (hd : 5 ≤ d) : d^2 ≤ (2:ℕ)^d := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ d h ih => rw [pow_succ (2:ℕ)]; nlinarith
  have he : 32*k*(N+2) ≤ 2^k := by
    rw [mul_comm 32 k,mul_assoc]
    exact (Nat.mul_le_mul_left k hk).trans (by rw [← pow_two]; exact hp k (by omega))
  have hu := Nat.lt_of_mul_lt_mul_left (show 32*k*(N+2) < 32*k*((ordinaryPrimes (2^k)).card+2) by omega)
  have hv := Nat.lt_of_mul_lt_mul_left (show 32*k*(N+2) < 32*k*((squarefreeCyclo (2^k)).card+1) by omega)
  refine ⟨ordinaryPrimes (2^k),squarefreeCyclo (2^k),by omega,by omega,?_,?_⟩
  · intro p hp
    obtain ⟨_,hp,ho,hw,_⟩ := mem_filter.mp hp
    exact ⟨hp,ho,fun h => hw ⟨hp,ho,h⟩⟩
  intro d hd
  obtain ⟨hi,hs⟩ := mem_filter.mp hd
  exact ⟨(mem_Icc.mp hi).1,hs⟩

theorem failure_at_scale {k : ℕ} (hk : 3 ≤ k)
    (hl : 32*k*((ordinaryPrimes (2^k)).card+2) ≤ 2^k+1) :
    ∃ n : ℕ, 2^(2^(3*k)) < n ∧ n < 2^(2^(3*k)+1) ∧ Odd n ∧
      ∀ m i : ℕ, Squarefree m → n ≠ m+2^i := by
  obtain ⟨n,ha,hb,ho,hno⟩ :=
    (cyclo_supply_dichotomy hk).resolve_left (fun h => h.2.not_ge hl)
  exact ⟨n,ha,hb,ho,fun m i h he => hno ⟨m,i,h,he⟩⟩

end Checks.Supply

namespace Checks.Progressions

open Erdos11 Finset Filter

theorem ordinary_primes_one_mod (h : ∀ᶠ n : ℕ in atTop,
    Odd n → ∃ b i : ℕ, Squarefree b ∧ n = b+2^i) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≡ 1 [MOD m] ∧ ¬(2^(p-1) ≡ 1 [MOD p^2]) ∧
      m ∣ orderOf (2:ZMod p) := by
  obtain ⟨p,j,hj,hp,ho,hw,he,_⟩ := progression_ordinary h hm 0 N
  rw [zero_add] at he
  have hd := prime_order_dvd hp ho
  rw [he] at hd
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
  have hl := Nat.le_mul_of_pos_left j hm
  refine ⟨p,by omega,hp,?_,fun h => hw ⟨hp,ho,h⟩,he ▸ dvd_mul_right ..⟩
  exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr ((dvd_mul_right m j).trans hd)).symm

theorem exact_order_five_mod_twelve (h : erdos_11) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ ¬Wieferich p ∧ N < orderOf (2:ZMod p) ∧
      orderOf (2:ZMod p) % 12 = 5 ∧
      Squarefree ((Polynomial.cyclotomic (orderOf (2:ZMod p)) ℤ).eval 2).natAbs := by
  obtain ⟨p,j,hj,hp,ho,hw,he,hs⟩ := progression_ordinary h (m:=12) (by decide) 5 N
  refine ⟨p,hp,ho,hw,?_,?_,?_⟩
  · omega
  · omega
  rw [he]
  exact hs

end Checks.Progressions

namespace Checks.Mersenne

open Erdos11 Finset Filter

theorem ordinaryAt_iff_simple_factor {q : ℕ} (hq : q.Prime) :
    ordinaryAt q ↔ ∃ p : ℕ, p.Prime ∧ p ∣ 2^q-1 ∧ ¬p^2 ∣ 2^q-1 := by
  constructor
  · rintro ⟨p,hp,ho,hw,he⟩
    refine ⟨p,hp,(order_dvd_mersenne p q).mp (dvd_of_eq he),?_⟩
    have hqp := prime_order_dvd hp ho
    rw [he] at hqp
    intro hd
    have ht := ((order_dvd_mersenne (p^2) q).mpr hd).trans hqp
    exact hw ⟨hp,ho,((Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr
      ((order_dvd_mersenne (p^2) _).mp ht)).symm⟩
  rintro ⟨p,hp,hd,hs⟩
  have ho : Odd p := by
    apply hp.odd_of_ne_two
    rintro rfl
    have := dvd_pow_self 2 hq.ne_zero
    have := Nat.two_pow_pos q
    omega
  have ht := (order_dvd_mersenne p q).mpr hd
  have he := (Nat.dvd_prime hq).mp ht |>.resolve_left (fun he =>
    hp.not_dvd_one ((order_dvd_mersenne p 1).mp (dvd_of_eq he)))
  exact ⟨p,hp,ho,fun hw => hs ((order_dvd_mersenne (p^2) q).mp
    (dvd_of_eq ((wieferich_prime_order_eq hw).symm.trans he))),he⟩

open scoped Classical in
theorem ordinary_prime_weight_relative (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ M : ℕ,
      (∑ q ∈ exponentPrimes M k, 1/(q:ℝ)) - M - 2 - Real.log 32 <
      2 * ∑ q ∈ (exponentPrimes M k).filter ordinaryAt, 1/(q:ℝ) := by
  classical
  refine ((ordinary_prime_weight h).and ((missed_prime_weight h).and (eventually_ge_atTop 1))).mono ?_
  rintro k ⟨ha,hb,hk⟩ M
  have hu := hb ((exponentPrimes M k).filter (fun q => ¬ordinaryAt q)) (by
    intro q hq
    obtain ⟨hq,hno⟩ := mem_filter.mp hq
    obtain ⟨hi,hp⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact ⟨hp,(mem_Icc.mp hi).2,hno⟩)
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show k ≠ 0 by omega))] at hu
  have ht := sum_filter_add_sum_filter_not (exponentPrimes M k) ordinaryAt (fun q => (1:ℝ)/q)
  linarith [ha M]

end Checks.Mersenne

namespace Checks.Orders

set_option autoImplicit false
open Finset Filter Erdos11
open scoped Classical

theorem check1 : ordinaryBlock 1 1 ∧ ¬ordinaryCyclo 1 ∧ ¬ordinaryBlock 3 2 := by
  refine ⟨fun d hd _ hu => by omega, ?_, ?_⟩
  · rintro ⟨_,⟨p,hp,_,he⟩,_⟩
    exact hp.not_dvd_one ((order_dvd_mersenne p 1).mp (dvd_of_eq he))
  intro h
  obtain ⟨_,⟨p,hp,_,he⟩,_⟩ := h 6 (by decide) (by decide) le_rfl
  have hd : p ∣ (2^2-1)*(2^2-1)*(2^3-1) :=
    (order_dvd_mersenne p 6).mp (dvd_of_eq he)
  have hn (i : ℕ) (h : ¬6 ∣ i) (hd : p ∣ 2^i-1) : False :=
    h (he ▸ (order_dvd_mersenne p i).mpr hd)
  exact (hp.dvd_mul.mp hd).elim
    (fun h => (hp.dvd_mul.mp h).elim (hn 2 (by decide)) (hn 2 (by decide))) (hn 3 (by decide))

theorem check2 (h : erdos_11) :
    ∀ᶠ k : ℕ in atTop, ∀ m N : ℕ, 0 < m → m*N ≤ 2^k → (32*k)^m ≤ N+1 →
      ∃ i ∈ Icc 1 N, ordinaryBlock m i := by
  refine (ordinary_blocks h).mono ?_
  intro k hk m N hm hN ht
  have hb := hk m N hm hN
  by_contra! hn
  rw [filter_false_of_mem hn,card_empty,zero_add,mul_one] at hb
  exact hb.not_ge ht

theorem check3 (h : erdos_11) (m N : ℕ) (hm : 0 < m) :
    ∃ d : ℕ, N < d ∧ ∀ j : ℕ, j < m → ordinaryCyclo (d+j) := by
  obtain ⟨i,hi,hb⟩ := late_ordinary_block h hm (N+1)
  have := Nat.le_mul_of_pos_left (i-1) hm
  refine ⟨m*(i-1)+1, by omega, ?_⟩
  intro j hj
  have he : m*i = m*(i-1)+m := by rw [← mul_add_one,Nat.sub_add_cancel (by omega)]
  exact hb _ (by omega) (by omega) (by omega)

theorem check4 (H : ∀ n : ℕ, Odd n → 1 < n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l) :
    {p : ℕ | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite :=
  erdos_11.variants.granville_soundararajan H

theorem check5 : ordinaryCyclo (3*7) ∧ ¬freeOrder (3*7) ∧ ¬Squarefree ((2:ℕ)^(3*7)-1) := by
  have h3 := cycloTwo_prod (n:=3) (by decide)
  rw [show Nat.divisors 3 = insert 3 (Nat.divisors 1) by decide,prod_insert (by decide),
    cycloTwo_prod (by decide)] at h3
  have h21 := cycloTwo_prod (n:=21) (by decide)
  rw [show Nat.divisors 21 = insert 21 (insert 3 (Nat.divisors 7)) by decide,
    prod_insert (by decide),prod_insert (by decide),cycloTwo_prod (by decide),
    show cycloTwo 3 = 7 from Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1) h3] at h21
  refine ⟨(ordinaryCyclo_iff_squarefree (by decide) (by decide)).mpr ?_,?_,?_⟩
  · have he : cycloTwo (3*7) = 7*337 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 889) h21
    rw [he,Nat.squarefree_mul (by decide)]
    exact ⟨(by decide : Nat.Prime 7).squarefree,(by decide +kernel : Nat.Prime 337).squarefree⟩
  · intro h
    apply h 7 (by decide) (by decide)
    apply orderOf_eq_of_pow_and_pow_div_prime
    · decide +kernel
    intro p hp hd he
    have hn : ∀ r ∈ Nat.primeFactors 21, ¬7^2 ∣ 2^(21/r)-1 := by decide +kernel
    exact hn p (Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩)
      ((order_dvd_mersenne _ _).mp (orderOf_dvd_iff_pow_eq_one.mpr he))
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide) (by decide)

end Checks.Orders

namespace Checks.Mixed

open Erdos11

theorem check1 : ordinaryAt 364 ∧ ¬ordinaryCyclo 364 ∧ ¬freeOrder 364 := by
  have hw : Wieferich 1093 := by unfold Wieferich; decide +kernel
  have he := (wieferich_prime_order_eq hw).trans known_square_orders.1
  refine ⟨⟨4733,by norm_num,by decide,?_,?_⟩,
    fun h => h.2.2 1093 hw.1 hw.2.1 he hw,
    fun h => h 1093 hw.1 hw.2.1 known_square_orders.1⟩
  · intro h
    exact (by decide +kernel : ¬2^(4733-1) ≡ 1 [MOD 4733^2]) h.2.2
  apply orderOf_eq_of_pow_and_pow_div_prime
  · exact orderOf_dvd_iff_pow_eq_one.mp ((order_dvd_mersenne 4733 364).mpr (by decide +kernel))
  intro q hq hd hx
  have hn : ∀ r ∈ Nat.primeFactors 364, ¬4733 ∣ 2^(364/r)-1 := by decide +kernel
  exact hn q (Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩)
    ((order_dvd_mersenne _ _).mp (orderOf_dvd_iff_pow_eq_one.mpr hx))

end Checks.Mixed

namespace Checks.SquareSieve

open Erdos11 Erdos11.SquareSieve

theorem check1 : ∀ n : ℕ, Odd n → n < 10^7 → 1 < n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l :=
  erdos_11.variants.finite_bound1

theorem check2 (n : ℕ) (hn : Odd n) (hu : n < 10^7) (hl : 1 < n) :
    ∃ k l : ℕ, Squarefree k ∧ 1 ≤ l ∧ l ≤ 6 ∧ n = k + 2^l :=
  (six_iff hn hl (by omega)).mpr (by omega)

theorem check3 (j t : ℕ) (hj : j < 16) (ht : t < 32 ∨ 524256 ≤ t ∧ t < 524288) :
    ∃ k l : ℕ, Squarefree k ∧ 1 ≤ l ∧ l ≤ 6 ∧ 2*(j*524288+t)+3 = k + 2^l := by
  have ho : Odd (2*(j*524288+t)+3) := Nat.odd_iff.mpr (by omega)
  exact (six_iff ho (by omega) (by omega)).mpr (by omega)

theorem check4 : Squarefree (10329790 : ℕ) ∧ Squarefree (10329663 : ℕ) := by
  have ho : Odd (10329791 : ℕ) := ⟨5164895,rfl⟩
  have bad := mt (six_iff ho (by decide) (by decide)).mp (not_not.mpr rfl)
  obtain ⟨k,b,hk,hb,he⟩ := six ho (by decide) (by decide)
  obtain ⟨m,a,hm,ha,ha',hf⟩ := seven ho (by decide) (by decide)
  have eb : b = 0 := by
    by_contra h
    exact bad ⟨k,b,hk,by omega,hb,he⟩
  have ea : a = 7 := by
    by_contra h
    exact bad ⟨m,a,hm,ha,by omega,hf⟩
  subst b a
  rw [show k = 10329790 by omega] at hk
  rw [show m = 10329663 by omega] at hm
  exact ⟨hk,hm⟩

theorem check5 (N : ℕ) :
    (∀ n : ℕ, Odd n → 1 < n → n ≤ N →
      ∃ m b : ℕ, Squarefree m ∧ b ≤ 5 ∧ n = m + 2^b) ↔ N < 434977 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨m,b,hs,hb,he⟩ := h 434977 ⟨217488,rfl⟩ (by decide) hn
    exact six_sharp ⟨m,b,hs,by omega,he⟩
  intro h n ho hl hu
  obtain ⟨m,b,hs,_,hb,he⟩ := five ho hl (by omega)
  exact ⟨m,b,hs,hb,he⟩

theorem check6 (N : ℕ) :
    (∀ n : ℕ, Odd n → 1 < n → n ≤ N →
      ∃ m b : ℕ, Squarefree m ∧ 1 ≤ b ∧ b ≤ 6 ∧ n = m + 2^b) ↔ N < 10329791 := by
  constructor
  · intro h
    by_contra! hn
    have ho : Odd (10329791 : ℕ) := ⟨5164895,rfl⟩
    exact (six_iff ho (by decide) (by decide)).mp (h _ ho (by decide) hn) rfl
  intro h n ho hl hu
  exact (six_iff ho hl (by omega)).mpr (by omega)

theorem check7 : Squarefree (434913 : ℕ) ∧
    ¬∃ k b : ℕ, Squarefree k ∧ b < 6 ∧ 434977 = k + 2^b := by
  have bad : ∀ b : Fin 6, ¬Squarefree (434977-2^b.val : ℕ) := by decide +kernel
  have sharp : ¬∃ k b : ℕ, Squarefree k ∧ b < 6 ∧ 434977 = k + 2^b := by
    rintro ⟨k,b,hk,hb,he⟩
    apply bad ⟨b,hb⟩
    simpa only [he,Nat.add_sub_cancel]
  obtain ⟨k,b,hk,hb,he⟩ := six (n := 434977) ⟨217488,rfl⟩ (by decide) (by decide)
  have h : b = 6 := by
    by_contra h
    exact sharp ⟨k,b,hk,by omega,he⟩
  subst b
  rw [show k = 434913 by omega] at hk
  exact ⟨hk,sharp⟩

theorem check8 :
    ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 6 ∧ b < 24 ∧ 33554433 = k + 2^24 + 2^b := by
  obtain ⟨k,b,hk,hl,hu,he⟩ := (six_iff (n := 16777217) ⟨8388608,rfl⟩
    (by decide) (by decide)).mpr (by decide)
  exact ⟨k,b,hk,hl,hu,by omega,by omega⟩

theorem check9 (n : ℕ) (hn : Odd n) (lo : 16760835 ≤ n) (hi : n < 17179869184) :
    ∃ (k : ℕ) (S : Finset ℕ), Squarefree k ∧ S.card = 11 ∧
      (∀ j ∈ S, 1 ≤ j ∧ j < 34) ∧ (S.filter (fun i => i ≤ 13)).card = 1 ∧
      n = k + ∑ i ∈ S, 2^i :=
  prescribed_distinct (r := 10) short_range (by decide) hn (by omega) (by omega)

theorem check10 (n : ℕ) (ho : Odd n) (hu : n ≤ 33554433) :
    (∃ m a b : ℕ, Squarefree m ∧ 1 ≤ b ∧ b < a ∧ n = m + 2^a + 2^b) ↔ 7 ≤ n := by
  constructor
  · rintro ⟨m,a,b,hs,hb,ha,he⟩
    have hm := hs.ne_zero
    have hb' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
    have ha' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ a by omega)
    omega
  intro hl
  obtain ⟨m,b,hs,hb,_,ha,_,he⟩ := two_distinct ho hl hu
  exact ⟨m,_,b,hs,hb,ha,he⟩

theorem check11 : Two 3 ∧ Two 5 ∧ Two 33554433 :=
  ⟨two ⟨1,rfl⟩ (by decide) (by decide), two ⟨2,rfl⟩ (by decide) (by decide),
   two ⟨16777216,rfl⟩ (by decide) (by decide)⟩

theorem check12 (n : ℕ) (ho : Odd n) (hl : 257 ≤ n) (hu : n ≤ 259) :
    ∃ m a b : ℕ, Squarefree m ∧ 7 ≤ a ∧ a ≤ 8 ∧ 1 ≤ b ∧ b ≤ 7 ∧ b < a ∧
      n = m + 2^a + 2^b := by
  obtain ⟨m,b,hs,hb,hb',ha,_,he⟩ := two_distinct ho (by omega) (by omega)
  have h : 7 ≤ (n-2).log2 ∧ (n-2).log2 ≤ 8 := by
    rw [Nat.odd_iff] at ho
    rcases show n = 257 ∨ n = 259 by omega with rfl | rfl <;> decide
  exact ⟨m,_,b,hs,h.1,h.2,hb,hb',ha,he⟩

theorem check13 : ∃ m b : ℕ, Squarefree m ∧ 1 ≤ b ∧ b ≤ 7 ∧ 33554433 = m + 2^24 + 2^b := by
  obtain ⟨m,b,hs,hb,hb',_,_,he⟩ := two_distinct (n := 33554433) ⟨16777216,rfl⟩
    (by decide) (by decide)
  exact ⟨m,b,hs,hb,hb',he⟩

theorem check14 (n : ℕ) (hn : ¬4 ∣ n) (hl : 1 < n) (hu : n ≤ 16777218) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l :=
  not_four_dvd hn hl (.inl hu)

theorem check15 : One 2 ∧ One 16777218 ∧ One 33554434 :=
  ⟨not_four_dvd (by decide) (by decide) (.inl (by decide)),
   not_four_dvd (by decide) (by decide) (.inl (by decide)),
   not_four_dvd (by decide) (by decide) (.inr ⟨⟨16777217,rfl⟩,by decide⟩)⟩

theorem check16 : ∃ k b : ℕ, Squarefree k ∧ 8 ≤ b ∧ 20659582 = k + 2^b := by
  obtain ⟨k,b,hs,he⟩ := not_four_dvd (n := 20659582) (by decide) (by decide)
    (.inr ⟨⟨10329791,rfl⟩,by decide⟩)
  refine ⟨k,b,hs,?_,he⟩
  by_contra! h
  have bad : ∀ i : Fin 8, ¬Squarefree (20659582-2^i.val : ℕ) := by decide +kernel
  apply bad ⟨b,h⟩
  simpa only [he,Nat.add_sub_cancel]

theorem check17 (n : ℕ) (hn : Odd n) (hl : 7 ≤ n) (hu : n ≤ 33554433) :
    (let a := (n-2).log2
     ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 6 ∧ b < a ∧ n = k + 2^a + 2^b) ↔
      n ≠ 27107007 := by
  constructor
  · rintro ⟨k,b,hk,hb,hb',_,he⟩ rfl
    have ho : Odd (10329791 : ℕ) := ⟨5164895,rfl⟩
    change 27107007 = k + 2^24 + 2^b at he
    exact (six_iff ho (by decide) (by decide)).mp ⟨k,b,hk,hb,hb',by omega⟩ rfl
  intro h
  let a := (n-2).log2
  obtain ⟨m,b,hm,hb,_,hba,ha,he⟩ := two_distinct hn hl hu
  change b < a at hba
  change a ≤ 24 at ha
  by_cases hs : a ≤ 7
  · exact ⟨m,b,hm,hb,by omega,hba,he⟩
  have lo : 2^a ≤ n-2 := Nat.log2_self_le (by omega)
  have hi : n-2 < 2^(a+1) := Nat.lt_log2_self
  rw [pow_succ] at hi
  have ho : Odd (n-2^a) := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [Nat.odd_iff] at hn ⊢
    rw [hi,pow_succ] at lo ⊢
    omega
  have hx : n-2^a ≠ 10329791 := by
    by_cases heq : a = 24
    · rw [heq]
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a ≤ 23 by omega)
    omega
  have ht := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  obtain ⟨k,c,hk,hc,hc',he'⟩ := (six_iff ho (by omega) (by omega)).mpr hx
  exact ⟨k,c,hk,hc,hc',show c < a by omega,show n = k + 2^a + 2^c by omega⟩

theorem check18 (n : ℕ) (hn : Even n) (hd : ¬4 ∣ n) (hu : n ≤ 33554434) :
    (∃ k b : ℕ, Squarefree k ∧ b ≤ 7 ∧ n = k + 2^b) ↔ n ≠ 20659582 := by
  constructor
  · rintro ⟨k,b,hk,hb,he⟩ rfl
    have bad : ∀ i : Fin 8, ¬Squarefree (20659582-2^i.val : ℕ) := by decide +kernel
    apply bad ⟨b,by omega⟩
    simpa only [he,Nat.add_sub_cancel]
  intro h
  rw [Nat.even_iff] at hn
  have ho : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  by_cases hs : n = 2
  · exact ⟨1,0,squarefree_one,by decide,hs⟩
  obtain ⟨k,b,hk,hb,hb',he⟩ := (six_iff ho (by omega) (by omega)).mpr (by omega)
  have ok : Odd k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [pow_succ] at he
    rw [Nat.odd_iff] at ho ⊢
    omega
  exact ⟨2*k,b+1,(Nat.squarefree_mul ok.coprime_two_left).mpr ⟨Nat.squarefree_two,hk⟩,
    by omega,by rw [pow_succ]; omega⟩

end Checks.SquareSieve

namespace Checks.StrongPair

open Erdos11 Finset Filter

theorem check1 (S : Finset (ZMod (1093^2))) (r : ZMod (1093^2)) (hr : IsUnit r)
    (hs : ∀ x ∈ S, x^364 = 1 ∧ (r-x)^364 = 1) :
    S.card ≤ 113 := by
  have h := shifted_stepanov_bound (p := 1093) (t := 364) (A := 40) (B := 3)
    (D := 3) (M := 68) (H := 14) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hr S hs
  omega

theorem check2 {p t : ℕ} (hp : p.Prime) (ht : t ∣ p-1) (hl : 1000 ≤ t)
    (S : Finset (ZMod (p^2))) (r : ZMod (p^2)) (hr : IsUnit r)
    (hs : ∀ x ∈ S, x^t = 1 ∧ (r-x)^t = 1) : S.card*100 ≤ 29*t :=
  shifted_stepanov_scale hp ht (by decide : 0 < 10) hl hr S hs

theorem check3 (L r : ℕ) (hr : ¬ r ≡ 0 [MOD 1093^2]) :
    (pairValues L 1093 r).card ≤ 113 := by
  have hw : Wieferich 1093 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hb := pairValues_cost hw hr L
  rw [known_square_orders.1] at hb
  omega

theorem check4 {p r L : ℕ} (hw : Wieferich p) (hr : ¬ r ≡ 0 [MOD p^2])
    (hd : squareOrder p ∣ L) :
    (pairValues L p r).card*49 ≤ 20*squareOrder p ∧
    (pairHits L p r).card * (49*squareOrder p) ≤ 20*L^2 ∧
    ((pairHits L p r).card : ℚ) ≤ L^2*(1/1172 : ℚ) := by
  have ht : 7^3 ≤ squareOrder p := le_trans (by decide : 7^3 ≤ 364) (wieferich_order_lower hw)
  exact ⟨pairValues_stepanov hw hr (by decide) ht L,
    pairHits_stepanov hw hr hd (by decide) ht, pairHits_cost_1172 hw hr hd⟩

theorem check5 :
    (oddFree {3,9} 9).card = 6 ∧
    9 * (∏ k ∈ ({3,9} : Finset ℕ), (1 - 1/(k:ℚ))) ≤ ((oddFree {3,9} 9).card : ℚ) ∧
    9 * (14/15 - ∑ k ∈ ({3,9} : Finset ℕ), 2/(3*((k:ℚ)-1))) ≤
      ((oddFree {3,9} 9).card : ℚ) :=
  ⟨by decide +kernel, oddFree_product (by decide) (by decide),
    oddFree_linear (by decide) (by decide)⟩

theorem check6 :
    (halfRows {5,10,15} 60).card = 9 ∧
    ((halfRows {5,10,15} 60).card:ℚ) ≤
      60 * (halfAllowance 2 + ∑ k ∈ ({5,10,15} : Finset ℕ), halfWeight 2 k) :=
  ⟨by decide +kernel, halfRows_bound (by decide) (by decide) (by decide)⟩

theorem check7 {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ T ⊆ P, 602 ≤ T.card ∧ ∀ q ∈ T, Wieferich q ∧ 100000 < q := by
  obtain ⟨W,hs,hn,hw⟩ := pair_cover_overlap hp hc
  refine ⟨W \ {1093,3511},sdiff_subset.trans hs,?_,?_⟩
  · have := le_card_sdiff {1093,3511} W
    have hd : ({1093,3511}:Finset ℕ).card = 2 := by decide
    omega
  intro q hq
  obtain ⟨hq',he⟩ := mem_sdiff.mp hq
  simp only [mem_insert,mem_singleton,not_or] at he
  exact ⟨hw q hq',wieferich_gt (hw q hq') he.1 he.2⟩

theorem check8 {a d : ℕ} (hd : 0 < d) (ha : Odd a) (he : Even d)
    (h : d ≤ 10^6033) : ∃ᶠ t : ℕ in atTop, Two (a + d*t) := by
  refine frequently_atTop.mpr fun n => ?_
  have ho := ha.add_even (he.mul_right n)
  obtain ⟨t,ht⟩ := pair_exists_of_step_6033 hd ho h
  refine ⟨n+t, Nat.le_add_right .., ?_⟩
  rwa [Nat.mul_add,← add_assoc]

theorem check9 {a d : ℕ} (hd : 0 < d) (ha : Odd a) (he : d ≤ 10^6033)
    (h : ∀ t : ℕ, ¬ Two (a+d*t)) : False := he.not_gt (pair_step_gt_6033 hd ha h)

end Checks.StrongPair

namespace Checks.Step
open Erdos11 Filter Finset

theorem grids (a d K B : ℕ) (hd : 1 ≤ d) (ha : Odd a) (hu : d ≤ 10^6033)
    (N : ℕ) : ∃ t ≥ N, Odd (a+d*t) ∧ powerGrid (a+d*t) K B :=
  frequently_atTop.mp (frequent_grid_of_step_6033 hd ha hu K B) N

theorem explicit_cover (P : Finset ℕ) (r : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hf : ∀ i j : ℕ, ∃ p ∈ P, (2^i + 2^j) % (p*p) = r p % (p*p)) :
    ∃ W : Finset ℕ, W ⊆ P ∧ 604 ≤ W.card ∧
      ∀ q ∈ W, q.Prime ∧ Odd q ∧ 2 ^ (q-1) % (q*q) = 1 % (q*q) := by
  have hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r := by
    rintro ⟨i,j⟩
    simpa only [Nat.ModEq, pow_two] using hf i j
  obtain ⟨W, hw, hc', hm⟩ := pair_cover_overlap hp hc
  refine ⟨W, hw, hc', ?_⟩
  intro q hq
  simpa only [Wieferich, Nat.ModEq, pow_two] using hm q hq

theorem clipped_equation : 1/16 + (603:ℚ)/1172 + 223/2500 + 333/1000 < 1 ∧
    1 ≤ 1/16 + (604:ℚ)/1172 + 223/2500 + 333/1000 := by decide +kernel

theorem scale_nonempty :
    ({1} : Finset (ZMod (3^2))).card * 1^2 ≤ (3*1-1)*1 := by
  exact shifted_stepanov_scale (p := 3) (t := 1) (h := 1) (r := 2)
    (by decide) (by decide) (by decide) (by decide)
    (by
      have h := (ZMod.isUnit_iff_coprime 2 (3^2)).mpr (by decide)
      rw [Nat.cast_ofNat] at h
      exact h) {1} (by decide +kernel)

theorem small_empty_bound :
    (∅ : Finset (ZMod (2^2))).card * 2 ≤ (4-1)*1 + ((1-1)*1+(1-1)) + (1-1)*2 := by
  exact shifted_stepanov_bound (p := 2) (t := 1) (M := 2) (H := 4) (A := 1) (B := 1)
    (D := 1) (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) isUnit_one ∅ (by simp)

theorem sieve_one : (oddFree {1} 1).card = 0 ∧
    (1:ℚ) * (∏ k ∈ ({1} : Finset ℕ), (1 - 1/(k:ℚ))) ≤ (oddFree {1} 1).card :=
  ⟨by decide +kernel, oddFree_product (L:=1) (by decide) (by decide)⟩

theorem no_conditions :
    (oddFree ∅ 5).card = 5 ∧ (halfRows ∅ 5).card = 0 ∧ halfAllowance 4 = 1/16 :=
  by decide +kernel

theorem parity_overlap :
    (halfRows {3,6,9} 36).card = 9 ∧
    ((halfRows {3,6,9} 36).card:ℚ) ≤ 36 * (halfAllowance 1 +
      ∑ k ∈ ({3,6,9}:Finset ℕ), halfWeight 1 k) :=
  ⟨by decide +kernel, halfRows_bound (L:=36) (by decide) (by decide) (by decide)⟩

theorem vacuous_period : ((pairHits 0 1093 1093).card:ℚ) ≤ (0:ℚ)^2 * (1/1172) := by
  exact pairHits_cost_1172 (L := 0) (p := 1093) (r := 1093)
    ⟨by decide +kernel, by decide, by decide +kernel⟩ (by decide +kernel) (dvd_zero _)

theorem zero_special : (182,0) ∈ pairHits 364 1093 0 := by
  rw [pairHits, mem_filter, mem_product, mem_range, mem_range]
  exact ⟨⟨by decide, by decide⟩, by decide +kernel⟩

end Checks.Step

namespace Checks.Diagonals
open Finset Filter Erdos11 Erdos11.Diagonal
open scoped Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 450000

theorem small_order {p n : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (he : p^2 ∣ 2^n-1)
    (hl : ∀ i : Fin n, i.val = 0 ∨ ¬ p^2 ∣ 2^i.val-1) (hn : 0 < n) :
    squareOrder p = n := by
  have h := (order_dvd_mersenne (p^2) n).mpr he
  apply le_antisymm (Nat.le_of_dvd hn h)
  by_contra! hh
  exact (hl ⟨_,hh⟩).elim (squareOrder_pos hp ho).ne'
    (fun e => e ((order_dvd_mersenne _ _).mp (dvd_refl _)))

theorem six : squareOrder 3 = 6 := by
  apply small_order <;> decide +kernel

theorem exceptional_period : squareOrder 17 = 136 := by
  apply small_order <;> decide +kernel

theorem exact_losses :
    (List.range 8).map loss = [0, 1/8, 1/16, 1/6, 1/32, 3/20, 5/48, 1/7] := by
  decide +kernel

theorem exact_threshold :
    (8 * (667/1000 : ℚ) - ((List.range 8).map loss).sum) * 364 = 4972487/3000 ∧
    (1657 : ℚ) < 4972487/3000 ∧ (4972487/3000 : ℚ) < 1658 := by
  decide +kernel

theorem exact_charges :
    charge 17 0 = 0 ∧ charge 17 1 = 1/8 ∧ charge 17 7 = 1/8 ∧
    charge 257 2 = 1/16 ∧ charge 257 6 = 1/16 ∧ charge 673 6 = 1/48 ∧
    charge 15790321 7 = 1/56 ∧ charge 17 8 = 0 := by
  decide +kernel

theorem zero_period (r : ℕ) :
    (↑(hits 0 17 r 1).card : ℚ) ≤ 0 * (weight 17 r 1 + charge 17 1) := by
  simpa only [Nat.cast_zero] using
    (hits_bound (L := 0) (p := 17) (i := 1) (by decide) (by decide) (by decide) (dvd_zero _) r)

theorem repeated_exception :
    (hits 136 17 17 1).card = 17 ∧
    (hits 136 17 (17 + 289) 1).card = 17 ∧
    hits 136 17 0 1 = ∅ ∧ hits 136 17 1 1 = ∅ := by
  decide +kernel

theorem exceptional_need_charge :
    136 * weight 17 17 1 < (↑(hits 136 17 17 1).card : ℚ) := by
  rw [repeated_exception.1, weight, exceptional_period]
  split <;> norm_num

theorem need_whole_period :
    ¬ squareOrder 3 ∣ 1 ∧
    (1 : ℚ) * (weight 3 2 0 + charge 3 0) < ↑(hits 1 3 2 0).card := by
  rw [six, weight, six, show (hits 1 3 2 0).card = 1 by decide +kernel,
    show charge 3 0 = 0 by decide +kernel]
  split <;> norm_num

theorem ordinary_tight :
    (↑(hits 12 3 2 0).card : ℚ) = 12 * (weight 3 2 0 + charge 3 0) := by
  have ht : 0 ∈ tags 3 2 := mem_filter.mpr ⟨by decide, Nat.ModEq.refl _⟩
  rw [weight, ite_eq_left ht, six, show charge 3 0 = 0 by decide +kernel,
    show (hits 12 3 2 0).card = 2 by decide +kernel]
  norm_num

theorem w1 : Wieferich 1093 := ⟨by norm_num, by decide, by decide +kernel⟩

theorem w2 : Wieferich 3511 := ⟨by norm_num, by decide, by decide +kernel⟩

theorem sharp_tag (i : ℕ) (hi : i < 8) :
    tags 1093 (c i) = {i} := by
  have h := tags_bound w1 (c i)
  rw [known_square_orders.1, show 364 / 364 = (1 : ℕ) by decide] at h
  have hm : i ∈ tags 1093 (c i) := mem_filter.mpr ⟨mem_range.mpr hi, Nat.ModEq.refl _⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simpa using h)).symm

theorem sharp_weight (i : ℕ) (hi : i < 8) :
    (∑ j ∈ range 8, weight 1093 (c i) j) = 1 / 364 := by
  simp [weight, sharp_tag i hi, known_square_orders.1, hi]

theorem second_bound (r : ℕ) : (tags 3511 r).card ≤ 4 := by
  simpa only [known_square_orders.2, show 1755 / 364 = (4 : ℕ) by decide] using tags_bound w2 r

theorem outside_range (p r : ℕ) : weight p r 8 = 0 := by
  simp [weight, tags]

theorem all_nonunits_mislead :
    1 ∈ tags 17 0 ∧ hits 136 17 0 1 = ∅ := by
  refine ⟨?_, repeated_exception.2.2.1⟩
  apply mem_filter.mpr
  rw [exceptional_period]
  decide +kernel

theorem no_small_cover {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p) (hsmall : (P.filter Wieferich).card ≤ 1657) :
    ∃ i j : ℕ, ∀ p ∈ P, ¬ 2^i + 2^j ≡ r p [MOD p^2] := by
  by_contra! h
  have hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r := fun ij => h ij.1 ij.2
  obtain ⟨W,sub,hw,he⟩ := pair_cover_diagonals hp hc
  have hs : W ⊆ P.filter Wieferich := fun p ph => mem_filter.mpr ⟨sub ph, he p ph⟩
  have := (hw.trans (card_le_card hs)).trans hsmall
  omega

theorem end_row_budget {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : ∀ i j : ℕ, ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2]) :
    3669/7000 < ∑ p ∈ P.filter Wieferich, weight p (r p) 7 := by
  have hcov : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r := fun ij => hc ij.1 ij.2
  exact (show (3669 / 7000 : ℚ) = 667 / 1000 - loss 7 by decide +kernel) ▸
    row_budget hp hcov (by decide : 7 < 8)

theorem endpoint (a : ℕ) (ha : Odd a) :
    ∃ t k l m : ℕ, Squarefree k ∧ a + 10^16573*t = k + 2^l + 2^m := by
  change ∃ t : ℕ, Two (a + 10^16573*t)
  by_contra! h
  exact (lt_irrefl _) (pair_step_gt_16573 (by positivity) ha h)

theorem odd_step_frequent (B : ℕ) : ∃ᶠ t : ℕ in atTop,
    Odd (1+1*t) ∧ ∃ k l m : ℕ, Squarefree k ∧ B < l ∧ l < m ∧ 1+1*t = k + 2^l + 2^m := by
  apply (frequent_grid_of_step_16573 (d := 1) (a := 1) (by decide) (by decide)
    (one_le_pow₀ (by decide)) 1 B).mono
  rintro t ⟨ho,a,b,L,ha,_,hab,grid⟩
  obtain ⟨k,hk,he⟩ := grid 0 (by decide) 0 (by decide)
  refine ⟨ho,k,a,b,hk,ha,by omega,?_⟩
  simpa only [zero_mul, add_zero, add_assoc] using he

theorem grid_endpoint (K B : ℕ) :
    ∃ᶠ t : ℕ in atTop, Odd (1+10^16573*t) ∧ powerGrid (1+10^16573*t) K B :=
  frequent_grid_of_step_16573 (by positivity) (by decide) le_rfl K B

end Checks.Diagonals

namespace Checks.Windows
open Finset Erdos11

theorem check1 {n L k : ℕ} (hn : Odd n) (hl : 2^L ≤ n) (hk : 5 ≤ k)
    {E : Finset ℕ} (he : E ⊆ Icc 1 L)
    (hd : ∀ i ∈ E, ∃ d : ℕ, d^2 ∣ n-2^i ∧ n-2^i ≤ 2^(6*k)*d^2) :
    k*E.card ≤ 6*2^(6*k)+3*k := by
  have hc := global_kernel_count hn hl (Nat.two_pow_pos k) he (by
    intro i hi
    obtain ⟨d,⟨m,hm⟩,hb⟩ := hd i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp (he hi)
    have hle := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h2).trans hl
    have := dvd_pow_self 2 (by omega : i ≠ 0)
    have ho := Nat.odd_iff.mp hn
    have hp : 0 < d^2*m := by omega
    rw [hm,mul_comm (d^2),mul_comm 6 k,pow_mul] at hb
    exact ⟨m,d,Nat.pos_of_mul_pos_left hp,
      Nat.le_of_mul_le_mul_right hb (Nat.pos_of_mul_pos_right hp),hm.trans (mul_comm ..)⟩)
  rw [mul_comm 6 k,pow_mul]
  have h := Nat.mul_le_mul_left k hc
  rw [mul_add,mul_left_comm k 6,mul_comm k 3] at h
  have := dyadic_square_cost hk
  omega

theorem check2 {n L k : ℕ} (hn : Odd n) (hl : 2^L ≤ n) (hk : 5 ≤ k) (hf : ¬One n)
    (F : Finset ℕ) (hs : k*F.card+6*2^(6*k)+3*k < k*L) :
    ∃ i ∈ Icc 1 L, i ∉ F ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧
      p^2 ∣ n-2^i ∧ 2^(6*k)*p^2 < n-2^i := by
  obtain ⟨G,hg,hc,hw⟩ := one_global_failure_cutoff hn hl hk hf
  have h : ¬ G ⊆ F := by
    intro h
    have := Nat.mul_le_mul_left k (card_le_card h)
    omega
  obtain ⟨i,hi,hnf⟩ := not_subset.mp h
  obtain ⟨⟨p,hp,ho,hd⟩,hb⟩ := hw i hi
  rw [mul_comm 6 k,pow_mul]
  exact ⟨i,hg hi,hnf,p,hp,ho,hd,hb p hd⟩

theorem check3 {n b k : ℕ} (hn : Odd n) (hl : (2^(b+1))^3+2^(b+1) ≤ n)
    (hk : 5 ≤ k) (hf : ¬Two n) (hs : 2^(6*k) < k*(b*(b-1)/2)) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ b ∧
      ∀ d : ℕ, d^2 ∣ n-(2^i+2^j) → 2^(6*k)*d^2 < n-(2^i+2^j) := by
  obtain ⟨G,hg,hc,hw⟩ := two_failure_log_cutoff hn hl hk hf
  have hp : 0 < G.card := by
    by_contra! h
    rw [show G.card = 0 by omega,mul_zero,zero_add] at hc
    omega
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨h,hlt⟩ := mem_filter.mp (hg hz)
  rw [mul_comm 6 k,pow_mul]
  exact ⟨z.1+1,z.2+1,by omega,by omega,mem_range.mp (mem_product.mp h).2,(hw z hz).2⟩

theorem check4 (x : ℕ) (hx : x%4 = 1) : 217*345*473*601 ≠ x^2 :=
  absolute_four_nonsquare (M:=128) (N:=216) (H:=384) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hx

theorem check5 (x : ℕ) (hx : x%4 = 1) : 513*641*769*1025 ≠ x^2 :=
  absolute_four_nonsquare (M:=128) (N:=512) (H:=512) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hx

theorem check6 (x : ℕ) (hx : x%4 = 1) : 513*769*897*1025 ≠ x^2 :=
  absolute_four_nonsquare (M:=128) (N:=512) (H:=512) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hx

theorem check7 : 1*9*25*49 = (105:ℕ)^2 ∧ 105%4 = 1 ∧
    1 ≡ 9 [MOD 8] ∧ 1 ≡ 25 [MOD 8] ∧ 1 ≡ 49 [MOD 8] ∧
    4*((1:ℤ)*49+9*25-2*105)-((1:ℤ)+49-9-25)^2 = 0 ∧
    ¬8*48^3 ≤ (1:ℕ)*8^3 := by decide

theorem check8 : 513*513*641*641 = (328833:ℕ)^2 ∧ 328833%4 = 1 ∧
    513 ≡ 641 [MOD 128] ∧ 8*128^3 ≤ (512:ℕ)*128^3 := by decide

theorem check9 : 961*1089 = (1023:ℕ)^2 ∧ 961 ≡ 1089 [MOD 128] ∧
    (1023:ℕ)%4 ≠ 961%4 ∧ 8*128^3 ≤ 961*128^3 := by decide

theorem check10 : ({961,1089} : Finset ℕ).card ≤ 6 := by
  have h := absolute_kernel_count (S:={961,1089}) (M:=128) (N:=961) (H:=128) (k:=4)
    (t:=1) (by decide) (by decide) (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> decide)
    (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> rw [Nat.odd_iff])
    (by intro x hx y hy; simp at hx hy; rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide)
    le_rfl (by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl
      · exact ⟨1,31,by decide⟩
      exact ⟨1,33,by decide⟩)
  exact h.trans (by decide)

theorem check11 {S : Finset ℕ} (hi : S ⊆ Icc 0 0) (ho : ∀ a ∈ S, Odd a) :
    S.card ≤ 6 := by
  have h := absolute_kernel_count (S:=S) (M:=8) (N:=0) (H:=0) (k:=0)
    (t:=1) (by decide) (by decide) hi ho
    (by
      intro a ha b hb
      have h1 := mem_Icc.mp (hi ha)
      have h2 := mem_Icc.mp (hi hb)
      exact congrArg (fun z : ℕ => z%8) (show a = b by omega))
    le_rfl (by
      intro a ha
      have h1 := mem_Icc.mp (hi ha)
      exact ⟨1,0,by omega,by decide,by simp; omega⟩)
  exact h.trans (by decide)

theorem check12 : (0,2) ∈ pairIndices 3 ∧ (2,0) ∉ pairIndices 3 ∧ (2,2) ∉ pairIndices 3 ∧
    pairShift (0,2) = 10 ∧ dyadicSum (0,2) = 5 ∧ dyadicSum (0,3) = 9 ∧
    9-dyadicSum (0,2) = 2^2 ∧ 2^3 ≤ (9:ℕ) ∧ 9-pairShift (0,2) = 0 ∧
    (0:ℕ)^2 ∣ 9-pairShift (0,2) ∧ (1:ℕ)^2 ∣ 9-pairShift (0,2) ∧
    ¬3^2*64*1^2 < 9-pairShift (0,2) := by decide

theorem check13 : (pairIndices 0).card = 0 ∧ (pairIndices 1).card = 0 ∧ (pairIndices 2).card = 1 := by
  rw [pairIndices_card,pairIndices_card,pairIndices_card]
  decide

theorem check14 : ({0} : Finset ℕ).card * ({0} : Finset ℕ).card ≤ 1^2*(0+1) := by
  apply signed_kernel_sieve (D:=1) (M:=1) (n:=2) (K:=0) (by decide) (by decide) (by decide)
  · intro r hr
    obtain rfl := mem_singleton.mp hr
    decide
  intro s hs
  obtain rfl := mem_singleton.mp hs
  exact ⟨0,0,0,by decide⟩

theorem check15 : ({5,7,9} : Finset ℕ).card * ({1,2} : Finset ℕ).card ≤ 2^2*(9+3) := by
  apply signed_kernel_sieve (D:=2) (M:=3) (n:=11) (K:=9) (by decide) (by decide) (by decide)
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl <;> decide
  intro s hs
  simp at hs
  rcases hs with rfl|rfl|rfl
  · exact ⟨1,2,1,by decide⟩
  · exact ⟨1,1,1,by decide⟩
  exact ⟨0,0,1,by decide⟩

theorem check16 : ({(2,2),(3,3)} : Finset (ℕ × ℕ)).card^5 ≤ 128^5*99^4 := by
  apply fixed_kernel_pair_sublinear (n:=17) (m:=1) (by rw [Nat.odd_iff])
  intro z hz
  simp at hz
  rcases hz with rfl|rfl
  · exact ⟨by decide,by decide,by decide,3,by decide⟩
  exact ⟨by decide,by decide,by decide,1,by decide⟩

theorem check17 {n L : ℕ} (ho : Odd n) (hn : 2^L ≤ n) (hscale : 2^(2^((8+3)*8+4)) ≤ L) (hno : ¬Two n) :
    ∃ G ⊆ pairIndices L, L*(L-1)/2*64 ≤ G.card*64 + L^2 ∧
      ∀ z ∈ G, 1 ≤ z.1+1 ∧ z.1+1 < z.2+1 ∧ z.2+1 ≤ L ∧ pairShift z < n ∧
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-pairShift z ∧ L^2*64*p^2 < n-pairShift z := by
  obtain ⟨G,hG,hc,h⟩ := two_global_failure_cutoff (m:=8) (s:=8) (b:=6) ho hn
    (by decide) (by decide) hscale (by decide) hno
  clear hscale
  refine ⟨G,hG,hc,?_⟩
  intro z hz
  obtain ⟨⟨p,hp,hodd,hd⟩,hf⟩ := h z hz
  obtain ⟨h1,h2⟩ := mem_filter.mp (hG hz)
  have h3 := mem_range.mp (mem_product.mp h1).2
  have h4 := hf 1 (by simp)
  exact ⟨by omega,by omega,h3,by omega,p,hp,hodd,hd,hf p hd⟩

theorem check18 {n L : ℕ} (ho : Odd n) (hn : 2^L ≤ n) (hscale : 2^(2^((8+3)*8+4)) ≤ L) (hno : ¬One n) :
    ∃ G ⊆ Icc 1 L, L*64 ≤ G.card*64 + L ∧
      ∀ i ∈ G, 2^i < n ∧ ∀ d : ℕ, d^2 ∣ n-2^i → L*64*d^2 < n-2^i := by
  obtain ⟨G,hG,hc,h⟩ := amplified_one_failure_cutoff (m:=8) (s:=8) (b:=6) ho hn
    (by decide) (by decide) hscale (by decide) hno
  clear hscale
  refine ⟨G,hG,hc,?_⟩
  intro i hi
  have hf := (h i hi).2
  have h1 := hf 1 (by simp)
  exact ⟨by omega,hf⟩

theorem check19 :
    let S : Finset ℕ := {0,1,2}
    let w : ℕ → ℤ := fun i => if i=1 then 2 else -1
    let y : ℕ → ℤ := fun i => 64*i-4096*i^2
    (64:ℤ)^2 ∣ (∑ i ∈ S, w i*y i) ∧ (∑ i ∈ S, w i*y i) ≠ 0 := by
  intro S w y
  apply weighted_lift (S:=S) (w:=w) (y:=y) (d:=2) (U:=64) (v:=-1) (u:=fun i => (i:ℤ)) (by decide) (by decide)
    (dvd_refl _) ⟨0,-1,by decide⟩
  · intro i hi
    simp [S] at hi
    rcases hi with rfl|rfl|rfl <;> dsimp [y] <;> decide
  · intro i hi
    simp [S] at hi
    rcases hi with rfl|rfl|rfl <;> dsimp [y] <;> decide
  · intro k hk
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> norm_num [S,w]
  · norm_num [S,w]
  norm_num [S,w]

theorem check20 {S : Finset (ℕ × ℕ)} {n m : ℕ} {x : ℕ × ℕ → ℕ} (hm : Odd m)
    (hn : 2^180+2^131 ≤ n)
    (hf : ∀ z ∈ S, 42 ≤ z.1 ∧ z.1 ≤ 44 ∧ 118 ≤ z.2 ∧ z.2 ≤ 130 ∧
      Odd (x z) ∧ x z%4 = 1 ∧ m*(x z)^2+dyadicSum z = n) : S.card ≤ 2 := by
  apply pair_box_count (a:=40) (h:=36) (w:=2) (l:=90) (b:=130) (q:=1) (x:=x)
    hm (by decide) (by decide) (by decide) (by decide) hn
  intro z hz
  obtain ⟨h1,h2,h3,h4⟩ := hf z hz
  exact ⟨h1,h2,by omega,h3,h4⟩

theorem check21 {S : Finset (ℕ × ℕ)} {n L : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n) (hscale : 2^(2^((10+3)*24+4)) ≤ L)
    (hf : ∀ z ∈ S, z.1 ≤ z.2 ∧ z.2 ≤ L ∧
      ∃ d : ℕ, d^2 ∣ n-dyadicSum z ∧ n-dyadicSum z ≤ L^2*2^(2^21)*d^2) :
    S.card*2^(2^21) ≤ L^2 :=
  amplified_pair_square_saving (m:=24) (s:=10) ho hn (by decide) (by decide)
    hscale (by decide) hf

theorem check22 {n L : ℕ} (ho : Odd n) (hn : 2^L ≤ n) (hscale : 2^(2^((9+3)*10+4)) ≤ L)
    (hno : ¬Two n) :
    ∃ G ⊆ pairIndices L, L*(L-1)/2*2^100 ≤ G.card*2^100 + L^2 ∧
      ∀ z ∈ G, (∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-pairShift z) ∧
        ∀ d : ℕ, d^2 ∣ n-pairShift z → L^2*2^100*d^2 < n-pairShift z :=
  two_global_failure_cutoff (m:=10) (s:=9) ho hn (by decide) (by decide)
    hscale (by decide) hno

theorem check23 {S : Finset ℕ} {n L : ℕ} (ho : Odd n) (hn : 2^L ≤ n)
    (hscale : 2^(2^((9+3)*10+4)) ≤ L) (hi : S ⊆ Icc 1 L)
    (hf : ∀ i ∈ S, ∃ d : ℕ, d^2 ∣ n-2^i ∧ n-2^i ≤ L*2^100*d^2) :
    S.card*2^100 ≤ L :=
  amplified_single_square_saving (m:=10) (s:=9) ho hn (by decide) (by decide)
    hscale (by decide) hi hf

theorem check24 {S : Finset (ℕ × ℕ)} {n L : ℕ} (ho : Odd n)
    (hf : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ L ∧
      ∃ x : ℕ, x^2+dyadicSum z = n) :
    S.card^5 ≤ 128^5*L^4 :=
  fixed_kernel_pair_sublinear (m:=1) ho (fun z hz => by simpa only [one_mul] using hf z hz)

end Checks.Windows

namespace Checks.OrderFront
open Finset Erdos11 Erdos11.OrderFront

theorem periods :
    lastJump 26 = 2 ∧ lastJump 34 = 17 ∧ lastJump 68 = 2 ∧
    lastJump 646 = 17 ∧ early 646 17 = 2 := by
  decide +kernel

theorem unrestricted_grids (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ I : Finset ℕ, ∀ R : ℕ → Finset (ℕ × ℕ),
      (∀ t ∈ I, N ≤ t ∧ (R t).card * (1 + 4 * Real.log t) ≤ C*t) →
      ∃ x y : ℕ, ∀ t ∈ I, (x%t, y%t) ∉ R t := by
  obtain ⟨N,hN⟩ := avoid_large_grids C hC
  refine ⟨N,fun I R h => ?_⟩
  obtain ⟨i,j,hs,_⟩ := hN I ∅ R (fun _ _ _ _ => False) h (by simp)
  exact ⟨i,j,hs⟩

theorem pair_escape (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ (P : Finset ℕ) (r : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ Odd p) →
      (∀ p ∈ P, p ≠ 1093 → p ≠ 3511 → 2^(p-1) ≡ 1 [MOD p^2] →
        N ≤ orderOf (2 : ZMod (p^2))) →
      (∀ p ∈ P, p ≠ 1093 → p ≠ 3511 → 2^(p-1) ≡ 1 [MOD p^2] →
        ¬ r p ≡ 0 [MOD p^2] →
        ∀ t : ℕ, t = orderOf (2 : ZMod (p^2)) →
          ((range t ×ˢ range t).filter (fun z => 2^z.1+2^z.2 ≡ r p [MOD p^2])).card ≤ C) →
      ∃ i j : ℕ, ∀ p ∈ P, ¬ (2^i + 2^j ≡ r p [MOD p^2]) := by
  classical
  obtain ⟨N,hN,hs⟩ := cover_repeated_order C hC
  refine ⟨N,?_⟩
  intro P r hP hsmall hf
  by_contra! hn
  have hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1+2^ij.2) P r := fun ij => hn ij.1 ij.2
  have hlabel (p : ℕ) (h : p ∈ moreW P) :
      p ∈ P ∧ p ≠ 1093 ∧ p ≠ 3511 ∧ 2^(p-1) ≡ 1 [MOD p^2] := by
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    obtain ⟨hne',hm⟩ := mem_erase.mp hm
    obtain ⟨hp,hw⟩ := mem_filter.mp hm
    exact ⟨hp,hne',hne,hw.2.2⟩
  rcases hs P r hP hc with ⟨p,ph,hl⟩|⟨t,ht,W,hW,hw,_,hm⟩
  · obtain ⟨hp,ha,hb,hc'⟩ := hlabel _ ph
    exact not_lt.mpr (hsmall p hp ha hb hc') hl
  · have hrow := hm 1 (by decide) (by omega)
    have hpos : 0 < W.card := by
      by_contra! h
      rw [show W.card = 0 by omega,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] at hrow
      exact not_lt.mpr hC.le hrow
    obtain ⟨p,hp⟩ := card_pos.mp hpos
    obtain ⟨ph,ha,hb,hc'⟩ := hlabel _ (hW hp)
    obtain ⟨he,hn',hh⟩ := hw p hp
    exact not_lt.mpr (hf p ph ha hb hc' hn' t he.symm) hh

end Checks.OrderFront

namespace Checks.Incidences
open Finset Erdos11 Erdos11.PrimePlane
noncomputable section

private def explicit : Config 2 (Fin 2 × Fin 2) (Fin 2 × Fin 2) where
  x i := i.1.val
  y i := i.2.val
  a j := j.1.val
  b j := j.2.val
  hits i := univ.filter fun j ↦ (2:ℤ)^2 ∣ (i.2.val:ℤ) - ((j.1.val:ℤ) * i.1.val + j.2.val)
  points := by
    unfold Function.Injective
    decide +kernel
  lines := by
    unfold Function.Injective
    decide +kernel
  incident _ _ h := (mem_filter.mp h).2

theorem check1 : explicit.total = 7 ∧
    ((univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))).filter
      (fun z ↦ 2 ∣ (z.1.2.val:ℤ) - ((z.2.1.val:ℤ) * z.1.1.val + z.2.2.val))).card = 8 := by
  unfold Config.total Config.r explicit
  decide +kernel

theorem check2 : (explicit.total - 4 - 4)^3 ≤ 1000*(4*4)^2 ∧
    explicit.total^3 ≤ 1000 * 4^2 * 4^2 := by
  have h := explicit.general_bound
  have h' := explicit.balanced_bound le_rfl (by simp)
  simpa using And.intro h h'

theorem check3 {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]
    (x y : I → ℤ) (a b : J → ℤ)
    (hp : Function.Injective fun i ↦ ((x i : ZMod p), (y i : ZMod p)))
    (hl : Function.Injective fun j ↦ ((a j : ZMod p), (b j : ZMod p))) :
    ((∑ i, (univ.filter (fun j ↦ (p:ℤ)^2 ∣ y i - (a j*x i+b j))).card) -
      Fintype.card I - Fintype.card J)^3 ≤ 1000*(Fintype.card I * Fintype.card J)^2 := by
  let c : Config p I J := ⟨x, y, a, b,
    fun i ↦ univ.filter (fun j ↦ (p:ℤ)^2 ∣ y i - (a j*x i+b j)), hp, hl,
    fun _ _ h ↦ (mem_filter.mp h).2⟩
  exact c.general_bound

theorem check4 : (pairHits 2 3 3) = {(0,1),(1,0)} ∧
    (pairHits 4 3 3).card = 4 ∧
    (pairHits 6 3 3).card = 6 ∧
    (pairHits 2 3 0).card = 0 ∧ (pairHits 6 3 0).card = 6 := by
  unfold pairHits
  decide +kernel

private theorem ord3 : orderOf (2 : ZMod 3) = 2 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide +kernel
  intro q hq hd
  have h := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
  subst q
  decide +kernel

theorem check5 : (pairHits 2 3 3).card ≤ 2 ∧
    (pairHits 2 3 3).card ^ 3 ≤ 64000 * 2 ^ 2 := by
  have ht := ord3.ge
  have h : IsUnit (2:ZMod (3^2)) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 (3^2)).mpr (by decide)
  have hn : ¬IsUnit (↑(3:ℕ):ZMod (3^2)) := by
    rw [ZMod.isUnit_iff_coprime]
    decide
  exact ⟨pairHits_nonunit_le_two ht h hn (by decide +kernel),
    pairHits_cube_order Nat.prime_three ht (by decide)⟩

theorem check6 (r : ℕ) : (pairHits 0 2 r).card^3 ≤ 16000 * 0^2 :=
  pairHits_cube_half_order Nat.prime_two (by simp) r

theorem check7 (r : ℕ) : (pairHits 1 3 r).card^3 ≤ 16000 * 1^2 :=
  pairHits_cube_half_order Nat.prime_three (by rw [ord3]) r

private theorem w : Wieferich 1093 := by unfold Wieferich; decide +kernel

theorem check8 : (pairHits 364 1093 0).card = 364 ∧
    (pairHits 728 1093 0).card = 1456 := by
  unfold pairHits
  have h (n : ℕ) (hn : 364 ∣ n) := pair_zero_card w.1 w.2.1
    (show squareOrder 1093 ∣ n by rwa [known_square_orders.1])
  have h₁ := h 364 dvd_rfl
  have h₂ := h 728 (by decide)
  rw [known_square_orders.1, ite_eq_left (by decide : 2 ∣ 364)] at h₁ h₂
  omega

theorem check9 : (pairHits 364 1093 2).card^3 ≤ 1000 * 364^2 ∧
    (pairHits 728 1093 2).card^3 * 364^4 ≤ 1000 * 728^6 := by
  have h₁ := wieferich_pairHits_cube w (r := 2) (by decide)
  have h₂ := wieferich_pairHits_periodic_cube w (r := 2) (L := 728)
    (by rw [known_square_orders.1]; decide) (by decide)
  rw [known_square_orders.1] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem check10 {p r L : ℕ} (hw : Wieferich p) (hd : squareOrder p ∣ L)
    (hr : ¬ r ≡ 0 [MOD p^2]) :
    (pairHits L p r).card^3 * (squareOrder p)^4 ≤ 1000*L^6 ∧
    (pairHits L p r).card * (49*squareOrder p) ≤ 20*L^2 := by
  have ht : 7^3 ≤ squareOrder p := (by decide : 7^3 ≤ 364).trans (wieferich_order_lower hw)
  exact ⟨wieferich_pairHits_periodic_cube hw hd hr, pairHits_stepanov hw hr hd (by decide) ht⟩

theorem check11 {p r L : ℕ} (hw : Wieferich p) (hd : squareOrder p ∣ L)
    (hr : ¬ r ≡ 0 [MOD p^2]) :
    (pairHits L p r).card^3 * (squareOrder p)^4 ≤ 35*L^6 := by
  obtain ⟨h,h₁,h₂⟩ := incidence_scale (squareOrder p) 27
  have ha : h^3 ≤ squareOrder p := by omega
  have hb : squareOrder p < (h+1)^3 := by omega
  have hs : 7 ≤ h := by
    by_contra! q
    have hq := Nat.pow_le_pow_left (show h+1 ≤ 7 by omega) 3
    have := wieferich_order_lower hw
    omega
  have hscale : 49*((3*h-1)*(h+1)) ≤ 160*h^2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs
    rw [hk, show 3*(7+k)-1 = 20+3*k by omega]
    nlinarith
  have hk : (3*h-1)^3 * squareOrder p ≤ 35*h^6 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 49^3 by decide)
    calc
      _ ≤ 49^3*((3*h-1)^3*(h+1)^3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb.le)
      _ = (49*((3*h-1)*(h+1)))^3 := by ring
      _ ≤ (160*h^2)^3 := Nat.pow_le_pow_left hscale _
      _ = 160^3*h^6 := by ring
      _ ≤ (49^3*35)*h^6 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have hstep := pairHits_stepanov hw hr hd (show 0 < h by omega) ha
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < h by omega) 6)
  calc
    _ = ((pairHits L p r).card * (h^2*squareOrder p))^3 * squareOrder p := by ring
    _ ≤ ((3*h-1)*L^2)^3 * squareOrder p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hstep _)
    _ = ((3*h-1)^3 * squareOrder p) * L^6 := by ring
    _ ≤ (35*h^6) * L^6 := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

theorem check12 : orderOf (2:ZMod 2) = 0 := by
  apply orderOf_eq_zero_iff'.mpr
  intro n hn h
  have h₂ : (2:ZMod 2) = 0 := by decide +kernel
  rw [h₂, zero_pow hn.ne'] at h
  exact zero_ne_one h

theorem check13 : (pairHits 1 1093 2).card^3 * (squareOrder 1093)^4 > 1000*1^6 := by
  rw [known_square_orders.1]
  unfold pairHits
  decide +kernel

theorem check14 {p : ℕ} (hp : p.Prime) (ho : Odd p) (he : 2 ∣ squareOrder p)
    (ht : 1000 < squareOrder p) :
    1000*(squareOrder p)^2 < (pairHits (squareOrder p) p 0).card^3 := by
  have h := pair_zero_card hp ho (dvd_refl (squareOrder p))
  rw [ite_eq_left he,pow_two (squareOrder p)] at h
  have heq := Nat.eq_of_mul_eq_mul_right (squareOrder_pos hp ho) h
  unfold pairHits
  rw [heq, pow_succ (squareOrder p) 2, mul_comm ((squareOrder p)^2)]
  exact Nat.mul_lt_mul_of_pos_right ht (pow_pos (squareOrder_pos hp ho) 2)

theorem check15 : (gridIncidences (gridPowers 3 2) (gridPowers 3 2) 0).card = 0 ∧
    (gridIncidences (gridPowers 3 2) (gridPowers 3 2) 3).card = 4 := by
  unfold gridIncidences gridPowers
  decide +kernel

theorem check17 {p L r : ℕ} (hp : p.Prime) (ho : Odd p) (hr : r ≡ 0 [MOD p^2])
    (hs : 2*L ≤ squareOrder p) : pairHits L p r = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨i,j⟩ h
  obtain ⟨hm,hh⟩ := mem_filter.mp h
  simp only [mem_product,mem_range] at hm
  obtain ⟨k,hk,he⟩ := (pair_zero_iff_half_period hp ho).mp (hh.trans hr)
  change i % (2*k) = (j+k) % (2*k) at he
  rw [Nat.mod_eq_of_lt (by omega : i < 2*k), Nat.mod_eq_of_lt (by omega : j+k < 2*k)] at he
  omega

theorem check18 {p L : ℕ} (hp : p.Prime) (ho : Odd p) (hw : ¬Wieferich p)
    (ht : L ≤ orderOf (2:ZMod p)) (r : ℕ) :
    (pairHits L p r).card ^ 3 ≤ 64000 * L^2 := by
  by_cases hr : r ≡ 0 [MOD p^2]
  · have hs : 2*L ≤ squareOrder p :=
      (Nat.mul_le_mul hp.two_le ht).trans
        (Nat.le_of_dvd (squareOrder_pos hp ho) (ordinary_order_dvd hp ho hw))
    rw [check17 hp ho hr hs]
    simp
  exact pairHits_cube_order hp ht hr

end
end Checks.Incidences

namespace Checks.ShiftGrid
open Finset Erdos11

theorem prime_order_50021 : orderOf (2:ZMod 50021) = 50020 := by
  have h₁ : 2^50020 ≡ 1 [MOD 50021] := by decide +kernel
  have h₂ : ∀ q ∈ (50020:ℕ).primeFactors, ¬2^(50020/q) ≡ 1 [MOD 50021] := by decide +kernel
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h₁
  · intro q hq hd
    have h := h₂ q (Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩)
    rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h

theorem shifted_zero_counterexample :
    Nat.Prime 50021 ∧ Odd (50021:ℕ) ∧ ¬Wieferich 50021 ∧
    2*16001 ≤ orderOf (2:ZMod 50021) ∧
    ∃ (a : ℕ) (S : Finset (ℕ × ℕ)), S ⊆ Ico a (a+16001) ×ˢ Ico 0 16001 ∧
      (∀ z ∈ S, 2^z.1+2^z.2 ≡ 0 [MOD 50021^2]) ∧ 16000*16001^2 < S.card^3 := by
  have hp : Nat.Prime 50021 := by norm_num
  have ho : Odd (50021:ℕ) := by decide
  have hw : ¬Wieferich 50021 := fun h ↦
    (by decide +kernel : ¬2^(50021-1) ≡ 1 [MOD 50021^2]) h.2.2
  have hd := ordinary_order_dvd hp ho hw
  rw [prime_order_50021] at hd
  refine ⟨hp,ho,hw,by rw [prime_order_50021]; decide,?_⟩
  exact shifted_zero_diagonal hp ho (dvd_trans (by decide : 2 ∣ 50021*50020) hd) (by decide)

theorem nonunit_attained :
    ∃ S : Finset (ℕ × ℕ), S ⊆ Ico 0 2 ×ˢ Ico 2 4 ∧
      (∀ z ∈ S, 2^z.1+2^z.2 ≡ 5 [MOD 5^2]) ∧ S.card = 1 := by
  exact ⟨{(0,2)}, by decide +kernel⟩

theorem ordinary_zero_long :
    (pairHits 7 3 0).card = 8 := by
  unfold pairHits
  decide +kernel

theorem tiled_overlap :
    (pairHits 7 5 3).card = 3 := by
  unfold pairHits
  decide +kernel

end Checks.ShiftGrid

namespace Checks.Projections
open Erdos11 Finset

private theorem order_witness {p d : ℕ} (h : 2 ^ d ≡ 1 [MOD p])
    (hd : 0 < d) (hh : ∀ q ∈ d.primeFactors, ¬2 ^ (d / q) ≡ 1 [MOD p]) :
    orderOf (2 : ZMod p) = d := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  · intro q hq hdiv
    have hn := hh q (Nat.mem_primeFactors.mpr ⟨hq, hdiv, hd.ne'⟩)
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hn

private theorem d5 : orderOf (2 : ZMod 5) = 4 :=
  order_witness (by decide +kernel) (by decide) (by decide +kernel)

private theorem d281 : orderOf (2 : ZMod 281) = 70 :=
  order_witness (by decide +kernel) (by decide) (by decide +kernel)

theorem unit_wraparound :
    let S : Finset (ℕ × ℕ) := {(19,20),(20,19)}
    S.card = 2 ∧ S.card ^ 3 ≤ 16000 * 2 ^ 2 := by
  intro S
  refine ⟨by decide +kernel, ?_⟩
  exact pairHits_cube_shifted (p:=5) (a:=19) (b:=19) (r:=39)
    (by norm_num) (by decide) (by decide) (by rw [d5])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem nonunit_wraparound :
    let S : Finset (ℕ × ℕ) := {(19,21)}
    S.card = 1 ∧ S.card ≤ 1 ∧ S.card ^ 3 ≤ 16000 * 2 ^ 2 := by
  intro S
  have hp : Nat.Prime 5 := by norm_num
  have hd : 2 * 2 ≤ orderOf (2:ZMod 5) := by rw [d5]
  have hs : S ⊆ Ico 19 (19+2) ×ˢ Ico 21 (21+2) := by decide +kernel
  have hh : ∀ z ∈ S, 2^z.1+2^z.2 ≡ 40 [MOD 5^2] := by decide +kernel
  have hu : ¬ IsUnit ((40:ℕ) : ZMod (5^2)) := by
    rw [ZMod.isUnit_iff_coprime]
    decide
  have hn : ((40 : ℕ) : ZMod (5^2)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    decide
  exact ⟨by decide +kernel, shifted_nonunit_le_one hp hd hu hn hs hh,
    pairHits_cube_shifted hp (by decide) (by decide) hd (by decide) hs hh⟩

theorem nonunit_one_wider :
    let S : Finset (ℕ × ℕ) := {(0,2),(2,0)}
    2 * (3-1) = orderOf (2 : ZMod 5) ∧ S ⊆ Ico 0 3 ×ˢ Ico 0 3 ∧
    (∀ z ∈ S, 2^z.1+2^z.2 ≡ 5 [MOD 5^2]) ∧ 1 < S.card := by
  rw [d5]
  decide +kernel

theorem zero_at_positive_representative :
    let S : Finset (ℕ × ℕ) := {(10,0),(11,1)}
    2 * 2 = orderOf (2 : ZMod 5) ∧ S ⊆ Ico 10 12 ×ˢ Ico 0 2 ∧
    (∀ z ∈ S, 2^z.1+2^z.2 ≡ 25 [MOD 5^2]) ∧ 1 < S.card ∧
    (pairHits 10 5 25).card = 0 ∧ (pairHits 11 5 25).card = 2 ∧
    (pairHits 11 5 25).card * 2^2 ≤ 11^2 := by
  intro S
  have hp : Nat.Prime 5 := by norm_num
  have hw : ¬ Wieferich 5 := fun hv => (by decide +kernel : ¬ 2^(5-1) ≡ 1 [MOD 5^2]) hv.2.2
  refine ⟨by rw [d5], by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, pairHits_zero_ordinary hp (by decide) hw (by rw [d5]) (by decide) _⟩
  all_goals unfold pairHits; decide +kernel

theorem empty_tiles :
    (pairHits 0 5 1).card^3 * 2^4 ≤ 16000*(0*2)^6 :=
  pairHits_cube_tiles (by norm_num) (by decide) (by decide) (by decide)
    (by rw [d5]) (by decide)

theorem floor_overlap :
    (0,4) ∈ pairHits 11 17 17 ∧
    (pairHits 11 17 17).card^3 * 4^4 ≤ 16000 * (2*4)^6 ∧
    (pairHits 11 17 17).card^3 * 4^4 ≤ 16000 * 11^6 := by
  have hp : Nat.Prime 17 := by norm_num
  have hd : 2 * 4 ≤ orderOf (2 : ZMod 17) := by
    have e : orderOf (2 : ZMod 17) = 8 :=
      order_witness (by decide +kernel) (by decide) (by decide +kernel)
    rw [e]
  exact ⟨mem_filter.mpr ⟨by decide +kernel, by decide +kernel⟩,
    pairHits_cube_augmented hp (by decide) (by decide) (by decide) hd (by decide),
    pairHits_cube_periodic_long hp (by decide) (by decide) (by decide) hd (by decide)⟩

theorem distinct_residues :
    (pairHits 9 3 2).card = 8 ∧ (pairHitResidues 9 3 2).card = 1 ∧
    (pairHitResidues 9 3 2).card * 1 ≤ 3 * orderOf (2 : ZMod 3) ∧
    3 * orderOf (2 : ZMod 3) < (pairHits 9 3 2).card * 1 := by
  have e : orderOf (2 : ZMod 3) = 2 :=
    order_witness (by decide +kernel) (by decide) (by decide +kernel)
  have hh : (pairHits 9 3 2).card = 8 := by unfold pairHits; decide +kernel
  refine ⟨hh, ?_, pairHitResidues_stepanov (by norm_num) (by decide) (by decide)
    (by rw [e]; decide) (by rw [e]; decide) _, by rw [e, hh]; decide⟩
  unfold pairHitResidues pairHits
  decide +kernel

theorem field_nondivisor :
    let S : Finset (ZMod 281) := {60,228}
    ¬ 64 ∣ 281 - 1 ∧ S.card = 2 ∧ S.card * 4 ≤ 3 * 64 := by
  intro S
  let : Fact (Nat.Prime 281) := ⟨by norm_num⟩
  refine ⟨by decide, by decide +kernel, ?_⟩
  exact prime_stepanov (r:=7) (by decide) (by decide) (by decide)
    (by decide +kernel) S (by decide +kernel)

theorem field_endpoint :
    ({1} : Finset (ZMod 3)).card * 1 ≤ 3 * 3 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact prime_stepanov (r:=2) (by decide) (by decide) (by decide)
    (by decide +kernel) _ (by decide +kernel)

theorem field_overflow :
    ∃ S : Finset (ZMod 67), 4^3 ≤ (66 : ℕ) ∧
      (∀ x ∈ S, x^66 = 1 ∧ (1-x)^66 = 1) ∧ 3 * 66 < S.card * 4 := by
  let : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  let S := ((univ : Finset (ZMod 67)).erase 0).erase 1
  refine ⟨S, by decide, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx1,hx0⟩ := mem_erase.mp hx
    exact ⟨ZMod.pow_card_sub_one_eq_one (mem_erase.mp hx0).1,
      ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hx1.symm)⟩
  unfold S
  rw [card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  decide

theorem field_cube_needed :
    let S : Finset (ZMod 5) := {1}
    4 * 1 ≤ (5:ℕ) ∧ (∀ x ∈ S, x^1 = 1 ∧ (2-x)^1 = 1) ∧ 3 * 1 < S.card * 4 := by
  decide +kernel

theorem long_unit_residues (L : ℕ) : (pairHitResidues L 281 2).card * 4 ≤ 210 := by
  have h := pairHitResidues_stepanov (p:=281) (r:=2) (h:=4)
    (by norm_num) (by decide) (by decide) (by rw [d281]; decide) (by rw [d281]; decide) L
  rwa [d281] at h

private def pos (i : ℕ) : ℕ :=
  i + 35 + 70 * (((342 - 2^(70-i) % 281) * 76) % 281)

private theorem nonunit_witness :
    ∀ i ∈ range 70, pos i < 20000 ∧ 2^i + 2^(pos i) ≡ 281 [MOD 281^2] := by
  decide +kernel

private theorem all_residues {p r L d : ℕ} (g : ℕ → ℕ)
    (hp : p.Prime) (ho : Odd p) (hd : orderOf (2 : ZMod p) = d) (hL : d ≤ L)
    (hh : ∀ i ∈ range d, g i < L ∧ 2^i + 2^(g i) ≡ r [MOD p^2]) :
    (pairHitResidues L p r).card = d := by
  apply le_antisymm ((pairHitResidues_le_order hp ho _ _).trans hd.le)
  rw [← card_range d]
  refine card_le_card_of_injOn (fun i => (2 : ZMod p)^i) ?_ ?_
  · intro i hi
    obtain ⟨hj,he⟩ := hh i hi
    refine mem_image.mpr ⟨(i,g i), mem_filter.mpr ⟨mem_product.mpr ⟨?_,
      mem_range.mpr hj⟩, he⟩, rfl⟩
    exact mem_range.mpr ((mem_range.mp hi).trans_le hL)
  · intro i hi j hj he
    exact pow_injOn_Iio_orderOf ((mem_range.mp hi).trans_le hd.ge)
      ((mem_range.mp hj).trans_le hd.ge) he

theorem field_zero_fails :
    ∃ S : Finset (ZMod 281), 4^3 ≤ (70:ℕ) ∧ 4 * 70 ≤ (281:ℕ) ∧
      (∀ x ∈ S, x^70 = 1 ∧ (0-x)^70 = 1) ∧ 3 * 70 < S.card * 4 := by
  let S := (range 70).image fun i => (2 : ZMod 281)^i
  have hcard : S.card = 70 := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    exact fun i hi j hj he => pow_injOn_Iio_orderOf ((mem_range.mp hi).trans_le d281.ge)
      ((mem_range.mp hj).trans_le d281.ge) he
  refine ⟨S, by decide, by decide, ?_, by rw [hcard]; decide⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have he : ((2 : ZMod 281)^i)^70 = 1 := by
    rw [← pow_mul, pow_mul', ← d281, pow_orderOf_eq_one, one_pow]
  refine ⟨he, ?_⟩
  rw [zero_sub, (show Even 70 by decide).neg_pow, he]

theorem prime_multiple_counterexample :
    (¬ 281 ≡ 0 [MOD 281^2]) ∧ 4^3 ≤ orderOf (2 : ZMod 281) ∧
    4 * orderOf (2 : ZMod 281) ≤ 281 ∧
    (pairHitResidues 20000 281 281).card = 70 ∧
    3 * orderOf (2 : ZMod 281) < (pairHitResidues 20000 281 281).card * 4 := by
  have h : (pairHitResidues 20000 281 281).card = 70 := by
    exact all_residues pos (by norm_num) (by decide) d281 (by decide) nonunit_witness
  rw [d281, h]
  decide

theorem characteristic_two :
    ((∅ : Finset (ZMod 2)).card * 1 ≤ 3 * 2) ∧
    ∀ h : ℕ, 0 < h → ¬ h^3 ≤ orderOf (2 : ZMod 2) := by
  let : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  constructor
  · exact prime_stepanov (r:=1) (by decide) (by decide) (by decide)
      (by decide +kernel) _ (by simp)
  intro h hh
  rw [show (2 : ZMod 2) = 0 by decide +kernel, orderOf_zero]
  exact not_le_of_gt (Nat.pow_pos hh)

theorem distinct_lift_values :
    let S : Finset (ZMod 257) := {2,16,242,256}
    let g : ZMod (257^2) → ZMod (257^2) := fun x => 1 - x^257 - (1-x)^257
    g 2 ≠ g 16 ∧ S.card = 4 ∧ S.card * 4 ≤ 3 * 64 := by
  intro S g
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact prime_stepanov (r:=1) (by decide) (by decide) (by decide)
    (by decide +kernel) S (by decide +kernel)

theorem full_order_specializations (r : ℕ) :
    (pairHits 4 5 r).card * 4^2 ≤
      (gridIncidences (gridPowers 5 (2*4)) (gridPowers 5 4) ((2 : ZMod (5^2))^4*r)).card ∧
    (pairHits 4 5 5).card = 2 ∧ (pairHits 4 5 5).card ≤ 2 := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨pairHits_le_gridIncidences d5.ge r, by unfold pairHits; decide +kernel, ?_⟩
  refine pairHits_nonunit_le_two d5.ge ?_ ?_ ?_
  · exact (ZMod.isUnit_iff_coprime 2 (5^2)).mpr (by decide)
  · rw [ZMod.isUnit_iff_coprime]
    decide
  · rw [ne_eq, ZMod.natCast_eq_zero_iff]
    decide

theorem half_order_odd :
    let S : Finset (ℕ × ℕ) := {(13,14)}
    2 * 1 < orderOf (2 : ZMod 7) ∧ S.card^3 ≤ 16000 * 1^2 := by
  intro S
  have e : orderOf (2 : ZMod 7) = 3 :=
    order_witness (by decide +kernel) (by decide) (by decide +kernel)
  refine ⟨by rw [e]; decide, ?_⟩
  exact pairHits_cube_shifted (a:=13) (b:=14) (p:=7) (r:=27)
    (by norm_num) (by decide) (by decide) (by rw [e]; decide)
    (by decide) (by decide +kernel) (by decide +kernel)

end Checks.Projections

namespace Checks.Lifts
open Erdos11 Finset

private theorem slope_three : orderOf (2 : ZMod 3) = 2 :=
  orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem slope_ordinary_three : ¬ Wieferich 3 := by
  unfold Wieferich
  decide +kernel

private theorem slope_empty (p r : ℕ) : pairHitResidues 0 p r = ∅ := by
  simp [pairHitResidues, pairHits]

private theorem slope_singleton : #(pairHits 1 3 2) = 1 ∧ #(pairHitResidues 1 3 2) = 1 := by
  unfold pairHitResidues pairHits
  decide +kernel

private theorem slope_first_collision : #(pairHits 3 3 5) = 2 ∧ #(pairHitResidues 3 3 5) = 1 := by
  unfold pairHitResidues pairHits
  decide +kernel

private theorem slope_weighted_equality : #(pairHits 3 3 5) ≤ 2 := by
  have h := pairHits_lift_slope (p := 3) (r := 5) (by decide) (by decide)
    slope_ordinary_three (by decide) 3 1
  have hm : #(pairHitResidues 3 3 5) = 1 := by
    unfold pairHitResidues pairHits
    decide +kernel
  dsimp only at h
  rw [slope_three, hm] at h
  exact h

private theorem slope_sqrt_at_three : #(pairHits 3 3 5) + 2 ≤ 6 := by
  have h := pairHits_lift_short_sqrt (p := 3) (r := 5) (L := 3) (Q := 1)
    (by decide) (by decide) slope_ordinary_three (by decide)
    (by rw [slope_three]) (by decide)
  dsimp only at h
  rw [slope_three] at h
  refine h.trans ?_
  nlinarith [Nat.sqrt_le ((8 * 2 + 4) * 1 ^ 2)]

private theorem slope_large_box_correction_needed : #(pairHits 7 3 2) = 6 ∧ #(pairHitResidues 7 3 2) = 1 ∧
    (6 - 1) * ((6 - 1) + 4 * 3) > 8 * 1 * (3 : ℕ) ^ 2 := by
  unfold pairHitResidues pairHits
  decide +kernel

private theorem slope_full_order_exception : #(pairHits 8 5 18) = 4 ∧ #(pairHitResidues 8 5 18) = 3 ∧
    2 * #(pairHitResidues 8 5 18) > 4 + 1 := by
  unfold pairHitResidues pairHits
  decide +kernel

private theorem slope_field_bound_full : #(pairHitResidues 8 5 18) ≤ 3 := by
  have h := pairHitResidues_add_two_le (p := 5) (r := 18) (by decide) (by decide) (by decide) 8
  omega

private theorem slope_field_bound_proper (L : ℕ) : #(pairHitResidues L 7 6) ≤ 2 := by
  have hd : orderOf (2 : ZMod 7) = 3 :=
    orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have h := pairHitResidues_le_half (p := 7) (r := 6) (by decide) (by decide)
    (by decide) (by rw [hd]; decide) L
  rw [hd] at h
  omega

private theorem slope_mem {L p r i j : ℕ} (hi : i < L) (hj : j < L)
    (h : 2 ^ i + 2 ^ j ≡ r [MOD p ^ 2]) : (i,j) ∈ pairHits L p r :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, h⟩

private theorem slope_wieferich_failure (L : ℕ) (hl : 364 < L) :
    (364, 0) ∈ pairHits L 1093 2 ∧ (0, 0) ∈ pairHits L 1093 2 ∧
    (2 : ZMod 1093) ^ 364 = 2 ^ 0 ∧
    let d := orderOf (2 : ZMod 1093)
    (2 : ZMod 1093) ^ 364 * (((364 / d : ℕ) : ZMod 1093) - (0 / d : ℕ)) +
      (2 - (2 : ZMod 1093) ^ 364) * (((0 / d : ℕ) : ZMod 1093) - (0 / d : ℕ)) ≠ 0 := by
  have hw : Wieferich 1093 := ⟨by norm_num, by decide, by decide +kernel⟩
  have hd := (wieferich_prime_order_eq hw).trans known_square_orders.1
  have h : (2 : ZMod 1093) ^ 364 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hd])
  refine ⟨?_, ?_, by rw [h, pow_zero], ?_⟩
  · exact slope_mem hl (by omega) (by decide +kernel)
  · exact slope_mem (by omega) (by omega) (by decide +kernel)
  · dsimp only
    rw [hd, h]
    decide +kernel

private theorem slope_nonunit_collision : #(pairHits 6 3 3) = 6 ∧ #(pairHitResidues 6 3 3) = 2 ∧
    (1 : ZMod 3) * 1 + (0 - 1) * 1 = 0 ∧
    (2 : ZMod 3) * 1 + (0 - 2) * 1 = 0 := by
  unfold pairHitResidues pairHits
  decide +kernel

private theorem slope_zero_optimizer (N B M : ℕ)
    (h : ∀ H : ℕ, H * N ≤ H * B + 0 * (M + 2 * H * (H - 1))) : N ≤ B := by
  have ht := lift_slope_optimize (Q := 0) h
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Nat.le_zero,
    mul_eq_zero, or_self, Nat.sub_eq_zero_iff_le] at ht
  exact ht

private theorem slope_optimizer_tight : (4 : ℕ) * (4 + 4) = 8 * 4 * 1 ^ 2 ∧
    ∀ H : ℕ, H * 4 ≤ 1 * (4 + 2 * H * (H - 1)) := by
  refine ⟨by decide, ?_⟩
  rintro (_ | _ | _ | k)
  · decide
  · decide
  · decide
  · rw [Nat.succ_sub_one]
    nlinarith

theorem testEmpty {p r : ℕ} (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) : #(pairHits 0 p r) = 0 := by
  have hm : #(pairHitResidues 0 p r) ≤ 0 := by
    simp [pairHitResidues, pairHits]
  have h := pairHits_lift_sqrt hp ho hw hr hm
    (Q := 0) (by simp)
  simpa using h

theorem testNoLift {p r L : ℕ} (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p)
    (hr : ¬ p ∣ r) (hL : L ≤ orderOf (2 : ZMod p)) :
    #(pairHits L p r) = #(pairHitResidues L p r) := by
  have hd := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  have hq : (L-1) / orderOf (2 : ZMod p) ≤ 0 := (Nat.div_eq_of_lt (by omega)).le
  have h := pairHits_lift_sqrt hp ho hw hr (le_refl #(pairHitResidues L p r)) hq
  apply Nat.le_antisymm _ card_image_le
  simpa [pairHitResidues] using h

theorem testZ3 {r : ℕ} (hr : ¬ 3 ∣ r) :
    #({a ∈ range 9 ×ˢ range 9 | 2 ^ a.1 + 2 ^ a.2 ≡ r [MOD 9]}) ≤ 26 := by
  have hp : Nat.Prime 3 := by decide
  have ho : Odd 3 := ⟨1, rfl⟩
  have hw : ¬ Wieferich 3 := by
    intro h
    exact (by decide : ¬ 2 ^ (3 - 1) ≡ 1 [MOD 3 ^ 2]) h.2.2
  have hd : orderOf (2 : ZMod 3) = 2 := by
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    apply orderOf_eq_prime <;> decide
  have hm : #(pairHitResidues 9 3 r) ≤ 1 := by
    have h := pairHitResidues_add_two_le hp ho hr 9
    omega
  have hq : (9-1) / orderOf (2 : ZMod 3) ≤ 4 := by rw [hd]
  have h := pairHits_lift_sqrt hp ho hw hr hm hq
  rw [show Nat.sqrt ((8 * 1 + 4) * 4 ^ 2) = 13 by symm; exact Nat.eq_sqrt.mpr (by decide)] at h
  change #(pairHits 9 3 r) + 8 ≤ 34 at h
  change #(pairHits 9 3 r) ≤ 26
  omega

theorem testZ31 {r : ℕ} (hr : ¬ 31 ∣ r) :
    #({a ∈ range 20 ×ˢ range 20 | 2 ^ a.1 + 2 ^ a.2 ≡ r [MOD 961]}) ≤ 12 := by
  have hp : Nat.Prime 31 := by decide
  have ho : Odd 31 := ⟨15, rfl⟩
  have hw : ¬ Wieferich 31 := by
    intro h
    exact (by decide : ¬ 2 ^ (31 - 1) ≡ 1 [MOD 31 ^ 2]) h.2.2
  have hd : orderOf (2 : ZMod 31) = 5 := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply orderOf_eq_prime <;> decide
  have hm : #(pairHitResidues 20 31 r) ≤ 3 := by
    have h := pairHitResidues_le_half hp ho hr (by rw [hd]; decide) 20
    rw [hd] at h
    omega
  have hq : (20-1) / orderOf (2 : ZMod 31) ≤ 3 := by rw [hd]
  have h := pairHits_lift_sqrt hp ho hw hr hm hq
  rw [show Nat.sqrt ((8 * 3 + 4) * 3 ^ 2) = 15 by symm; exact Nat.eq_sqrt.mpr (by decide)] at h
  change #(pairHits 20 31 r) + 6 ≤ 18 at h
  change #(pairHits 20 31 r) ≤ 12
  omega

end Checks.Lifts

namespace Checks.Witnesses
open Finset Filter Erdos11

theorem windows_exact {L B : ℕ} {d : ℚ} (N : ℕ) :
    WindowGap d L B ↔ ∀ n ≥ N, Odd n → (L:ℚ)*d ≤ (sift n 0 L B).card := by
  refine ⟨fun h n _ _ => h.sift_count n 0, ?_⟩
  intro h P hp hb c S hs
  obtain ⟨n,hn,ho,hc⟩ := odd_crt_interval hp (fun p => 2^(c p+1)) N
  refine (h n (mem_Ico.mp hn).1 ho).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hi,he⟩ := mem_sift.mp hi
  rcases hs i hi with h | ⟨p,ph,hm⟩
  · exact h
  apply False.elim (he p (hp p ph).1 (hp p ph).2 (hb p ph) ?_)
  rw [add_zero]
  exact ((pow_two_modEq_iff (hp p ph).1 (hp p ph).2 _ _).mpr
    (hm.add_right 1)).trans (hc p ph).symm

theorem gap_exact {d : ℚ} (hd : 0 < d) :
    UniformGap d ↔ ∀ ε : ℚ, 0 < ε → ∃ᶠ L : ℕ in atTop, ∃ N : ℕ,
      ∀ n ∈ Ico N (N+L), Odd n → L*(d-ε) ≤ ((sift n 0 L L).card : ℚ) := by
  constructor
  · intro h ε he
    apply Eventually.frequently
    filter_upwards [h.windows hd he 1] with L hw
    rw [one_mul] at hw
    exact ⟨2^L, fun n _ _ => hw.sift_count n 0⟩
  intro h P hp c
  by_contra! hlt
  have := uniformGap_of_sift (h ((d-gap P c)/2) (by linarith)) P hp c
  linarith

theorem low_pairs_disjoint (n L b B : ℕ) :
    Disjoint (siftPairs n L B) (activeWieferichPairs n L b B) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨_,_,p,⟨hp,ho,_⟩,ht,he⟩ := mem_lowWieferichPairs.mp (mem_regularPairs.mp hw).1
  exact (mem_sift.mp (mem_filter.mp hz).2).2 p hp ho ht he

theorem regular_shift {n L b : ℕ} {S : Finset (ℕ × ℕ)} {z : ℕ × ℕ}
    (hz : z ∈ regularPairs n L b S) : pairShift z < n := by
  have := (mem_regularPairs.mp hz).2 1 (by simp)
  omega

theorem truncated_endpoint :
    (1,1) ∈ siftPairs 5 2 0 ∧ (1,1) ∉ regularPairs 5 2 0 (siftPairs 5 2 0) := by
  constructor
  · refine mem_filter.mpr ⟨by decide, mem_sift.mpr ⟨by decide,?_⟩⟩
    intro p hp ho ht
    exact False.elim ((squareOrder_pos hp ho).not_ge ht)
  intro h
  exact (by decide : ¬ pairShift (1,1) < 5) (regular_shift h)

theorem label_readback {n m b B u v : ℕ} {P : Finset ℕ}
    (hw : PairWitnesses n m b B u v P) :
    ∃ X : Finset ℕ, X.card = P.card ∧
      ∀ x ∈ X, x < n ∧ (∃ i ∈ Icc 1 (m^3), ∃ j ∈ Icc 1 (m^3), x = 2^i + 2^j) ∧
        (∀ q : ℕ, q.Prime → Odd q → orderOf (2 : ZMod (q^2)) ≤ B → ¬ q^2 ∣ n-x) ∧
        (∀ t : ℕ, t^2 ∣ n-x → m^6*2^b*t^2 < n-x) ∧
        ∃ p ∈ P, p.Prime ∧ Odd p ∧ ¬ p ∣ n ∧ 8*m^3 < p ∧ u*m^4 < p ∧
          v*m^2 < orderOf (2 : ZMod p) ∧ B < orderOf (2 : ZMod (p^2)) ∧ p^2 ∣ n-x := by
  obtain ⟨⟨hp,z,hz,h⟩,hg⟩ := hw
  refine ⟨P.image (fun p => pairShift (z p)), card_image_of_injOn hz, ?_⟩
  intro x hx
  obtain ⟨p,ph,rfl⟩ := mem_image.mp hx
  obtain ⟨ht,hm,hd,he⟩ := h p ph
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hm).1
  obtain ⟨hn,hs,hu,hv⟩ := hg p ph
  have hpos := he 1 (by simp)
  refine ⟨by omega, ⟨_,mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩,
    _,mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hj⟩,rfl⟩, ?_, ?_,
    ⟨p,ph,(hp p ph).1,(hp p ph).2,hn,hs,hu,hv,ht,hd⟩⟩
  · intro q hq ho hdv hdiv
    exact (mem_sift.mp (mem_filter.mp hm).2).2 q hq ho hdv
      ((Nat.modEq_iff_dvd' (by omega : pairShift (z p) ≤ n)).mpr hdiv)
  rw [show m^6 = (m^3)^2 by ring]
  exact he

theorem single_readback {n L b B : ℕ} {P : Finset ℕ}
    (h : SingleBlockers n L b B P) :
    ∃ I ⊆ Icc 1 L, I.card = P.card ∧ ∀ i ∈ I, 2^i < n ∧
      (∀ q : ℕ, q.Prime → Odd q → squareOrder q ≤ B → ¬ q^2 ∣ n-2^i) ∧
      (∃ p ∈ P, p.Prime ∧ Odd p ∧ B < squareOrder p ∧ ¬p ∣ n ∧ p^2 ∣ n-2^i) ∧
      ∀ d : ℕ, d^2 ∣ n-2^i → L*2^b*d^2 < n-2^i := by
  obtain ⟨hp,z,hz,hw⟩ := h
  refine ⟨P.image (fun p => z p+1), ?_, card_image_of_injOn ?_, ?_⟩
  · intro i hi
    obtain ⟨p,ph,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,(mem_sift.mp (hw p ph).2.2.1).1⟩
  · intro p ph q qh he
    exact hz ph qh (Nat.succ.inj he)
  intro i hi
  obtain ⟨p,ph,rfl⟩ := mem_image.mp hi
  obtain ⟨ht,hn,hs,hd,hc⟩ := hw p ph
  have := hc 1 (by simp)
  refine ⟨by omega, ?_, ⟨p,ph,(hp p ph).1,(hp p ph).2,ht,hn,hd⟩,hc⟩
  intro q hq ho hb hdiv
  apply (mem_sift.mp hs).2 q hq ho hb
  rw [add_zero]
  exact (Nat.modEq_iff_dvd' (by omega : 2^(z p+1) ≤ n)).mpr hdiv

theorem swap_exclusion {P : Finset ℕ} {n L b B : ℕ}
    (hw : PairBlockers n L b B P) :
    ∃ z : ℕ → ℕ × ℕ, (∀ p ∈ P, p^2 ∣ n-pairShift (z p)) ∧
      ∀ p ∈ P, ∀ q ∈ P, z p = (z q).swap → p = q := by
  obtain ⟨_,z,hz,h⟩ := hw
  refine ⟨z, fun p ph => (h p ph).2.2.1, ?_⟩
  intro p ph q qh he
  apply hz ph qh
  simp [he, pairShift, add_comm]

theorem half_target {n p L : ℕ} (ho : Odd n) (hp : Odd p) (z : ℕ × ℕ) :
    z ∈ pairHits L p (pairTarget n p) ↔ z.1 < L ∧ z.2 < L ∧ pairShift z ≡ n [MOD p^2] := by
  rw [pairHits,mem_filter,mem_product,mem_range,mem_range,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have h (a : ℕ) : a ≡ pairTarget n p [MOD p^2] ↔ 2*a ≡ n [MOD p^2] := by
    constructor
    · intro he
      have h := he.mul_left 2
      rw [pairTarget,Nat.mul_div_cancel' (ho.add_odd hp.pow).two_dvd] at h
      exact Nat.modEq_add_modulus_iff.mp h
    intro he
    apply Nat.ModEq.cancel_left_of_coprime hp.pow.coprime_two_right
    rw [pairTarget,Nat.mul_div_cancel' (ho.add_odd hp.pow).two_dvd]
    exact Nat.modEq_add_modulus_iff.mpr he
  rw [h,mul_add,← pow_succ',← pow_succ']
  rfl

private theorem six : squareOrder 3 = 6 := by
  apply le_antisymm (Nat.le_of_dvd (by decide) (squareOrder_dvd Nat.prime_three (by decide)))
  by_contra! h
  have hl : ∀ i : Fin 6, i.val = 0 ∨ ¬ 9 ∣ 2^i.val-1 := by decide +kernel
  exact (hl ⟨_,h⟩).elim (squareOrder_pos Nat.prime_three (by decide)).ne'
    (fun e => e ((order_dvd_mersenne (3^2) _).mp (dvd_refl _)))

theorem short_tight :
    ((hitClass 3 3 0).card : ℚ) = 2*3*(1 / squareOrder 3) ∧
    (1:ℚ) > 2*2*(1 / squareOrder 3) ∧ (hitClass 2 3 0).card = 1 := by
  unfold hitClass
  rw [six]
  decide +kernel

theorem incomplete_unrelated (P S : Finset ℕ) (c : ℕ → ℕ)
    (h : ∀ i < 13, i ∈ S ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p]) :
    10 ≤ S.card + ∑ p ∈ P \ {3}, (hitClass 13 p (c p)).card := by
  have hp : OddPrimes {3} := by simp [OddPrimes]; decide
  have hl := count_lift_range hp c h
  have hD : coverPeriod {3} = 6 := by simpa [coverPeriod, squareOrder] using six
  have hh : (hitClass 6 3 (c 3)).card ≤ 1 := by
    have h := hitClass_bound (L:=6) (squareOrder_pos Nat.prime_three (by decide)) (c 3) (by rw [six])
    rw [six] at h
    norm_num at h
    exact h
  rw [missed, hD, singleton_biUnion] at hl
  have hx := card_le_card_sdiff_add_card (s := range 6) (t := hitClass 6 3 (c 3))
  rw [card_range] at hx
  omega

private theorem no_low {p : ℕ} (hp : p.Prime) (ho : Odd p) (ht : squareOrder p ≤ 4) : False := by
  have ht' := squareOrder_pos hp ho
  have h1 := Nat.one_lt_pow ht'.ne' (by decide : 1 < (2:ℕ))
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1)
    ((order_dvd_mersenne (p^2) _).mp (dvd_refl (squareOrder p)))
  have h3 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht
  have h4 : p^2 ≤ 15 := by omega
  have h5 : p < 4 := by nlinarith
  have hp' : p = 3 := by have := hp.one_lt; have := Nat.odd_iff.mp ho; omega
  rw [hp',six] at ht
  omega

theorem divisor_blocker :
    PairBlockers 1685 (2^3) 0 8 {5} ∧ 5 ∣ (1685:ℕ) ∧ 5 ∣ pairTarget 1685 5 ∧
      ¬PairWitnesses 1685 2 0 8 0 0 {5} := by
  have ht : 8 < squareOrder 5 := by
    by_contra! h
    have aux : ∀ i : Fin 9, i.val = 0 ∨ ¬ 25 ∣ 2^i.val-1 := by decide +kernel
    exact (aux ⟨_,Nat.lt_succ_of_le h⟩).elim (squareOrder_pos (p:=5) (by decide) (by decide)).ne'
      (fun e => e ((order_dvd_mersenne (5^2) _).mp (dvd_refl _)))
  have aux (d : ℕ) (hd : d^2 ∣ 1675) : d = 1 ∨ d = 5 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 1675) hd
    have h0 : d < 41 := by nlinarith
    have hh : ∀ i : Fin 41, i.val^2 ∣ 1675 → i.val = 1 ∨ i.val = 5 := by decide +kernel
    exact hh ⟨d,h0⟩ hd
  refine ⟨⟨?_,fun _ => (0,2),?_,?_⟩,by decide,by decide,?_⟩
  · intro p ph
    rw [mem_singleton.mp ph]
    decide
  · intro p ph q qh _
    exact (mem_singleton.mp ph).trans (mem_singleton.mp qh).symm
  · intro p ph
    rw [mem_singleton.mp ph]
    refine ⟨ht,mem_filter.mpr ⟨by decide,mem_sift.mpr ⟨by decide,?_⟩⟩,by decide,?_⟩
    · intro q hq _ hb he
      have hd := (Nat.modEq_iff_dvd' (by decide : 2^(0+1) + 2^(2+1) ≤ 1685)).mp he
      rcases aux q hd with h|rfl
      · exact hq.ne_one h
      exact ht.not_ge hb
    intro d hd
    rcases aux d hd with rfl|rfl <;> decide
  intro h
  exact (h.2 5 (by simp)).1 (by decide)

theorem high_example : PairWitnesses 367 1 0 1 10 9 {11} := by
  have hp : Nat.Prime 11 := by decide
  have ho : Odd 11 := by decide
  have ht : 9 < orderOf (2 : ZMod 11) := by
    by_contra! h
    have aux : ∀ i : Fin 10, i.val = 0 ∨ ¬ 11 ∣ 2^i.val-1 := by decide +kernel
    have hpos := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (by decide)
    exact (aux ⟨_,Nat.lt_succ_of_le h⟩).elim hpos.ne'
      (fun e => e ((order_dvd_mersenne 11 _).mp (dvd_refl _)))
  refine ⟨⟨?_,fun _ => (0,0),?_,?_⟩,?_⟩
  · intro p ph
    rw [mem_singleton.mp ph]
    exact ⟨hp,ho⟩
  · intro p ph q qh _
    exact (mem_singleton.mp ph).trans (mem_singleton.mp qh).symm
  · intro p ph
    rw [mem_singleton.mp ph]
    refine ⟨lt_of_not_ge (fun h => no_low hp ho (h.trans (by decide))),
      mem_filter.mpr ⟨by decide,mem_sift.mpr ⟨by decide,?_⟩⟩,by decide,?_⟩
    · exact fun _ h1 h2 h3 => (no_low h1 h2 (h3.trans (by decide))).elim
    intro d hd
    change d^2 ∣ 363 at hd
    have hh := Nat.le_of_dvd (by decide : 0 < 363) hd
    have h0 : d < 20 := by nlinarith
    have aux : ∀ i : Fin 20, i.val^2 ∣ 363 → i.val^2 < 363 := by decide +kernel
    simp only [one_pow,mul_one,one_mul,pow_zero]
    exact aux ⟨d,h0⟩ hd
  intro p ph
  rw [mem_singleton.mp ph]
  exact ⟨by decide,by decide,by decide,ht⟩

theorem swapped_candidates :
    (3:ℕ)^2 ∣ 1581-pairShift (0,1) ∧ (5:ℕ)^2 ∣ 1581-pairShift (1,0) ∧
      ¬PairBlockers 1581 2 0 4 {3,5} := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨_,z,hz,h⟩
  have hs : ∀ p ∈ ({3,5}:Finset ℕ), pairShift (z p) = 6 := by
    intro p ph
    obtain ⟨_,hm,hd,_⟩ := h p ph
    have aux : ∀ p ∈ ({3,5}:Finset ℕ), ∀ u ∈ range 2 ×ˢ range 2,
        p^2 ∣ 1581-pairShift u → pairShift u = 6 := by decide +kernel
    exact aux p ph (z p) (mem_filter.mp hm).1 hd
  exact (by decide : (3:ℕ) ≠ 5)
    (hz (by simp) (by simp) ((hs 3 (by simp)).trans (hs 5 (by simp)).symm))

theorem numerical_budget (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ u v : ℕ, 312000*(162+v^2+4*u) ≤ m.log2 →
      ∀ n : ℕ, Odd n → 2^(m^3) ≤ n → n ≤ 2^(64*m^3) → ¬Two n →
      m^6 ≤ 3*(activeWieferichPairs n (m^3) b (m^3)).card ∨
        ∃ P, PairWitnesses n m b (m^3) u v P ∧ m^4 ≤ 78*P.card := by
  filter_upwards [pair_failure_budget (by norm_num : (0:ℚ) < 1/3000) b 1 (by decide),
    eventually_ge_atTop 1] with m h hm
  intro u v hD n ho hn hu hno
  have hd : (↑((162+v^2+4*u)*26:ℕ):ℚ) ≤ 1/3000/4*m.log2 := by
    have h1 : (312000:ℚ)*(162+v^2+4*u) ≤ m.log2 := by exact_mod_cast hD
    push_cast
    linarith only [h1]
  obtain ⟨P,hp,hc⟩ := h u v hd n ho hn hu hno
  rw [one_mul] at hp hc
  by_cases h' : m^6 ≤ 3*(activeWieferichPairs n (m^3) b (m^3)).card
  · exact Or.inl h'
  refine Or.inr ⟨P,hp,?_⟩
  have h1 : (3:ℚ)*(activeWieferichPairs n (m^3) b (m^3)).card < (m:ℚ)^6 :=
    by exact_mod_cast (lt_of_not_ge h')
  have hm0 : (0:ℚ) < m := by exact_mod_cast hm
  apply Nat.cast_le (α:=ℚ) |>.mp
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (m:ℚ)^2)
  push_cast
  linarith only [hc,h1]

theorem sharp_constants :
    1/8 - ((45:ℚ)/364 + 1/1755 + 46/65536) = 41029/402554880 ∧
    (667:ℚ)/1000 - 1/3000 - 1/8 = 26/48 ∧
    48*(257:ℕ)^4 ≤ 49*256^4 ∧ 257^3 < 2*(256:ℕ)^3 := by
  decide +kernel

theorem matching_readback {P : Finset ℕ} {n T A : ℕ} (hw : SquareMatching n T A P) :
    ∃ r : ℕ → ℕ, Set.InjOn r P ∧ ∀ p ∈ P, p.Prime ∧ Odd p ∧ 0 < r p ∧
      (∃ i ∈ Icc 1 T, ∃ j ∈ Icc 1 T, n = r p + 2^i + 2^j) ∧
      (∃ k, r p = p^2*k ∧ A*T^2 < k) ∧
      ∀ d k : ℕ, r p = d^2*k → A*T^2 < k := by
  obtain ⟨hp,z,hz,h⟩ := hw
  have hlt (p : ℕ) (ph : p ∈ P) : pairShift (z p) < n := by
    have := (h _ ph).2.2 1 (by simp)
    omega
  refine ⟨fun p => n-pairShift (z p),?_,?_⟩
  · intro p ph q qh he
    have h1 := hlt _ ph
    have h2 := hlt _ qh
    apply hz ph qh
    change pairShift (z p) = pairShift (z q)
    change n-pairShift (z p) = n-pairShift (z q) at he
    omega
  intro p ph
  obtain ⟨hm,hd,hc⟩ := h p ph
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  have ha (d k : ℕ) (he : n-pairShift (z p) = d^2*k) : A*T^2 < k := by
    have ht := hc d ⟨k,he⟩
    rw [he, mul_comm (d^2) k] at ht
    exact lt_of_not_ge fun hn => ht.not_ge (Nat.mul_le_mul_right _ hn)
  obtain ⟨k,hk⟩ := hd
  refine ⟨(hp p ph).1,(hp p ph).2,Nat.sub_pos_of_lt (hlt p ph),
    ⟨_,mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩,
      _,mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hj⟩,?_⟩,⟨k,hk,ha _ _ hk⟩,ha⟩
  rw [add_assoc]
  exact (Nat.sub_add_cancel (hlt p ph).le).symm

theorem labels_disjoint {P W : Finset ℕ} {n m b B u v : ℕ}
    (h1 : LowWitnesses n (m^3) b B W) (h2 : PairWitnesses n m b B u v P) :
    Disjoint W P ∧
      ∃ X Y : Finset ℕ, X.card = W.card ∧ Y.card = P.card ∧ Disjoint X Y ∧
        (∀ x ∈ X, ∃ p ∈ W, p^2 ∣ n-x) ∧ (∀ y ∈ Y, ∃ p ∈ P, p^2 ∣ n-y) := by
  obtain ⟨z,hz,h⟩ := h1
  obtain ⟨⟨_,w,hw,hp⟩,_⟩ := h2
  refine ⟨disjoint_left.mpr fun p a b => (hp p b).1.not_ge (h p a).2.1,
    W.image (fun p => pairShift (z p)),P.image (fun p => pairShift (w p)),
    card_image_of_injOn hz,card_image_of_injOn hw,disjoint_left.mpr ?_,?_,?_⟩
  · intro x hx hy
    obtain ⟨p,ph,rfl⟩ := mem_image.mp hx
    obtain ⟨q,qh,he⟩ := mem_image.mp hy
    obtain ⟨hw',ht,hs,hd⟩ := h p ph
    have hlt := (mem_activeWieferichPairs.mp hs).2.2.1
    have hf := (mem_sift.mp (mem_filter.mp (hp q qh).2.1).2).2 p hw'.1 hw'.2.1 ht
    exact hf (he.symm ▸ ((Nat.modEq_iff_dvd' hlt.le).mpr hd) : pairShift (w q) ≡ n [MOD p^2])
  · intro x hx
    obtain ⟨p,ph,rfl⟩ := mem_image.mp hx
    exact ⟨p,ph,(h p ph).2.2.2⟩
  intro x hx
  obtain ⟨p,ph,rfl⟩ := mem_image.mp hx
  exact ⟨p,ph,(hp p ph).2.2.1⟩

theorem concrete_low : LowWitnesses (4+3*1093^2) 1 0 364 {1093} := by
  have hw : Wieferich 1093 := (wieferich_iff (p:=1093) (by decide +kernel) (Nat.odd_iff.mpr (by decide))).mpr (by
    rw [known_square_orders.1]
    decide)
  refine ⟨fun _ => (0,0), ?_, ?_⟩
  · intro p ph q qh _
    exact (mem_singleton.mp ph).trans (mem_singleton.mp qh).symm
  intro p ph
  rw [mem_singleton.mp ph]
  refine ⟨hw,known_square_orders.1.le,mem_activeWieferichPairs.mpr
    ⟨by decide,by decide,by decide,⟨1093,hw,known_square_orders.1.le,by decide⟩,?_⟩,by decide⟩
  intro d hd
  change d^2 ∣ 3*1093^2 at hd
  have hle := Nat.le_of_dvd (by decide : 0 < (3:ℕ)*1093^2) hd
  have hn : d^2 ≠ 3*1093^2 := by
    intro h
    have hm := congrArg (fun x : ℕ => x%4) h
    change d^2%4 = 3 at hm
    rw [Nat.pow_mod] at hm
    have he : d%4 = 0 ∨ d%4 = 1 ∨ d%4 = 2 ∨ d%4 = 3 := by omega
    rcases he with he|he|he|he <;> rw [he] at hm <;> contradiction
  rw [show 1^2*2^0*d^2 = d^2 by ring]
  exact lt_of_le_of_ne hle hn

private theorem log_eventual (k : ℕ) : ∀ᶠ n : ℕ in atTop, k ≤ n.log2.log2 := by
  filter_upwards [eventually_ge_atTop (2^(2^k))] with n hn
  have hp := (Nat.two_pow_pos _).trans_le hn
  have h := (Nat.le_log2 hp.ne').mpr hn
  exact (Nat.le_log2 ((Nat.two_pow_pos _).trans_le h).ne').mpr h

theorem growing_cutoffs (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, Odd n → ¬ Two n →
      let T := n.log2
      let H := T.log2
      (∃ W, SquareMatching n T A W ∧ 45 ≤ W.card ∧
        ∀ p ∈ W, Wieferich p ∧ 100000 < p ∧ squareOrder p ≤ 2*(A+1)*T) ∨
      ∃ P, SquareMatching n T A P ∧ T^4 ≤ (49*P.card)^3 ∧
        ∀ p ∈ P, ¬p ∣ n ∧ A*T < squareOrder p ∧ (H/64000000)^3*T^4 < p^3 ∧
          (H/16000000).sqrt^3*T^2 < orderOf (2 : ZMod p)^3 := by
  filter_upwards [pair_failure_all_odd A,log_eventual 1296000000] with n h hn
  intro ho hno
  rcases h ho hno with h|h
  · exact Or.inl h
  refine Or.inr (h _ _ ?_)
  have hs := Nat.sqrt_le' (n.log2.log2/16000000)
  omega

end Checks.Witnesses

open Erdos11 Finset Filter Erdos11.ExpSieve
open scoped Classical
namespace Checks.Positive

theorem endpoint :
    ∃ c : ℚ, 0 < c ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, Odd n → ¬Two n →
      let T := n.log2
      (∃ W, SquareMatching n T A W ∧ 1821 ≤ W.card ∧
        ∀ p ∈ W, Wieferich p ∧ squareOrder p ≤ 2*(A+1)*T) ∨
      ∃ P, SquareMatching n T A P ∧ c*(T:ℚ)^4 ≤ (P.card:ℚ)^3 ∧ ∀ p ∈ P,
        ¬p ∣ n ∧ A*T < squareOrder p ∧ A^3*T^4 < p^3 ∧
        A^3*T^2 < orderOf (2 : ZMod p)^3 :=
  pair_many_all (K:=1820) (by decide)

theorem endpoint_window {P : Finset ℕ} {L C : ℕ}
    (hp : OddPrimes P) (hw : (P.filter Wieferich).card ≤ 1657)
    (hb : ∀ p ∈ P, squareOrder p ≤ C*L) (hl : capLength 1657 C ≤ L) :
    LocalWindow P L (capGap 1657) :=
  WieferichCap.windows hp (fun _ h h' =>
    (card_le_card (fun p ph => mem_filter.mpr ⟨h ph,h' p ph⟩)).trans hw) hb hl

theorem remove_known {n T A : ℕ} {W : Finset ℕ} (h : SquareMatching n T A W)
    (hc : 1658 ≤ W.card)
    (hw : ∀ p ∈ W, Wieferich p ∧ squareOrder p ≤ 2*(A+1)*T) :
    ∃ Q, SquareMatching n T A Q ∧ 1656 ≤ Q.card ∧
      ∀ p ∈ Q, 100000 < p ∧ Wieferich p ∧ squareOrder p ≤ 2*(A+1)*T := by
  let Q := (W.erase 1093).erase 3511
  have hs : Q ⊆ W := (erase_subset ..).trans (erase_subset ..)
  obtain ⟨hp,z,hz,hval⟩ := h
  refine ⟨Q,⟨fun p ph => hp p (hs ph),z,hz.mono hs,fun p ph => hval p (hs ph)⟩,?_,?_⟩
  · have he : W.card-1 ≤ (W.erase 1093).card := pred_card_le_card_erase
    have he' : (W.erase 1093).card-1 ≤ Q.card := pred_card_le_card_erase
    omega
  intro p ph
  obtain ⟨h2,ph'⟩ := mem_erase.mp ph
  obtain ⟨h1,hp⟩ := mem_erase.mp ph'
  exact ⟨wieferich_gt (hw p hp).1 h1 h2,hw p hp⟩

theorem w1 : Wieferich 1093 := ⟨by decide +kernel,by decide,by decide +kernel⟩

theorem bare_but_inactive :
    Wieferich 1093 ∧ squareOrder 1093 ≤ 364 ∧
    1093^2 ∣ (4+1093^2)-pairShift (0,0) ∧
    ¬LowWitnesses (4+1093^2) 1 0 364 {1093} := by
  refine ⟨w1,known_square_orders.1.le,by decide,?_⟩
  rintro ⟨z,_,h⟩
  obtain ⟨_,_,hm,hd⟩ := h 1093 (mem_singleton_self _)
  obtain ⟨hi,hj,_,_,hc⟩ := mem_activeWieferichPairs.mp hm
  have he : z 1093 = (0,0) := Prod.ext (by simp; omega) (by simp; omega)
  have hv := hc 1093 hd
  rw [he] at hv
  exact (by decide : ¬(1:ℕ)^2*2^0*1093^2 < (4+1093^2)-pairShift (0,0)) hv

theorem short_window_fails {d : ℚ} (hd : 0 < d) : ¬ LocalWindow {3} 1 d := by
  intro h
  have hn : ¬ExponentCover {3} (fun _ => 0) := by
    intro hc
    obtain ⟨p,hp,he⟩ := hc 1
    obtain rfl := mem_singleton.mp hp
    exact (by decide : ¬2^1 ≡ 2^0 [MOD 3^2])
      ((pow_two_modEq_iff (by decide : Nat.Prime 3) (by decide) 1 0).mpr he)
  have hf := h {3} (Subset.refl _) (fun _ => 0) hn ∅ (by
    intro i hi
    have h0 : i = 0 := by omega
    exact Or.inr ⟨3,mem_singleton_self _,h0 ▸ Nat.ModEq.refl _⟩)
  norm_num at hf
  exact hd.not_ge hf

theorem forced_at_three :
    Structured {3} (fun i => if i = 3 then 6 else 3) ∧
      survivors 6 {1,2,3} (fun i => if i = 3 then 6 else 3) id = {0} ∧
      factor {3} = (1:ℚ)/6 * 2^2 := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro p ph
  obtain rfl := mem_singleton.mp ph
  decide

theorem no_incremental_half :
    let m := fun i => 2^(i+1)
    let c := fun i => 2^i-1
    (survivors 16 {1,2,3} m c).card = 9 ∧ (survivors 16 {0,1,2,3} m c).card = 1 := by
  decide +kernel

theorem exponent_endpoint :
    gapExponent 0 = 16 ∧ gapExponent 1657 = 1683 := by decide +kernel

theorem endpoint_floor {P : Finset ℕ} (hp : OddPrimes P) (hw : WieferichCap P 1657)
    {c : ℕ → ℕ} (hc : ¬ExponentCover P c) : 1/(2:ℚ)^1680 ≤ gap P c := by
  have h := gap_of_cap hp hw ((gap_pos_iff_not_cover hp c).mpr hc)
  rw [exponent_endpoint.2] at h
  exact le_trans (by decide +kernel) h

theorem cutoff_check :
    coverCheck 0 248 = false ∧ coverCheck 1 1820 = false ∧ coverCheck 6 2700 = false := by
  decide +kernel

end Checks.Positive

open Finset Filter Erdos11
open scoped Classical

namespace Checks.Single

theorem budget_slack :
    667/1000 - ((248+351/33)/390 + 1/364 + 1/1755) - 19/100000000 -
      1/1951 = (189036137:ℚ)/5272967700000000 ∧
    667/1000 - ((248+351/33)/390 + 1/364 + 1/1755) - 19/100000000 <
      (1:ℚ)/1950 ∧
    667/1000 - ((249+351/33)/390 + 1/364 + 1/1755) < (0:ℚ) := by
  norm_num

theorem cutoff_shift :
    (100000001:ℕ)/100000000*11 = 11 ∧
    (99999999:ℕ)/100000000*11 = 0 ∧
    (99999999:ℕ)*11/100000000 = 10 := by decide

theorem low_endpoints :
    SingleLow (3*1093^2+2) 1 1 364 {1093} ∧
    ¬SingleLow (3*1093^2+2) 1 1 363 {1093} ∧
    ¬SingleLow (2*1093^2+2) 1 1 364 {1093} ∧
    ¬SingleLow 1 1 1 364 {1093} := by
  have hw : Wieferich 1093 := ⟨by decide +kernel,by decide,by decide +kernel⟩
  refine ⟨⟨fun _ => 0,?_,?_⟩,?_,?_,?_⟩
  · intro p ph q qh _
    exact (mem_singleton.mp ph).trans (mem_singleton.mp qh).symm
  · intro p ph
    rw [mem_singleton.mp ph]
    refine ⟨hw,known_square_orders.1.le,by decide,by decide,?_⟩
    intro d hd
    change d^2 ∣ 3*1093^2 at hd
    have hn : ¬3 ∣ d := by
      intro h
      have hx := (pow_dvd_pow_of_dvd h 2).trans hd
      exact (by decide : ¬3^2 ∣ (3:ℕ)*1093^2) hx
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.pow_left 2
    have hu := Nat.le_of_dvd (by decide : (0:ℕ) < 1093^2) (hc.dvd_of_dvd_mul_left hd)
    norm_num at hu ⊢
    omega
  · rintro ⟨_,_,h⟩
    have hu := (h 1093 (by simp)).2.1
    rw [known_square_orders.1] at hu
    omega
  · rintro ⟨i,_,h⟩
    obtain ⟨_,_,hi,hd,hc⟩ := h 1093 (by simp)
    have hm := hc 1093 hd
    rw [show i 1093 = 0 by omega] at hm
    exact (by decide : ¬1*2^1*1093^2 < (2:ℕ)*1093^2+2-2^(0+1)) hm
  rintro ⟨i,_,h⟩
  obtain ⟨_,_,hi,_,hc⟩ := h 1093 (by simp)
  have hm := hc 1 (by simp)
  rw [show i 1093 = 0 from Nat.lt_one_iff.mp hi] at hm
  exact (by decide : ¬1*2^1*1^2 < (1:ℕ)-2^(0+1)) hm

theorem distinct_budget {n L b B : ℕ} {W P : Finset ℕ}
    (hw : SingleLow n L b B W) (hp : SingleBlockers n L b B P) :
    Disjoint W P ∧ W.card + P.card ≤ L := by
  obtain ⟨i,hi,hw⟩ := hw
  obtain ⟨_,j,hj,hp⟩ := hp
  refine ⟨disjoint_left.mpr (fun p wp pp => (hp p pp).1.not_ge (hw p wp).2.1),?_⟩
  have hdis : Disjoint (W.image i) (P.image j) := by
    refine disjoint_left.mpr ?_
    intro k kw kp
    obtain ⟨p,wp,rfl⟩ := mem_image.mp kw
    obtain ⟨q,pp,he⟩ := mem_image.mp kp
    obtain ⟨⟨hpr,ho,_⟩,ht,_,hd,hc⟩ := hw p wp
    have hs := (hp q pp).2.2.1
    rw [he] at hs
    have := hc 1 (by simp)
    exact (mem_sift.mp hs).2 p hpr ho ht
      ((Nat.modEq_iff_dvd' (by omega : 2^(i p+1)+0 ≤ n)).mpr hd)
  have hsub : W.image i ∪ P.image j ⊆ range L := by
    intro k hk
    rcases mem_union.mp hk with h|h
    · obtain ⟨p,ph,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (hw p ph).2.2.1
    obtain ⟨p,ph,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (mem_sift.mp (hp p ph).2.2.1).1
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdis,card_image_of_injOn hi,card_image_of_injOn hj,card_range] at this

end Checks.Single

open Finset Erdos11 Erdos11.TupleGrowth
open scoped Classical
namespace Checks.Periods

theorem corrected_total :
    let s := 364*(8*(667/1000:ℚ)-2629/3360+3/16+∑ p ∈ Diagonal.audited, Diagonal.tagLoss p)
    1820291/1000 < s ∧ s < 1820292/1000 ∧
      1445 < (7*s-1176)/8 ∧ (7*s-1176)/8 < 1446 := by
  decide +kernel

theorem separated_cap {P : Finset ℕ} {r : ℕ → ℕ} {k K : ℕ}
    (hp : OddPrimes P) (hw : WieferichCap P K) (hc : tupleCover (k+2) P r) : 1821 ≤ K := by
  have ht := tuple_cover_mono hp hc (by omega : 1 ≤ k+1)
  obtain ⟨W,hs,hb,hh⟩ := pair_cover_tag_loss hp (tuple_two_iff.mp ht)
  exact hb.trans (hw W hs hh)

theorem no_capped_pair (k K : ℕ) (h : K ≤ 1820) : coverCheck (k+1) K = false := by
  cases he : coverCheck (k+1) K with
  | false => rfl
  | true =>
    obtain ⟨P,hp,hw,r,hc⟩ := (coverCheck_eq_true _ _).mp he
    exact ((separated_cap hp hw hc).not_gt (Nat.lt_succ_of_le h)).elim

theorem cutoff {a : ℕ} (ha : Odd a) :
    ∃ t : ℕ, Two (a + (10:ℕ)^18203*t) := by
  by_contra! h
  exact (lt_irrefl _) (pair_step_gt_18203 (by positivity) ha h)

theorem two_adic_case :
    periodBits 1 = 0 ∧ periodCost 3 = 1 ∧ periodBits 3 = 2 ∧
      periodBits 256 = 8 ∧ periodCost 256 = 8 ∧ 2*3 = 3*2^periodCost 3 ∧
      periodEnvelope 0 = 1 ∧ periodEnvelope 1 = 2 ∧ periodEnvelope 2 = 12 ∧
      3 ∈ allowedPeriods 125 ∧ 3 ∉ allowedPeriods 124 := by
  decide +kernel

theorem zero_width : periodTable 1 0 0 1 ∧ ¬ periodTable 1 0 1 1 := by
  decide +kernel

theorem zero_cap (k n : ℕ) : ¬Obstructed k 0 n := by
  intro h
  have h1 := h.lower.1
  split at h1 <;> omega

theorem converse_fails : ¬One 1 ∧ ¬Obstructed 0 0 1 := by
  refine ⟨?_,zero_cap _ _⟩
  rintro ⟨k,l,hk,h⟩
  have hpos := Nat.two_pow_pos l
  have : k ≠ 0 := hk.ne_zero
  omega

theorem vacuous_empty : ¬tupleCover 1 ∅ (fun _ => 1) := by
  intro h
  obtain ⟨p,ph,_⟩ := h (fun _ => 0)
  exact notMem_empty _ ph

theorem empty_tuple : tupleCover 0 {3} (fun _ => 9) := by
  intro e
  exact ⟨3,mem_singleton_self _,by simp [powerSum]; decide⟩

theorem pair_period {K k n : ℕ} (h : Obstructed (k+1) K n) :
    ∃ D ∈ allowedPeriods K, periodBits D + 1446 ≤ K ∧ D*2^1446 ≤ 2^K := by
  obtain ⟨P,hp,hw,hc,hd,_⟩ := h.minimal
  have hh := minimal_cover_period_saving hp hw hc
  rw [ite_eq_right (Nat.succ_ne_zero k)] at hh
  exact ⟨coverPeriod P,hd,pair_period_bits hp hw hc,hh⟩

theorem anchors :
    blockSize 0 3 = 1 ∧ blockSize 3 3 = 42 ∧ blockSize 10 3 = 1351 ∧
    blockSize 16 16 = 2448023843 ∧ (23:ℕ)^418 < 2^1891 := by
  decide +kernel

theorem positive_needed :
    OddPrimes {3} ∧ (∀ p ∈ ({3} : Finset ℕ), ∃ t ∈ ({0} : Finset ℕ), squareOrder p ∣ t) ∧
      ¬ 2*(∑ p ∈ ({3} : Finset ℕ), p.log2) ≤ ∑ t ∈ ({0} : Finset ℕ), t := by
  refine ⟨?_,fun _ _ => ⟨0,mem_singleton_self _,dvd_zero _⟩,by decide +kernel⟩
  intro p ph
  rw [mem_singleton.mp ph]
  decide

theorem zero_cutoff :
    4*(∑ p ∈ (∅ : Finset ℕ), p.log2) + 0/2*(0/2+1) ≤ 0*(0+1) :=
  compressed_order_cost (by simp [OddPrimes]) (by simp)

theorem nineteenth {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : tupleCover (19+1) P r) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p ∧ 67108864 ≤ p) ∧
      2103734603584 < W.card :=
  growth (n:=1) hp hc (by decide)

theorem first_23 {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : tupleCover (6107+1) P r) :
    ∃ W ⊆ P, 23 < 2*W.card ∧ ∀ p ∈ W,
      Wieferich p ∧ 100000 < p ∧ 23 ≤ p ∧ 736 < squareOrder p^2 :=
  growth_orders (k:=6107) hp hc

theorem arity_offset {k K n : ℕ} (h : Obstructed (6107+k) K n) :
    23^(k+1) < K := by
  obtain ⟨P,hp,hw,hc⟩ := h
  simpa only [show 6107+k-6106=k+1 by omega] using cap_growth hp hw hc

theorem specific_period_check :
    ¬periodSearch 0 0 ∧ coverCheck 1 1820 = false ∧
      modulusEnvelope 122 = 1 ∧ modulusEnvelope 124 = 3 := by
  decide +kernel

end Checks.Periods

open Finset Erdos11
open scoped Classical
namespace Checks.Growing

theorem lower_edge {P : Finset ℕ} {L : ℕ} (hp : OddPrimes P)
    (hw : WieferichCap P 0) (hL : 2^1955 ≤ L)
    (ht : ∀ p ∈ P, ¬Wieferich p → (squareOrder p)^60 ≤ L^89) :
    LocalWindow P L (1/(2:ℚ)^18) := by
  have hl : sieveLength 1 ≤ L := by
    rw [sieveLength,show Nat.log2 1 = 0 by decide,show 91*1+85*0+1864 = (1955:ℕ) by decide]
    exact hL
  have h := WieferichCap.power_windows hp hw (by decide : 0 < 1) hl ht
  rw [sieveGap,show Nat.log2 1 = 0 by decide,show 1+0+17 = (18:ℕ) by decide] at h
  exact h

theorem cofactor_edge : Screened 11 0 2 ∧ ¬Screened 11 1 2 := by
  constructor
  · intro d _
    simp
  intro h
  exact (by decide : ¬1*3^2 < (11:ℕ)-2) (h 3 (by decide))

theorem shift_edge : pairShifts 3 = {4,6,8,10,12,16} ∧
    pairShift (0,2) = pairShift (2,0) ∧ pairShift (0,0) ≠ pairShift (0,1) := by
  decide +kernel

theorem first_match : ∃ P, ShiftMatching 11 0 {2} P ∧ 0 < P.card := by
  have hs : ∀ t ∈ ({2} : Finset ℕ), 2 ∣ t ∧ t < 11 ∧ ¬Squarefree (11-t) := by
    intro t th
    obtain rfl := mem_singleton.mp th
    exact ⟨by decide,by decide,fun h => Nat.squarefree_iff_prime_squarefree.mp h 3 (by decide) (by decide)⟩
  obtain ⟨P,hp,hc⟩ := shift_assignment (n:=11) (by decide) 0 hs
  obtain ⟨p,ph,_⟩ := hc 2 (mem_singleton_self _) cofactor_edge.1
  exact ⟨P,hp,card_pos.mpr ⟨p,ph⟩⟩

theorem cap_edge (n : ℕ) : 1 ≤ growthCap n 2 ↔ 2640 ≤ n.log2.log2 :=
  growthCap_ge (by decide : 0 < 2) (by decide : 0 < 1)

theorem square_cost_edge {k : ℕ} (hk : 5 ≤ k) :
    KernelBudget ((2^k)^6) ((2^k)^6/k+1) := by
  apply KernelBudget.dyadic hk
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (Nat.lt_succ_self ((2^k)^6/k)) |>.le.trans_eq (mul_comm ..)

theorem pair_power {n : ℕ} (hn : 2640 ≤ n.log2.log2) (ho : Odd n) (hf : ¬Two n) :
    let N := growthCap n 2
    let x := growthScale n
    let R := (x^60)^2/(4*sieveDen N^2)
    Obstructed 1 (N-1) n ∨ LowMatches n R (x^89) N (pairShifts (x^60)) ∨
      ∃ Q : Finset ℕ, ShiftMatching n R (pairShifts (x^60)) Q ∧ x^78 ≤ 2^21*Q.card ∧
        ∀ p ∈ Q, x^89 < squareOrder p ∧ ¬p ∣ n := by
  intro N x R
  obtain ⟨_,_,hg,_,_⟩ := growth_parameters (by decide : 2 ≤ 2) hn
  have hx : 0 < x := (pow_pos (sieveDen_pos N) 2).trans_le hg
  rcases (growing_alternatives (by decide : 2 ≤ 2) hn ho).2 hf with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨Q,hq,hc,ht⟩ := h.count hx (by decide : 0 < 2) hg
  refine .inr (.inr ⟨Q,hq,?_,fun p ph => ⟨(ht p ph).1,(ht p ph).2.1⟩⟩)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul]
  exact hc

end Checks.Growing

namespace Checks.PrimeRows

open Finset Erdos11.PrimeRows

theorem row_edges : row 4 3 9 3 = range 4 ∧ row 4 3 3 3 = ∅ ∧
    row 4 5 18 3 = {0} ∧ row 4 5 19 3 = {3} := by
  decide +kernel

end Checks.PrimeRows

namespace Checks.Covering

open Erdos11 Finset Filter

theorem endpoints : fermatMass 0 = 0 ∧ fermatMass 3 = 0 ∧
    Width.band 364 = 0 ∧ Width.band 2911 = 0 ∧ Width.band 2912 = 1 := by
  decide +kernel

theorem repeated : ∃ c : ℕ → ℕ, ∀ j : ℕ, ∃ i ∈ range 2, j ≡ c i [MOD 2] := by
  have h : PeriodChain (range 2) (fun _ => 2) := fun _ _ _ _ => .inl dvd_rfl
  apply (h.cover_iff (by decide)).mpr
  norm_num

theorem empty_period {d : ℕ} (hd : 0 < d) {X : Finset ℕ} (hs : X ⊆ range d)
    (h : ∀ n ∈ X, Odd n ∧ ∀ t, ¬One (n+d*t)) (hl : d < 10^1058) : X = ∅ := by
  have h1 := one_residue_rarity hd hs h
  apply card_eq_zero.mp
  by_contra! he
  exact hl.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)).trans h1)

theorem dyadic {a d j : ℕ} (ha : Odd a) (hd : 0 < d) (h : d ∣ 2^(2^j)-1)
    (K B : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => Odd (a+d*i) ∧ powerGrid (a+d*i) K B) N := by
  apply Width.product_density hd ha {2} (fun _ => j) (fun _ => 1) (by simp [Nat.prime_two]) (by simp)
  simpa using h

end Checks.Covering

namespace Checks.PeriodDescent

open Erdos11 Finset Filter

theorem endpoints : AllClasses 1 ∧
    (AllClasses 15 ↔ AllClasses 225) := by
  constructor
  · exact (fermat_classes 0).mpr (by simp [fermatMass])
  exact (allClasses_power (d := 225) (m := 4) (e := 2) (by decide) (by decide) (by decide)).symm

theorem joint {a d J : ℕ} (ha : Odd a) (hd : 0 < d) (hJ : J ≤ 10000)
    (hw : ∀ p : ℕ, Wieferich p → p^2 ∣ d → p ∣ 2^(2^J)-1)
    (K B : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      N ≤ c * countBelow (fun i => jointBinaryRuns (a+2*d*i) K B) N := by
  have h4 : ¬4 ∣ a := fun h => (Nat.not_even_iff_odd.mpr ha)
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h))
  obtain ⟨i,_,hi⟩ := fermat_classes_of_dvd hJ hd hw a ha
  exact (joint_binary_density_iff hd h4).mp ⟨i,hi⟩ K B

theorem at_one : ¬One 1 ∧ One 2 ∧ reflectedPower 1 := by
  refine ⟨?_,⟨1,0,squarefree_one,rfl⟩,⟨1,by decide,squarefree_one⟩⟩
  rintro ⟨k,j,hk,he⟩
  have := Nat.two_pow_pos j
  have := hk.ne_zero
  omega

open Erdos11.PrimeRows in
theorem rows :
    (4,7) ∈ indexedRows {3,5} (fun _ => {0,4}) ∧
    (4,8) ∉ indexedRows {3,5} (fun _ => {0,4}) ∧
    gapResidue 8 (5,2) = 5 := by
  decide +kernel

end Checks.PeriodDescent
