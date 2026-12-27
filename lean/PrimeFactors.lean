module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Find
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PrimeSurface

@[expose] public section
noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R] [IsDomain R]

theorem prime_powers_induction [UniqueFactorizationMonoid R] {P : R → Prop}
    (f : R) (hf : f ≠ 0)
    (h₁ : ∀ a, IsUnit a → P a)
    (hm : ∀ a g m, Prime a → 0 < m → g ≠ 0 → ¬a ∣ g → P g → P (a^m*g)) : P f := by
  induction f using (wellFounded_dvdNotUnit (α := R)).induction with
  | h f ih =>
    by_cases hu : IsUnit f
    · exact h₁ _ hu
    obtain ⟨a,ha,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
    have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp ha
    obtain ⟨g,hg,hn⟩ := (hp.finiteMultiplicity_iff_ne_zero.mpr hf).exists_eq_pow_mul_and_not_dvd
    have hne : g ≠ 0 := by
      intro he
      exact hn (by rw [he]; exact dvd_zero _)
    have hm' : 0 < multiplicity a f := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at hg
      exact hn (hg ▸ hd)
    have hr : DvdNotUnit g f :=
      ⟨hne,_,fun h ↦ hp.not_isUnit ((isUnit_pow_iff hm'.ne').mp h), hg.trans (mul_comm _ _)⟩
    exact hg.symm ▸ hm a g _ hp hm' hne hn (ih g hr hne)

theorem prime_derivative {f : R[X]} (hf : Prime f) (hd : derivative f ≠ 0) :
    IsRelPrime f (derivative f) := by
  apply hf.irreducible.isRelPrime_iff_not_dvd.mpr
  intro h
  have hpos : 0 < f.natDegree := by
    by_contra! he
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)
    exact hd (by rw [hc, derivative_C])
  exact (natDegree_derivative_lt hpos.ne').not_ge (natDegree_le_of_dvd h hd)

omit [IsDomain R] in
theorem product_derivative [DecompositionMonoid R[X]] {f g : R[X]}
    (hf : IsRelPrime f (derivative f)) (hg : IsRelPrime g (derivative g))
    (hfg : IsRelPrime f g) : IsRelPrime (f*g) (derivative (f*g)) := by
  rw [derivative_mul]
  apply IsRelPrime.mul_left
  · exact (hf.mul_right hfg).add_mul_left_right _
  · rw [add_comm]
    exact (hfg.symm.mul_right hg).add_mul_right_right _

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R I : Type*} [CommRing R] [IsDomain R] [Fintype I]

open scoped Classical in
def mass (x y : I → R) (t : I → ℕ) (u : Plane R) :=
  ∑ i, if X ∣ cut (x i) (y i) u then t i else 0

omit [IsDomain R] in
theorem mass_le (x y : I → R) (t : I → ℕ) (u : Plane R) (w : I → ℕ)
    (h : ∀ i, X ∣ cut (x i) (y i) u → t i ≤ w i) :
    mass x y t u ≤ ∑ i, w i := by
  unfold mass
  apply sum_le_sum
  intro i _
  split
  · exact h i ‹_›
  · exact Nat.zero_le _

theorem mass_one (x y : I → R) (t : I → ℕ) : mass x y t 1 = 0 := by
  unfold mass
  exact sum_eq_zero fun _ _ ↦ by
    rw [map_one, ite_eq_right (show ¬(X:R[X]) ∣ 1 from fun h ↦
      (prime_X (R := R)).not_isUnit (isUnit_of_dvd_one h))]

theorem mass_mul (x y : I → R) (t : I → ℕ) (a b : Plane R) :
    mass x y t (a*b) ≤ mass x y t a + mass x y t b := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [map_mul]
  split
  · rename_i h
    rcases prime_X.dvd_or_dvd h with h|h
    · rw [ite_eq_left h]
      exact Nat.le_add_right _ _
    · rw [ite_eq_left h]
      exact Nat.le_add_left _ _
  · exact Nat.zero_le _

open scoped Classical in
def outside (x y : I → R) (t : I → ℕ) (u : Plane R) (i : I) :=
  if X ∣ cut (x i) (y i) u then 0 else t i

omit [IsDomain R] in
theorem mass_total (x y : I → R) (t : I → ℕ) (u : Plane R) :
    ∑ i, t i = (∑ i, outside x y t u i) + mass x y t u := by
  unfold mass outside
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by split <;> simp

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S I J : Type*} [CommRing R] [CommRing S] [Fintype I]

def perimeter (f : Plane R) := f.natDegree + height f

structure Layers (x y : I → R) (t : I → ℕ) (L : J → Plane R →+* S) (c : ℕ)
    (A G H U : Plane R) : Prop where
  divides : G*(H*U) ∣ A
  preserves : ∀ j, L j A = 0 → L j (G*(H*U)) = 0
  regular : IsRelPrime G (derivative G)
  horizontal : H.natDegree = 0
  budget : mass x y t U ≤ c * perimeter A

variable [IsDomain R] [IsDomain S]
variable [UniqueFactorizationMonoid (Plane R)]

omit [IsDomain S] [UniqueFactorizationMonoid (Plane R)] in
theorem perimeter_mul {F A : Plane R} (hf : F ≠ 0) (ha : A ≠ 0) (m : ℕ) :
    perimeter (F^m*A) = m * perimeter F + perimeter A := by
  rw [perimeter, perimeter, perimeter, natDegree_mul (pow_ne_zero _ hf) ha,
    height_mul (pow_ne_zero _ hf) ha, natDegree_pow, height_pow]
  ring

theorem exists_layers (x y : I → R) (t : I → ℕ) (L : J → Plane R →+* S) (c : ℕ)
    {T : Plane R} (ht : T ≠ 0)
    (bad : ∀ (F : Plane R) (m : ℕ) (Q : Plane R), Prime F → 0 < m → 0 < F.natDegree →
      derivative F = 0 → T = F^m*Q → ¬F ∣ Q → mass x y t F ≤ c * (m * perimeter F)) :
    ∃ G H U, Layers x y t L c T G H U := by
  let P (A : Plane R) := ∀ B, T = A*B → IsRelPrime A B → ∃ G H U, Layers x y t L c A G H U
  suffices P T from this 1 (mul_one T).symm (by
    intro d _ hd
    exact isUnit_of_dvd_one hd)
  refine prime_powers_induction T ht ?_ ?_
  · intro A ha B _ _
    refine ⟨1,1,1,?_,?_,?_,natDegree_one,?_⟩
    · simp
    · intro j he
      exact False.elim ((ha.map (L j)).ne_zero he)
    · intro d hd _
      exact isUnit_of_dvd_one hd
    · rw [mass_one]
      exact Nat.zero_le _
  · intro F A m hf hm ha hn ih B he hb
    have hfa : IsRelPrime F A := hf.irreducible.isRelPrime_iff_not_dvd.mpr hn
    have hab : IsRelPrime A B := hb.of_dvd_left (dvd_mul_left _ _)
    have hfb : IsRelPrime F B :=
      hb.of_dvd_left ((dvd_pow_self F hm.ne').trans (dvd_mul_right _ _))
    obtain ⟨G,H,U,w⟩ := ih (F^m*B) (by rw [he]; ac_rfl) (hfa.symm.pow_right.mul_right hab)
    have hd : F*(G*(H*U)) ∣ F^m*A := mul_dvd_mul (dvd_pow_self F hm.ne') w.divides
    have hs : ∀ j, L j (F^m*A) = 0 → L j (F*(G*(H*U))) = 0 := by
      intro j hj
      rw [map_mul, map_pow] at hj
      rw [map_mul]
      rcases mul_eq_zero.mp hj with h|h
      · rw [eq_zero_of_pow_eq_zero h, zero_mul]
      · rw [w.preserves j h, mul_zero]
    have hbud : mass x y t U ≤ c * perimeter (F^m*A) := by
      rw [perimeter_mul hf.ne_zero ha]
      exact w.budget.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    by_cases hdeg : F.natDegree = 0
    · rw [show F*(G*(H*U)) = G*(F*H*U) by ac_rfl] at hd hs
      refine ⟨G,F*H,U,hd,hs,w.regular,?_,hbud⟩
      exact Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by rw [hdeg,w.horizontal]))
    by_cases hder : derivative F = 0
    · rw [show F*(G*(H*U)) = G*(H*(F*U)) by ac_rfl] at hd hs
      refine ⟨G,H,F*U,hd,hs,w.regular,w.horizontal,?_⟩
      have hcost := bad F m (A*B) hf hm (Nat.pos_of_ne_zero hdeg) hder
        (by rw [he, mul_assoc]) (hf.irreducible.isRelPrime_iff_not_dvd.mp (hfa.mul_right hfb))
      rw [perimeter_mul hf.ne_zero ha, mul_add]
      exact (mass_mul _ _ _ _ _).trans (Nat.add_le_add hcost w.budget)
    rw [← mul_assoc F G] at hd hs
    exact ⟨F*G,H,U,hd,hs,product_derivative (prime_derivative hf hder) w.regular
      (hfa.of_dvd_right ((dvd_mul_right _ _).trans w.divides)),w.horizontal,hbud⟩

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R I : Type*} [CommRing R] [IsDomain R] [Fintype I]
variable [StrongRankCondition R] [DecompositionMonoid (Plane R)] [DecompositionMonoid R[X]]

theorem regular_mass (x y : I → R) (hy : Function.Injective y) (t : I → ℕ)
    {G U : Plane R} (hg : G ≠ 0) (hr : IsRelPrime G (derivative G))
    (h : ∀ i, 0 < t i → X^(t i+1) ∣ cut (x i) (y i) (G*U)) :
    ∑ i, t i ≤ 2 * (G.natDegree * height G) + mass x y t U := by
  have hG (i : I) (hi : 0 < outside x y t U i) :
      X^(outside x y t U i+1) ∣ cut (x i) (y i) G := by
    unfold outside at hi ⊢
    split
    · simp_all
    · rename_i hn
      have hd := h i (by simpa only [ite_eq_right hn] using hi)
      rw [map_mul] at hd
      exact (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_right hd
  have h₁ : ∀ i, X^(outside x y t U i) ∣ cut (x i) (y i) G := by
    intro i
    by_cases hi : 0 < outside x y t U i
    · exact (pow_dvd_pow _ (Nat.le_succ _)).trans (hG i hi)
    · rw [Nat.eq_zero_of_le_zero (not_lt.mp hi), pow_zero]
      exact one_dvd _
  have h₂ : ∀ i, X^(outside x y t U i) ∣ cut (x i) (y i) (derivative G) := by
    intro i
    rw [cut_derivative]
    by_cases hi : 0 < outside x y t U i
    · exact order_derivative (hG i hi)
    · rw [Nat.eq_zero_of_le_zero (not_lt.mp hi), pow_zero]
      exact one_dvd _
  rw [mass_total x y t U, two_mul]
  refine Nat.add_le_add_right ((plane_intersections x y hy _ hg hr.symm h₂ h₁).trans ?_) _
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (height_derivative_le _))
    (Nat.mul_le_mul_right _ ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J R : Type*} [CommRing R] [IsDomain R]

theorem small_overlap [DecidableEq J] (s : I → Finset J)
    (h : ∀ {i j}, i ≠ j → (s i ∩ s j).card ≤ 1) (u : Finset I) :
    ∑ i ∈ u, (s i).card ≤ (u.biUnion s).card + u.card^2 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have hinter : (s i ∩ u.biUnion s).card ≤ u.card := by
      rw [inter_biUnion]
      refine card_biUnion_le.trans ?_
      exact (sum_le_sum (f := fun j ↦ (s i ∩ s j).card) (g := fun _ ↦ 1)
        fun j hj ↦ h (fun e ↦ hi (e ▸ hj))).trans (by simp)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi]
    nlinarith [card_union_add_card_inter (s i) (u.biUnion s)]

theorem horizontal_mass [Fintype I] [Fintype J] [DecidableEq J]
    (x y : I → R) (hy : Function.Injective y)
    (t : I → ℕ) (s : I → Finset J) (ht : ∀ i, t i ≤ (s i).card)
    (hs : ∀ {i j}, i ≠ j → (s i ∩ s j).card ≤ 1)
    {H : Plane R} (hH : H ≠ 0) (hd : H.natDegree = 0) :
    mass x y t H ≤ Fintype.card J + (height H)^2 := by
  classical
  let u := univ.filter (fun i ↦ X ∣ cut (x i) (y i) H)
  have hu : u.card ≤ height H := by
    obtain ⟨f,rfl⟩ : ∃ f, H = C f := ⟨_,eq_C_of_natDegree_eq_zero hd⟩
    rw [height_C]
    by_contra! h
    have he : f = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
        (f := fun i : u ↦ y i.val) (fun i j e ↦ Subtype.ext (hy e)) ?_ ?_
      · intro i
        have hh : X ∣ cut (x i.val) (y i.val) (C f) := (mem_filter.mp i.property).2
        rw [cut_C, X_dvd_iff, coeff_C_zero] at hh
        exact hh
      · rwa [Fintype.card_coe]
    exact hH (by rw [he,map_zero])
  unfold mass
  rw [← sum_filter]
  exact (sum_le_sum fun i _ ↦ ht i).trans ((small_overlap s hs u).trans
    (Nat.add_le_add (card_le_univ _) (Nat.pow_le_pow_left hu _)))

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} [Fintype I] [Fintype J] {p d e : ℕ} [Fact p.Prime]

namespace Config

variable (c : Config p I J)

def BadBound (d e : ℕ) (f : Space ℤ) : Prop :=
  ∀ (F : Space (ZMod p)) (m : ℕ) (Q : Space (ZMod p)), Prime F → 0 < m →
    0 < F.natDegree → derivative F = 0 → red p f = F^m*Q → ¬F ∣ Q →
    mass c.px c.py (c.excess d e) F ≤ 8*d * (m * perimeter F)

set_option maxHeartbeats 800000 in
theorem count_surface {f : Space ℤ} (hf : Surface c.a c.b p d e f)
    (hbad : c.BadBound d e f) :
    c.total ≤ 29*d^2 + Fintype.card J + Fintype.card I * (e+1+(d+d)/p) := by
  classical
  let T := red p f
  have ht : T ≠ 0 := hf.red_ne
  have htx : T.natDegree ≤ d+d := (planeMap_deg _ _).trans hf.degree
  have hty : height T ≤ d := (planeMap_height _ _).trans hf.width
  let t := c.excess d e
  obtain ⟨G,H,U,w⟩ := exists_layers c.px c.py t c.family (8*d) ht hbad
  have hd : G ∣ T := (dvd_mul_right _ _).trans w.divides
  have hh : H ∣ T := ((dvd_mul_right _ _).trans (dvd_mul_left _ _)).trans w.divides
  have hg : G ≠ 0 := ne_zero_of_dvd_ne_zero ht hd
  have hn : H ≠ 0 := ne_zero_of_dvd_ne_zero ht hh
  have hs : (straight (ZMod p) (G*(H*U))).natDegree ≤ e :=
    (natDegree_le_of_dvd (_root_.map_dvd (straight (ZMod p)) w.divides) hf.nonzero).trans hf.red_slope
  have hl : ∀ j, c.family j (G*(H*U)) = 0 := fun j ↦ w.preserves _ (hf.red_line j)
  have hx := regular_mass c.px c.py c.py_injective t hg w.regular
    (fun i hi ↦ c.excess_order i hs hl hi)
  have hz := horizontal_mass c.px c.py c.py_injective t c.hits
    (fun i ↦ Nat.sub_le (c.r i) _) (fun h ↦ c.overlap h) hn w.horizontal
  have hreg : G.natDegree * height G ≤ (d+d)*d :=
    Nat.mul_le_mul ((natDegree_le_of_dvd hd ht).trans htx) ((height_of_dvd hd ht).trans hty)
  have hhor : (height H)^2 ≤ d^2 :=
    Nat.pow_le_pow_left ((height_of_dvd hh ht).trans hty) _
  have hper : perimeter T ≤ d+d+d := Nat.add_le_add htx hty
  have hsum : ∑ i, t i ≤ 29*d^2 + Fintype.card J := by
    refine hx.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hreg)
      ((mass_mul c.px c.py t H U).trans (Nat.add_le_add (hz.trans (Nat.add_le_add_left hhor _))
        (w.budget.trans (Nat.mul_le_mul_left _ hper))))).trans ?_)
    exact le_of_eq (by ring)
  calc
    c.total ≤ ∑ i, (t i+(e+1+(d+d)/p)) := sum_le_sum fun i _ ↦ by
      dsimp only [t,excess]
      omega
    _ = (∑ i, t i) + Fintype.card I * (e+1+(d+d)/p) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Nat.cast_id]
    _ ≤ _ := Nat.add_le_add_right hsum _

end Config

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {i m n d p : ℕ}

theorem incidence_scale (m n : ℕ) :
    ∃ d : ℕ, 27*d^3 ≤ m*n ∧ m*n < 27*(d+1)^3 := by
  have hex : ∃ t : ℕ, m*n < 27*(t+1)^3 := by
    refine ⟨m*n,?_⟩
    have h := Nat.pow_le_pow_right (Nat.succ_pos (m*n)) (by decide : 1 ≤ 3)
    rw [pow_one, Nat.succ_eq_add_one] at h
    omega
  let d := Nat.find hex
  refine ⟨d,?_,Nat.find_spec hex⟩
  by_cases hd : d = 0
  · simp [hd]
  have h := Nat.find_min hex (show d-1 < d by omega)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)] at h
  exact not_lt.mp h

theorem small_balanced (hnm : n ≤ m) (hmn : m ≤ 4*n)
    (hs : m*n < 27*128^3) (hi : i^2 ≤ n*(i+m^2)) :
    i^3 ≤ 1000*m^2*n^2 := by
  by_cases h : i ≤ 2*n
  · have hle : n ≤ m^2 := by nlinarith
    calc
      _ ≤ (2*n)^3 := Nat.pow_le_pow_left h _
      _ = 8*n*n^2 := by ring
      _ ≤ 1000*m^2*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hle)
  have hn : n ≤ 7600 := by
    have hh := (Nat.mul_le_mul_right n hnm).trans_lt hs
    by_contra! hu
    nlinarith
  have he : i^2 ≤ 2*n*m^2 := by nlinarith
  have hb : 8*m^2 ≤ 1000000*n := by
    have hh := Nat.pow_le_pow_left hmn 2
    nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (i^2)^3 := by ring
    _ ≤ (2*n*m^2)^3 := Nat.pow_le_pow_left he _
    _ = (8*m^2)*(m^4*n^3) := by ring
    _ ≤ (1000000*n)*(m^4*n^3) := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

theorem scale_inside (hp : 0 < p) (hm : m ≤ p^2) (hn : n ≤ p^2)
    (hl : 27*d^3 ≤ m*n) (hd : 128 ≤ d) : d+d < p^2 := by
  have h₁ := hl.trans (Nat.mul_le_mul hm hn)
  have h₂ : p^2*p^2 ≤ (p^2)^3 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (pow_pos hp _) (by decide)
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  nlinarith [h₁.trans h₂,pow_pos (show 0 < d by omega) 3]

theorem scale_m_le (hmn : m ≤ 4*n) (hu : m*n < 27*(d+1)^3) (hd : 128 ≤ d) :
    m ≤ d^2 := by
  have hh := Nat.mul_le_mul_left m hmn
  have hp := Nat.pow_le_pow_left (show 64*(d+1) ≤ 65*d by omega) 3
  have hm : m^2 ≤ 121*d^3 := by nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact hm.trans ((Nat.mul_le_mul_right (d^3) (show 121 ≤ d by omega)).trans
    (le_of_eq (by ring)))

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]

theorem overlap_energy [DecidableEq J] (s : I → Finset J)
    (h : ∀ {i k}, i ≠ k → (s i ∩ s k).card ≤ 1) :
    (∑ i, (s i).card)^2 ≤ Fintype.card J * ((∑ i, (s i).card) + (Fintype.card I)^2) := by
  classical
  let w (j : J) (i : I) : ℕ := if j ∈ s i then 1 else 0
  let r (j : J) := ∑ i, w j i
  have hcard (t : Finset J) : (∑ j, if j ∈ t then 1 else 0) = t.card := by
    rw [← sum_filter]
    simp
  have he : ∑ j, r j = ∑ i, (s i).card := by
    unfold r w
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ hcard _
  have hc (i k : I) : ∑ j, w j i * w j k = (s i ∩ s k).card := by
    rw [← hcard]
    exact sum_congr rfl fun j _ ↦ by
      unfold w
      simp only [mem_inter]
      by_cases h' : j ∈ s i
      · simp [h']
      · simp [h']
  have hs (i : I) : ∑ k, (s i ∩ s k).card ≤ (s i).card + Fintype.card I := by
    calc
      _ ≤ ∑ k, ((if i = k then (s i).card else 0) + 1) := by
        apply sum_le_sum
        intro k _
        split
        · rename_i he
          rw [he, inter_self]
          exact Nat.le_succ _
        · rw [zero_add]
          exact h ‹_›
      _ = _ := by rw [sum_add_distrib]; simp
  have hu : ∑ j, (r j)^2 ≤ (∑ i, (s i).card) + (Fintype.card I)^2 := by
    simp only [r,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ i, ((s i).card + Fintype.card I) := by
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        simpa only [hc, inter_comm] using hs i
      _ = _ := by rw [sum_add_distrib]; simp
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ ↦ (1:ℕ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,he] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hu)

theorem Config.energy (c : Config p I J) :
    c.total^2 ≤ Fintype.card J * (c.total + (Fintype.card I)^2) := by
  classical
  exact overlap_energy c.hits (fun h ↦ c.overlap h)

end Erdos11.PrimePlane
end

#print axioms Erdos11.PrimePlane.exists_layers
#print axioms Erdos11.PrimePlane.horizontal_mass
#print axioms Erdos11.PrimePlane.incidence_scale
#print axioms Erdos11.PrimePlane.mass_le
#print axioms Erdos11.PrimePlane.mass_mul
#print axioms Erdos11.PrimePlane.mass_one
#print axioms Erdos11.PrimePlane.mass_total
#print axioms Erdos11.PrimePlane.overlap_energy
#print axioms Erdos11.PrimePlane.perimeter_mul
#print axioms Erdos11.PrimePlane.prime_derivative
#print axioms Erdos11.PrimePlane.prime_powers_induction
#print axioms Erdos11.PrimePlane.product_derivative
#print axioms Erdos11.PrimePlane.regular_mass
#print axioms Erdos11.PrimePlane.scale_inside
#print axioms Erdos11.PrimePlane.scale_m_le
#print axioms Erdos11.PrimePlane.small_balanced
#print axioms Erdos11.PrimePlane.small_overlap
#print axioms Erdos11.PrimePlane.Config.count_surface
#print axioms Erdos11.PrimePlane.Config.energy
#print axioms Erdos11.PrimePlane.Layers.budget
#print axioms Erdos11.PrimePlane.Layers.divides
#print axioms Erdos11.PrimePlane.Layers.horizontal
#print axioms Erdos11.PrimePlane.Layers.preserves
#print axioms Erdos11.PrimePlane.Layers.regular
#print axioms Erdos11.PrimePlane.perimeter.eq_1
