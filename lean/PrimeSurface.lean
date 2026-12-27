module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PrimePlane

@[expose] public section
noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

def straight (R : Type*) [CommRing R] : Space R →+* (Plane R)[X] :=
  eval₂RingHom (eval₂RingHom (mapRingHom (C.comp C : R →+* Plane R))
    (C (C X)-X*C X : (Plane R)[X])) (C X : (Plane R)[X])

@[simp] theorem straight_X : straight R X = C X := by
  change eval₂ _ _ X = _
  rw [eval₂_X]

@[simp] theorem straight_CX : straight R (C X) = C (C X)-X*C X := by
  change eval₂ _ _ (C X) = _
  rw [eval₂_C]
  change eval₂ _ _ X = _
  rw [eval₂_X]

theorem straight_CC (f : R[X]) : straight R (C (C f)) = f.map (C.comp C) := by
  change eval₂ _ _ (C (C f)) = _
  rw [eval₂_C]
  change eval₂ _ _ (C f) = _
  rw [eval₂_C]
  rfl

@[simp] theorem straight_CCX : straight R (C (C X)) = X := by
  rw [straight_CC, Polynomial.map_X]

@[simp] theorem straight_CCC (r : R) : straight R (C (C (C r))) = C (C (C r)) := by
  rw [straight_CC, Polynomial.map_C, RingHom.comp_apply]

def sloped (x y : R) := C y-X*C x

theorem sloped_injective (x y a b : R) (h : sloped x y = sloped a b) : x = a ∧ y = b := by
  have h₁ := congrArg (fun f : R[X] ↦ f.coeff 1) h
  have h₂ := congrArg (fun f : R[X] ↦ f.coeff 0) h
  simp [sloped] at h₁ h₂
  exact ⟨h₁,h₂⟩

def tilted (x y : R) := cut (C x) (sloped x y)

def stepped (x y : R) : (Plane R)[X] →+* Plane R :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (C.comp C) (C (C y)+C X*X)) (X+C (C x))) (C X)

@[simp] theorem stepped_X (x y : R) : stepped x y X = C X := by
  change eval₂ _ _ X = _
  rw [eval₂_X]

@[simp] theorem stepped_CX (x y : R) : stepped x y (C X) = X+C (C x) := by
  change eval₂ _ _ (C X) = _
  rw [eval₂_C]
  change eval₂ _ _ X = _
  rw [eval₂_X]

@[simp] theorem stepped_CCX (x y : R) : stepped x y (C (C X)) = C (C y)+C X*X := by
  change eval₂ _ _ (C (C X)) = _
  rw [eval₂_C]
  change eval₂ _ _ (C X) = _
  rw [eval₂_C]
  change eval₂ _ _ X = _
  rw [eval₂_X]

@[simp] theorem stepped_CCC (x y r : R) : stepped x y (C (C (C r))) = C (C r) := by
  change eval₂ _ _ (C (C (C r))) = _
  rw [eval₂_C]
  change eval₂ _ _ (C (C r)) = _
  rw [eval₂_C]
  change eval₂ _ _ (C r) = _
  rw [eval₂_C]
  rfl

theorem space_ext {φ ψ : Space R →+* S}
    (hc : ∀ r, φ (C (C (C r))) = ψ (C (C (C r))))
    (hz : φ (C (C X)) = ψ (C (C X)))
    (hy : φ (C X) = ψ (C X)) (hx : φ X = ψ X) : φ = ψ := by
  refine Polynomial.ringHom_ext ?_ hx
  suffices h : φ.comp C = ψ.comp C from fun r ↦ DFunLike.congr_fun h r
  refine Polynomial.ringHom_ext ?_ hy
  suffices h : (φ.comp C).comp C = (ψ.comp C).comp C from fun r ↦ DFunLike.congr_fun h r
  exact Polynomial.ringHom_ext hc hz

theorem tilted_eq (x y : R) : tilted x y = (stepped x y).comp (straight R) := by
  apply space_ext <;> simp [tilted, sloped]
  ring

abbrev spaceMap (φ : R →+* S) := planeMap (mapRingHom φ)

theorem tilted_map (φ : R →+* S) (x y : R) (f : Space R) :
    planeMap φ (tilted x y f) = tilted (φ x) (φ y) (spaceMap φ f) := by
  change (cut _ _ _).map (mapRingHom φ) = _
  rw [cut_map]
  change cut ((C x).map φ) ((sloped x y).map φ) _ = _
  rw [sloped, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C]
  rfl

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R]

def Regular (d : ℕ) (f : Plane R) : Prop :=
  ∀ i, (f.coeff i).natDegree ≤ d+i

namespace Regular

variable {d e : ℕ} {f g : Plane R}

theorem add (hf : Regular d f) (hg : Regular d g) : Regular d (f+g) := by
  intro i
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hf i) (hg i))

theorem mul (hf : Regular d f) (hg : Regular e g) : Regular (d+e) (f*g) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro w hw
  rw [mem_antidiagonal] at hw
  exact natDegree_mul_le.trans ((Nat.add_le_add (hf w.1) (hg w.2)).trans (by omega))

theorem const (a : R[X]) (ha : a.natDegree ≤ d) : Regular d (C a) := by
  intro i
  rw [coeff_C]
  split
  · omega
  · simp

theorem pow (hf : Regular d f) (n : ℕ) : Regular (n*d) (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact const _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

theorem prodZero (hf : Regular 0 f) (hg : Regular 0 g) : Regular 0 (f*g) := hf.mul hg

theorem powZero (hf : Regular 0 f) (n : ℕ) : Regular 0 (f^n) := by
  simpa only [mul_zero] using hf.pow n

theorem mapped {S : Type*} [CommRing S] (φ : S[X] →+* Plane R)
    (hc : ∀ a, Regular 0 (φ (C a))) (hx : Regular 0 (φ X)) (a : S[X]) :
    Regular 0 (φ a) := by
  induction a using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact (hc a).prodZero (hx.powZero n)

theorem stepped_C (x y : R) (f : Plane R) : Regular 0 (stepped x y (C f)) := by
  apply mapped ((stepped x y).comp C) _ _ f
  · intro a
    apply mapped (((stepped x y).comp C).comp C) _ _ a
    · intro r
      simp only [RingHom.comp_apply, stepped_CCC]
      exact const _ (by simp)
    · simp only [RingHom.comp_apply, stepped_CCX]
      apply add (const _ (by simp))
      intro i
      rw [coeff_C_mul, coeff_X, zero_add]
      split
      · rename_i h
        rw [mul_one, ← h]
        exact natDegree_X_le
      · simp
  · simp only [RingHom.comp_apply, stepped_CX]
    refine add ?_ (const _ (by simp))
    intro i
    rw [coeff_X]
    split <;> simp

theorem of_stepped (x y : R) (f : (Plane R)[X]) (h : f.natDegree ≤ d) :
    Regular d (stepped x y f) := by
  rw [f.as_sum_support_C_mul_X_pow, map_sum]
  intro j
  rw [finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [map_mul, map_pow, stepped_X]
  have hm := (stepped_C x y (f.coeff i)).mul ((const (X:R[X]) natDegree_X_le).pow i)
  exact (hm j).trans (by
    have := (le_natDegree_of_mem_supp i hi).trans h
    omega)

theorem of_tilted (x y : R) (f : Space R) (h : (straight R f).natDegree ≤ d) :
    Regular d (tilted x y f) := by
  rw [tilted_eq, RingHom.comp_apply]
  exact of_stepped _ _ _ h

end Regular

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

def line (a b : R) : Space R →+* R[X] :=
  mapRingHom ((evalRingHom a).comp (evalRingHom (C b)))

theorem line_degree (a b : R) (f : Space R) : (line a b f).natDegree ≤ f.natDegree :=
  natDegree_map_le

@[simp] theorem line_X (a b : R) : line a b X = X := Polynomial.map_X _

@[simp] theorem line_CX (a b : R) : line a b (C X) = C b := by
  change Polynomial.map _ (C X) = _
  rw [Polynomial.map_C, RingHom.comp_apply, coe_evalRingHom, coe_evalRingHom, eval_X, eval_C]

@[simp] theorem line_CC (a b : R) (r : R[X]) : line a b (C (C r)) = C (r.eval a) := by
  change Polynomial.map _ (C (C r)) = _
  rw [Polynomial.map_C, RingHom.comp_apply, coe_evalRingHom, coe_evalRingHom, eval_C]

@[simp] theorem mapRing_apply (φ : R →+* S) (f : R[X]) : mapRingHom φ f = f.map φ := rfl

theorem line_tilted (x a b : R) (f : Space R) :
    (tilted x (a*x+b) f).map (evalRingHom a) = (line a b f).comp (X+C x) := by
  have h : (mapRingHom (evalRingHom a)).comp (tilted x (a*x+b)) =
      (compRingHom (X+C x)).comp (line a b) := by
    apply space_ext <;> simp [tilted, sloped]
    rw [mul_comm (C x), add_sub_cancel_left]
  exact DFunLike.congr_fun h _

theorem line_map (φ : R →+* S) (a b : R) (f : Space R) :
    (line a b f).map φ = line (φ a) (φ b) (spaceMap φ f) := by
  have h : (mapRingHom φ).comp (line a b) = (line (φ a) (φ b)).comp (spaceMap φ) := by
    apply space_ext <;> simp [spaceMap]
  exact DFunLike.congr_fun h _

theorem straight_map (φ : R →+* S) (f : Space R) :
    (straight R f).map (planeMap φ) = straight S (spaceMap φ f) := by
  have h : (mapRingHom (planeMap φ)).comp (straight R) = (straight S).comp (spaceMap φ) := by
    apply space_ext (R := R) (S := (Plane S)[X]) <;> simp [spaceMap]
  exact DFunLike.congr_fun h _

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

def polyLift (f : S → R) (a : S[X]) := ∑ i ∈ a.support, C (f (a.coeff i))*X^i

@[simp] theorem polyLift_zero (f : S → R) : polyLift f 0 = 0 := by simp [polyLift]

theorem polyLift_coeff {f : S → R} (hf : f 0 = 0) (a : S[X]) (j : ℕ) :
    (polyLift f a).coeff j = f (a.coeff j) := by
  rw [polyLift, finsetSum_coeff, sum_eq_single j, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ h
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm h)]
  · intro h
    rw [notMem_support_iff.mp h, hf, coeff_C_mul_X_pow, ite_eq_left rfl]

theorem polyLift_degree (f : S → R) (a : S[X]) :
    (polyLift f a).natDegree ≤ a.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ natDegree_X_le).trans (by rw [mul_one]; exact le_natDegree_of_mem_supp i hi)))

theorem polyLift_map {φ : R →+* S} {f : S → R} (hf : f 0 = 0) (hφ : ∀ s, φ (f s) = s)
    (a : S[X]) : (polyLift f a).map φ = a := by
  ext i
  rw [coeff_map, polyLift_coeff hf, hφ]

theorem polyLift_height (f : S → R) (a : Plane S) :
    height (polyLift (polyLift f) a) ≤ height a := by
  apply height_le_iff.mpr
  intro i
  rw [polyLift_coeff (polyLift_zero f)]
  exact (polyLift_degree f _).trans (height_le_iff.mp le_rfl _)

abbrev res (p : ℕ) := Int.castRingHom (ZMod p)
abbrev resZ (p : ℕ) := mapRingHom (res p)
abbrev resYZ (p : ℕ) := planeMap (res p)
abbrev red (p : ℕ) := spaceMap (res p)

variable {p : ℕ} [Fact p.Prime]

def liftZ (p : ℕ) := polyLift (fun x : ZMod p ↦ (x.val:ℤ))
def liftYZ (p : ℕ) := polyLift (liftZ p)
def liftT (p : ℕ) := polyLift (liftYZ p)

@[simp] theorem resZ_lift (a : (ZMod p)[X]) : resZ p (liftZ p a) = a := by
  apply polyLift_map
  · simp
  · intro s
    simp [res]

@[simp] theorem resYZ_lift (a : Plane (ZMod p)) : resYZ p (liftYZ p a) = a :=
  polyLift_map (polyLift_zero _) (resZ_lift (p := p)) a

@[simp] theorem red_lift (a : Space (ZMod p)) : red p (liftT p a) = a :=
  polyLift_map (polyLift_zero _) (resYZ_lift (p := p)) a

omit [Fact p.Prime] in
theorem liftT_degree (a : Space (ZMod p)) : (liftT p a).natDegree ≤ a.natDegree :=
  polyLift_degree _ _

omit [Fact p.Prime] in
theorem liftT_height (a : Space (ZMod p)) : height (liftT p a) ≤ height a :=
  polyLift_height _ _

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

theorem residueMap_zero {φ : R →+* S} {d : R} (h : ∀ a, φ a = 0 ↔ d ∣ a) (f : R[X]) :
    mapRingHom φ f = 0 ↔ C d ∣ f := by
  rw [C_dvd_iff_dvd_coeff, mapRing_apply]
  constructor
  · intro he i
    rw [← h, ← coeff_map, he, coeff_zero]
  · intro he
    ext i
    rw [coeff_map, coeff_zero, h]
    exact he i

abbrev primeZ (p : ℕ) := C (p:ℤ)
abbrev primeYZ (p : ℕ) := C (primeZ p)
abbrev primeT (p : ℕ) := C (primeYZ p)

variable {p : ℕ}

theorem resZ_zero (a : ℤ[X]) : resZ p a = 0 ↔ primeZ p ∣ a :=
  residueMap_zero (fun _ ↦ ZMod.intCast_zmod_eq_zero_iff_dvd _ _) _

theorem resYZ_zero (a : Plane ℤ) : resYZ p a = 0 ↔ primeYZ p ∣ a :=
  residueMap_zero (resZ_zero (p := p)) _

theorem red_zero (a : Space ℤ) : red p a = 0 ↔ primeT p ∣ a :=
  residueMap_zero (resYZ_zero (p := p)) _

@[simp] theorem red_primeT : red p (primeT p) = 0 := (red_zero _).mpr dvd_rfl

@[simp] theorem resYZ_primeYZ : resYZ p (primeYZ p) = 0 := (resYZ_zero _).mpr dvd_rfl

@[simp] theorem resZ_primeZ : resZ p (primeZ p) = 0 := (resZ_zero _).mpr dvd_rfl

@[simp] theorem cut_primeT (x y : ℤ[X]) : cut x y (primeT p) = primeYZ p := cut_CC _ _ _

@[simp] theorem tilted_primeT (x y : ℤ) : tilted x y (primeT p) = primeYZ p := cut_CC _ _ _

@[simp] theorem primeZ_eval (x : ℤ) : (primeZ p).eval x = p := eval_C

theorem primeZ_ne (p : ℕ) [Fact p.Prime] : primeZ p ≠ 0 := by
  rw [primeZ, Ne, C_eq_zero, Int.natCast_eq_zero]
  exact (Fact.out : p.Prime).ne_zero

theorem primeYZ_ne (p : ℕ) [Fact p.Prime] : primeYZ p ≠ 0 := by
  rw [primeYZ, Ne, C_eq_zero]
  exact primeZ_ne p

theorem primeT_ne (p : ℕ) [Fact p.Prime] : primeT p ≠ 0 := by
  rw [primeT, Ne, C_eq_zero]
  exact primeYZ_ne p

theorem primeT_deg {f : Space ℤ} (p : ℕ) [Fact p.Prime] :
    (primeT p*f).natDegree = f.natDegree := by
  by_cases h : f = 0
  · simp [h]
  rw [natDegree_mul (primeT_ne p) h, primeT, natDegree_C, zero_add]

theorem primeT_height {f : Space ℤ} (p : ℕ) [Fact p.Prime] :
    height (primeT p*f) = height f := by
  by_cases h : f = 0
  · simp [h]
  rw [height_mul (primeT_ne p) h, primeT, height_C, primeYZ, natDegree_C, zero_add]

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} [Fintype I] [Fintype J]

theorem primitive_kernel (f : I → J → ℤ) (hc : Fintype.card J < Fintype.card I)
    {p : ℕ} (hp : 1 < p) :
    ∃ c : I → ℤ, (∀ j, ∑ i, c i * f i j = 0) ∧ ∃ i, ¬(p:ℤ) ∣ c i := by
  classical
  let P (n : ℕ) := ∃ c : I → ℤ, (∀ j, ∑ i, c i * f i j = 0) ∧
    ∃ i, c i ≠ 0 ∧ (c i).natAbs = n
  have hex : ∃ n, P n := by
    by_contra h
    apply hc.not_ge
    apply column_count f
    exact fun c hz i ↦ Classical.byContradiction fun hn ↦ h ⟨_,c,hz,i,hn,rfl⟩
  obtain ⟨c,hc,i,hi,he⟩ := Nat.find_spec hex
  refine ⟨c,hc,?_⟩
  by_contra! h
  choose d hd using h
  have hn : d i ≠ 0 := by
    intro h
    exact hi ((hd i).trans (by rw [h, mul_zero]))
  have hz : ∀ j, ∑ k, d k * f k j = 0 := by
    intro j
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    rw [mul_zero, mul_sum]
    simpa only [hd, mul_assoc] using hc j
  have hl := Nat.find_min' hex (show P (d i).natAbs from ⟨d,hz,i,hn,rfl⟩)
  rw [hd, Int.natAbs_mul, Int.natAbs_natCast] at he
  have hn' : 0 < (d i).natAbs := Int.natAbs_pos.mpr hn
  nlinarith

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R] {d e : ℕ}

abbrev TiltIndex (d e : ℕ) := Fin (e+1) × Fin (d+1) × Fin (d+1)

def tiltBasis (R : Type*) [CommRing R] (k : TiltIndex d e) : Space R :=
  ((C X+C (C X)*X)^k.2.2.val * X^k.2.1.val) * C (C (X^k.1.val))

theorem tiltBasis_degree (k : TiltIndex d e) : (tiltBasis R k).natDegree ≤ d+d := by
  have h : (C X+C (C X)*X : Space R).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  unfold tiltBasis
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_pow_le.trans ((Nat.mul_le_mul_left _ h).trans (by rw [mul_one]; omega)))
    (natDegree_pow_le.trans ((Nat.mul_le_mul_left _ natDegree_X_le).trans (by rw [mul_one]; omega))))

theorem tiltBasis_height (k : TiltIndex d e) : height (tiltBasis R k) ≤ d := by
  have h : height (C X+C (C X)*X : Space R) ≤ 1 := by
    apply (height_add_le _ _).trans
    rw [height_C]
    exact max_le natDegree_X_le ((height_mul_le _ _).trans (by simp [height_C]))
  unfold tiltBasis
  refine (height_mul_le _ _).trans ?_
  rw [height_C, natDegree_C, add_zero]
  refine (height_mul_le _ _).trans ?_
  have hz : height ((X:Space R)^k.2.1.val) = 0 :=
    Nat.eq_zero_of_le_zero ((height_pow_le _ _).trans (by simp))
  rw [hz, add_zero]
  exact (height_pow_le _ _).trans ((Nat.mul_le_mul_left _ h).trans (by rw [mul_one]; omega))

theorem tiltBasis_straight (k : TiltIndex d e) :
    straight R (tiltBasis R k) = C (basisRow R k.2) * X^k.1.val := by
  simp only [tiltBasis, map_mul, map_pow, map_add, straight_CX, straight_CCX,
    straight_X, sub_add_cancel, basisRow]

def tiltBlend (c : TiltIndex d e → R) := ∑ k, C (C (C (c k))) * tiltBasis R k

theorem tiltBlend_degree (c : TiltIndex d e → R) : (tiltBlend c).natDegree ≤ d+d :=
  natDegree_sum_le_of_forall_le _ _ fun k _ ↦ (natDegree_C_mul_le _ _).trans (tiltBasis_degree k)

theorem tiltBlend_height (c : TiltIndex d e → R) : height (tiltBlend c) ≤ d := by
  apply height_sum_le
  intro k _
  refine (height_mul_le _ _).trans ?_
  rw [height_C, natDegree_C, zero_add]
  exact tiltBasis_height k

theorem tiltBlend_straight (c : TiltIndex d e → R) :
    straight R (tiltBlend c) =
      ∑ j : Fin (e+1), C (blend (basisRow R) fun i ↦ c (j,i)) * X^j.val := by
  simp only [tiltBlend, map_sum, map_mul, straight_CCC, tiltBasis_straight,
    Fintype.sum_prod_type, blend, sum_mul, mul_assoc]

theorem tiltBlend_slope (c : TiltIndex d e → R) :
    (straight R (tiltBlend c)).natDegree ≤ e := by
  rw [tiltBlend_straight]
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ natDegree_X_le).trans (by rw [mul_one]; omega)))

theorem tiltBlend_coeff (c : TiltIndex d e → R) (k : TiltIndex d e) :
    (((straight R (tiltBlend c)).coeff k.1.val).coeff k.2.1.val).coeff k.2.2.val = c k := by
  rw [tiltBlend_straight, finsetSum_coeff, sum_eq_single k.1]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    exact basisRow_blend (fun i ↦ c (k.1,i)) k.2
  · intro j _ h
    rw [coeff_C_mul_X_pow, ite_eq_right (show k.1.val ≠ j.val from fun e ↦ h (Fin.ext e.symm))]
  · simp

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {J : Type*} [Fintype J] {p d e : ℕ}

structure Surface (a b : J → ℤ) (p d e : ℕ) (f : Space ℤ) : Prop where
  degree : f.natDegree ≤ d+d
  width : height f ≤ d
  slope : (straight ℤ f).natDegree ≤ e
  nonzero : straight (ZMod p) (red p f) ≠ 0
  vanish : ∀ j, line (a j) (b j) f = 0

variable {a b : J → ℤ} {f : Space ℤ}

omit [Fintype J] in
theorem Surface.red_ne (hf : Surface a b p d e f) : red p f ≠ 0 :=
  fun he ↦ hf.nonzero (by rw [he, map_zero])

omit [Fintype J] in
theorem Surface.red_slope (hf : Surface a b p d e f) :
    (straight (ZMod p) (red p f)).natDegree ≤ e := by
  rw [← straight_map]
  exact natDegree_map_le.trans hf.slope

omit [Fintype J] in
theorem Surface.red_line (hf : Surface a b p d e f) (j : J) :
    line (res p (a j)) (res p (b j)) (red p f) = 0 := by
  rw [← line_map, hf.vanish, Polynomial.map_zero]

theorem exists_surface (a b : J → ℤ) [Fact p.Prime]
    (hs : Fintype.card J * (d+d+1) < (e+1)*((d+1)*(d+1))) :
    ∃ f, Surface a b p d e f := by
  let eqs (k : TiltIndex d e) (j : J × Fin (d+d+1)) :=
    (line (a j.1) (b j.1) (tiltBasis ℤ k)).coeff j.2.val
  have h : Fintype.card (J × Fin (d+d+1)) < Fintype.card (TiltIndex d e) := by
    simpa only [TiltIndex, Fintype.card_prod, Fintype.card_fin] using hs
  obtain ⟨c,hc,k,hk⟩ := primitive_kernel eqs h (Fact.out : p.Prime).one_lt
  refine ⟨tiltBlend c, tiltBlend_degree c, tiltBlend_height c, tiltBlend_slope c, ?_, ?_⟩
  · rw [← straight_map]
    intro he
    have eq := congrArg (fun F : (Plane (ZMod p))[X] ↦
      ((F.coeff k.1.val).coeff k.2.1.val).coeff k.2.2.val) he
    rw [coeff_map, planeMap_coeff, coeff_map, tiltBlend_coeff, coeff_zero, coeff_zero, coeff_zero]
      at eq
    exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
  · intro j
    ext i
    rw [coeff_zero]
    by_cases hi : i < d+d+1
    · simp only [tiltBlend, map_sum, map_mul, line_CC, eval_C, finsetSum_coeff, coeff_C_mul]
      exact hc (j,⟨i,hi⟩)
    exact coeff_eq_zero_of_natDegree_lt
      (((line_degree _ _ _).trans (tiltBlend_degree c)).trans_lt (by omega))

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} {p : ℕ}

structure Config (p : ℕ) (I J : Type*) where
  x : I → ℤ
  y : I → ℤ
  a : J → ℤ
  b : J → ℤ
  hits : I → Finset J
  points : Function.Injective (fun i ↦ (res p (x i), res p (y i)))
  lines : Function.Injective (fun j ↦ (res p (a j), res p (b j)))
  incident : ∀ i j, j ∈ hits i → (p:ℤ)^2 ∣ y i - (a j*x i+b j)

namespace Config

variable (c : Config p I J)

def px (i : I) := C (res p (c.x i))

def py (i : I) := sloped (res p (c.x i)) (res p (c.y i))

def family (j : J) := line (res p (c.a j)) (res p (c.b j))

def r (i : I) := (c.hits i).card

def total [Fintype I] := ∑ i, c.r i

theorem py_injective : Function.Injective c.py := by
  intro i j h
  obtain ⟨hx,hy⟩ := sloped_injective _ _ _ _ h
  exact c.points (Prod.ext hx hy)

theorem projected {i : I} {j : J} (h : j ∈ c.hits i) :
    res p (c.y i) = res p (c.a j) * res p (c.x i) + res p (c.b j) := by
  rw [← map_mul, ← map_add, ← sub_eq_zero, ← map_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans (c.incident _ _ h))

theorem same_line {i : I} {j k : J} (hj : j ∈ c.hits i) (hk : k ∈ c.hits i)
    (he : res p (c.a j) = res p (c.a k)) : j = k := by
  apply c.lines
  refine Prod.ext he ?_
  have h := (c.projected hj).symm.trans (c.projected hk)
  rw [he] at h
  exact add_left_cancel h

theorem slopes (i : I) : Function.Injective (fun j : c.hits i ↦ res p (c.a j.val)) :=
  fun j k h ↦ Subtype.ext (c.same_line j.property k.property h)

theorem r_le (i : I) [Fact p.Prime] : c.r i ≤ p := by
  have h := Fintype.card_le_of_injective _ (c.slopes i)
  rwa [Fintype.card_coe, ZMod.card] at h

theorem overlap [Fact p.Prime] [DecidableEq J] {i l : I} (hi : i ≠ l) :
    (c.hits i ∩ c.hits l).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro j k hj hk
  obtain ⟨hj,hl⟩ := mem_inter.mp hj
  obtain ⟨hk,hm⟩ := mem_inter.mp hk
  have hx : res p (c.x i) ≠ res p (c.x l) := by
    intro he
    apply hi
    apply c.points
    refine Prod.ext he ?_
    exact (c.projected hj).trans (by rw [he, ← c.projected hl])
  have h (w : J) (h₁ : w ∈ c.hits i) (h₂ : w ∈ c.hits l) :
      res p (c.y i) - res p (c.y l) =
      res p (c.a w) * (res p (c.x i) - res p (c.x l)) := by
    rw [c.projected h₁, c.projected h₂]
    ring
  exact c.same_line hj hk (mul_right_cancel₀ (sub_ne_zero.mpr hx) ((h _ hj hl).symm.trans (h _ hk hm)))

end Config

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} {p d e : ℕ} [Fact p.Prime]

namespace Config

variable (c : Config p I J)

def excess (d e : ℕ) (i : I) := c.r i - (e+1+(d+d)/p)

theorem tilted_line {i : I} {j : J} (h : j ∈ c.hits i)
    {f : Space (ZMod p)} (hf : c.family j f = 0) :
    (cut (c.px i) (c.py i) f).map (evalRingHom (res p (c.a j))) = 0 := by
  change (tilted _ _ _).map _ = _
  rw [c.projected h, line_tilted]
  unfold family at hf
  rw [hf, zero_comp]

theorem order_of_line (i : I) {f : Space (ZMod p)}
    (hs : (straight (ZMod p) f).natDegree ≤ e) (hf : ∀ j, c.family j f = 0) :
    X^(c.r i-e) ∣ cut (c.px i) (c.py i) f := by
  rw [X_pow_dvd_iff]
  intro n hn
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (c.slopes i) ?_ ?_
  · intro j
    have h := congrArg (fun g : (ZMod p)[X] ↦ g.coeff n)
      (c.tilted_line j.property (hf j.val))
    simpa only [coeff_map, coeff_zero, coe_evalRingHom] using h
  · rw [Fintype.card_coe]
    exact (Regular.of_tilted (res p (c.x i)) (res p (c.y i)) _ hs n).trans_lt (by
      unfold r at hn
      omega)

theorem excess_order (i : I) {f : Space (ZMod p)}
    (hs : (straight (ZMod p) f).natDegree ≤ e) (hf : ∀ j, c.family j f = 0)
    (hi : 0 < c.excess d e i) :
    X^(c.excess d e i+1) ∣ cut (c.px i) (c.py i) f := by
  refine (pow_dvd_pow _ ?_).trans (c.order_of_line i hs hf)
  unfold excess at *
  generalize (d+d)/p = k at *
  omega

end Config

end Erdos11.PrimePlane
end

#print axioms Erdos11.PrimePlane.cut_primeT
#print axioms Erdos11.PrimePlane.exists_surface
#print axioms Erdos11.PrimePlane.liftT_degree
#print axioms Erdos11.PrimePlane.liftT_height
#print axioms Erdos11.PrimePlane.line_CC
#print axioms Erdos11.PrimePlane.line_CX
#print axioms Erdos11.PrimePlane.line_X
#print axioms Erdos11.PrimePlane.line_degree
#print axioms Erdos11.PrimePlane.line_map
#print axioms Erdos11.PrimePlane.line_tilted
#print axioms Erdos11.PrimePlane.mapRing_apply
#print axioms Erdos11.PrimePlane.polyLift_coeff
#print axioms Erdos11.PrimePlane.polyLift_degree
#print axioms Erdos11.PrimePlane.polyLift_height
#print axioms Erdos11.PrimePlane.polyLift_map
#print axioms Erdos11.PrimePlane.polyLift_zero
#print axioms Erdos11.PrimePlane.primeT_deg
#print axioms Erdos11.PrimePlane.primeT_height
#print axioms Erdos11.PrimePlane.primeT_ne
#print axioms Erdos11.PrimePlane.primeYZ_ne
#print axioms Erdos11.PrimePlane.primeZ_eval
#print axioms Erdos11.PrimePlane.primeZ_ne
#print axioms Erdos11.PrimePlane.primitive_kernel
#print axioms Erdos11.PrimePlane.red_lift
#print axioms Erdos11.PrimePlane.red_primeT
#print axioms Erdos11.PrimePlane.red_zero
#print axioms Erdos11.PrimePlane.resYZ_lift
#print axioms Erdos11.PrimePlane.resYZ_primeYZ
#print axioms Erdos11.PrimePlane.resYZ_zero
#print axioms Erdos11.PrimePlane.resZ_lift
#print axioms Erdos11.PrimePlane.resZ_primeZ
#print axioms Erdos11.PrimePlane.resZ_zero
#print axioms Erdos11.PrimePlane.residueMap_zero
#print axioms Erdos11.PrimePlane.sloped_injective
#print axioms Erdos11.PrimePlane.space_ext
#print axioms Erdos11.PrimePlane.stepped_CCC
#print axioms Erdos11.PrimePlane.stepped_CCX
#print axioms Erdos11.PrimePlane.stepped_CX
#print axioms Erdos11.PrimePlane.stepped_X
#print axioms Erdos11.PrimePlane.straight_CC
#print axioms Erdos11.PrimePlane.straight_CCC
#print axioms Erdos11.PrimePlane.straight_CCX
#print axioms Erdos11.PrimePlane.straight_CX
#print axioms Erdos11.PrimePlane.straight_X
#print axioms Erdos11.PrimePlane.straight_map
#print axioms Erdos11.PrimePlane.tiltBasis_degree
#print axioms Erdos11.PrimePlane.tiltBasis_height
#print axioms Erdos11.PrimePlane.tiltBasis_straight
#print axioms Erdos11.PrimePlane.tiltBlend_coeff
#print axioms Erdos11.PrimePlane.tiltBlend_degree
#print axioms Erdos11.PrimePlane.tiltBlend_height
#print axioms Erdos11.PrimePlane.tiltBlend_slope
#print axioms Erdos11.PrimePlane.tiltBlend_straight
#print axioms Erdos11.PrimePlane.tilted_eq
#print axioms Erdos11.PrimePlane.tilted_map
#print axioms Erdos11.PrimePlane.tilted_primeT
#print axioms Erdos11.PrimePlane.Config.excess_order
#print axioms Erdos11.PrimePlane.Config.incident
#print axioms Erdos11.PrimePlane.Config.lines
#print axioms Erdos11.PrimePlane.Config.order_of_line
#print axioms Erdos11.PrimePlane.Config.overlap
#print axioms Erdos11.PrimePlane.Config.points
#print axioms Erdos11.PrimePlane.Config.projected
#print axioms Erdos11.PrimePlane.Config.py_injective
#print axioms Erdos11.PrimePlane.Config.r_le
#print axioms Erdos11.PrimePlane.Config.same_line
#print axioms Erdos11.PrimePlane.Config.slopes
#print axioms Erdos11.PrimePlane.Config.tilted_line
#print axioms Erdos11.PrimePlane.Regular.add
#print axioms Erdos11.PrimePlane.Regular.const
#print axioms Erdos11.PrimePlane.Regular.mapped
#print axioms Erdos11.PrimePlane.Regular.mul
#print axioms Erdos11.PrimePlane.Regular.of_stepped
#print axioms Erdos11.PrimePlane.Regular.of_tilted
#print axioms Erdos11.PrimePlane.Regular.pow
#print axioms Erdos11.PrimePlane.Regular.powZero
#print axioms Erdos11.PrimePlane.Regular.prodZero
#print axioms Erdos11.PrimePlane.Regular.stepped_C
#print axioms Erdos11.PrimePlane.Surface.degree
#print axioms Erdos11.PrimePlane.Surface.nonzero
#print axioms Erdos11.PrimePlane.Surface.red_line
#print axioms Erdos11.PrimePlane.Surface.red_ne
#print axioms Erdos11.PrimePlane.Surface.red_slope
#print axioms Erdos11.PrimePlane.Surface.slope
#print axioms Erdos11.PrimePlane.Surface.vanish
#print axioms Erdos11.PrimePlane.Surface.width
#print axioms Erdos11.PrimePlane.polyLift.eq_1
#print axioms Erdos11.PrimePlane.primeT.eq_1
#print axioms Erdos11.PrimePlane.primeYZ.eq_1
#print axioms Erdos11.PrimePlane.primeZ.eq_1
#print axioms Erdos11.PrimePlane.sloped.eq_1
#print axioms Erdos11.PrimePlane.tiltBasis.eq_1
#print axioms Erdos11.PrimePlane.tiltBlend.eq_1
#print axioms Erdos11.PrimePlane.tilted.eq_1
#print axioms Erdos11.PrimePlane.Config.mk.inj
#print axioms Erdos11.PrimePlane.Config.mk.injEq
#print axioms Erdos11.PrimePlane.Config.mk.sizeOf_spec
