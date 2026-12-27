module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring


@[expose] public section
noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

abbrev Plane (R : Type*) [CommRing R] := Polynomial (Polynomial R)
abbrev Space (R : Type*) [CommRing R] := Plane (Polynomial R)

variable {R S : Type*} [CommRing R] [CommRing S]

def reflect (R : Type*) [CommRing R] : Plane R →+* Plane R :=
  eval₂RingHom (mapRingHom C) (C X)

@[simp] theorem reflect_C (f : R[X]) : reflect R (C f) = f.map C := by
  change eval₂ _ _ (C f) = _
  rw [eval₂_C]
  rfl

@[simp] theorem reflect_X : reflect R X = C X := by
  change eval₂ _ _ X = _
  rw [eval₂_X]

theorem reflect_coeff (f : Plane R) (i j : ℕ) :
    ((reflect R f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, coeff_add, coeff_add, hf, hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, reflect_C, reflect_X,
      ← map_pow, mul_comm, coeff_C_mul, coeff_map, ← mul_comm, coeff_C_mul, coeff_X_pow]
    split <;> simp_all

@[simp] theorem reflect_twice (f : Plane R) : reflect R (reflect R f) = f := by
  ext i j
  rw [reflect_coeff, reflect_coeff]

theorem reflect_ne {f : Plane R} (hf : f ≠ 0) : reflect R f ≠ 0 := by
  intro h
  have hh := congrArg (reflect R) h
  rw [reflect_twice, map_zero] at hh
  exact hf hh

def height (f : Plane R) := (reflect R f).natDegree

theorem height_le_iff {f : Plane R} {d : ℕ} :
    height f ≤ d ↔ ∀ i, (f.coeff i).natDegree ≤ d := by
  unfold height
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i j hj
    rw [← reflect_coeff, h j hj, coeff_zero]
  · intro h i hi
    ext j
    rw [reflect_coeff, h j i hi, coeff_zero]

@[simp] theorem height_zero : height (0 : Plane R) = 0 := by simp [height]
@[simp] theorem height_one : height (1 : Plane R) = 0 := by simp [height]
@[simp] theorem height_X : height (X : Plane R) = 0 := by simp [height]

theorem height_C_le (f : R[X]) : height (C f) ≤ f.natDegree := by
  rw [height, reflect_C]
  exact natDegree_map_le

theorem height_add_le (f g : Plane R) : height (f+g) ≤ max (height f) (height g) := by
  unfold height
  rw [map_add]
  exact natDegree_add_le _ _

theorem height_sub_le (f g : Plane R) : height (f-g) ≤ max (height f) (height g) := by
  unfold height
  rw [map_sub]
  exact natDegree_sub_le _ _

theorem height_mul_le (f g : Plane R) : height (f*g) ≤ height f + height g := by
  unfold height
  rw [map_mul]
  exact natDegree_mul_le

theorem height_pow_le (f : Plane R) (n : ℕ) : height (f^n) ≤ n * height f := by
  unfold height
  rw [map_pow]
  exact natDegree_pow_le

theorem height_sum_le {ι : Type*} (s : Finset ι) (f : ι → Plane R) {d : ℕ}
    (h : ∀ i ∈ s, height (f i) ≤ d) : height (∑ i ∈ s, f i) ≤ d := by
  unfold height
  rw [map_sum]
  exact natDegree_sum_le_of_forall_le _ _ h

theorem height_prod_le {ι : Type*} (s : Finset ι) (f : ι → Plane R) :
    height (∏ i ∈ s, f i) ≤ ∑ i ∈ s, height (f i) := by
  unfold height
  rw [map_prod]
  exact natDegree_prod_le _ _

def planeMap (φ : R →+* S) : Plane R →+* Plane S := mapRingHom (mapRingHom φ)

@[simp] theorem planeMap_C (φ : R →+* S) (f : R[X]) :
    planeMap φ (C f) = C (f.map φ) := by
  change Polynomial.map (mapRingHom φ) (C f) = _
  rw [Polynomial.map_C]
  rfl

@[simp] theorem planeMap_X (φ : R →+* S) : planeMap φ X = X := by
  exact Polynomial.map_X _

theorem planeMap_coeff (φ : R →+* S) (f : Plane R) (i : ℕ) :
    (planeMap φ f).coeff i = (f.coeff i).map φ := by
  change ((Polynomial.map (mapRingHom φ)) f).coeff i = _
  rw [coeff_map]
  rfl

theorem planeMap_deg (φ : R →+* S) (f : Plane R) :
    (planeMap φ f).natDegree ≤ f.natDegree := natDegree_map_le

theorem planeMap_height (φ : R →+* S) (f : Plane R) :
    height (planeMap φ f) ≤ height f := by
  apply height_le_iff.mpr
  intro i
  rw [planeMap_coeff]
  exact natDegree_map_le.trans (height_le_iff.mp (le_refl (height f)) i)

theorem height_C (f : R[X]) : height (C f) = f.natDegree := by
  rw [height, reflect_C]
  exact natDegree_map_eq_of_injective C_injective _

variable [IsDomain R]

theorem height_mul {f g : Plane R} (hf : f ≠ 0) (hg : g ≠ 0) :
    height (f*g) = height f + height g := by
  unfold height
  rw [map_mul, natDegree_mul (reflect_ne hf) (reflect_ne hg)]

theorem height_pow (f : Plane R) (n : ℕ) : height (f^n) = n * height f := by
  unfold height
  rw [map_pow, natDegree_pow]

theorem height_of_dvd {f g : Plane R} (h : f ∣ g) (hg : g ≠ 0) :
    height f ≤ height g :=
  natDegree_le_of_dvd (map_dvd (reflect R) h) (reflect_ne hg)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]

theorem column_count [StrongRankCondition R] (f : I → J → R)
    (h : ∀ c : I → R, (∀ j, ∑ i, c i * f i j = 0) → ∀ i, c i = 0) :
    Fintype.card I ≤ Fintype.card J := by
  let g : (I → R) →ₗ[R] (J → R) :=
    { toFun := fun c j ↦ ∑ i, c i * f i j
      map_add' := fun a b ↦ by
        funext j
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun a c ↦ by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, mul_sum] }
  have hin : Function.Injective g := by
    intro c d he
    apply sub_eq_zero.mp
    apply _root_.funext
    apply h
    change ∀ j, g (c-d) j = 0
    rw [map_sub, he, sub_self]
    intro j
    rfl
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hin

def blend (f : I → Plane R) (c : I → R) : Plane R :=
  ∑ i, C (C (c i)) * f i

theorem blend_coeff (f : I → Plane R) (c : I → R) (i j : ℕ) :
    ((blend f c).coeff i).coeff j = ∑ k, c k * ((f k).coeff i).coeff j := by
  simp only [blend, finsetSum_coeff, coeff_C_mul]

def Fits (m n : ℕ) (f : Plane R) : Prop :=
  ∀ i j : ℕ, m ≤ i ∨ n ≤ j → (f.coeff i).coeff j = 0

theorem fits_of_lt {m n : ℕ} {f : Plane R}
    (hm : f.natDegree < m) (hn : height f < n) : Fits m n f := by
  intro i j h
  rcases h with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (hm.trans_le h), coeff_zero]
  · rw [← reflect_coeff]
    rw [coeff_eq_zero_of_natDegree_lt (show (reflect R f).natDegree < j from hn.trans_le h),
      coeff_zero]

theorem Fits.deg {m n : ℕ} {f : Plane R} (hf : Fits m n f) (h : f ≠ 0) :
    f.natDegree < m := by
  by_contra! hh
  have h0 := leadingCoeff_ne_zero.mpr h
  apply h0
  ext j
  rw [coeff_zero]
  exact hf _ j (.inl hh)

theorem Fits.width {m n : ℕ} {f : Plane R} (hf : Fits m n f) (h : f ≠ 0) :
    height f < n := by
  apply Fits.deg (n := m) _ (reflect_ne h)
  intro i j hh
  rw [reflect_coeff]
  exact hf _ _ hh.symm

theorem blend_fits (f : I → Plane R) (c : I → R) {m n : ℕ}
    (h : ∀ i, Fits m n (f i)) : Fits m n (blend f c) := by
  intro i j hij
  rw [blend_coeff]
  exact sum_eq_zero fun k _ ↦ by rw [h k i j hij, mul_zero]

theorem plane_dimension [StrongRankCondition R] (f : I → Plane R) {m n : ℕ}
    (hf : ∀ i, Fits m n (f i)) (h : ∀ c : I → R, blend f c = 0 → ∀ i, c i = 0) :
    Fintype.card I ≤ m*n := by
  let g (k : I) (e : Fin m × Fin n) := ((f k).coeff e.1.val).coeff e.2.val
  have hc : Fintype.card I ≤ Fintype.card (Fin m × Fin n) := by
    apply column_count g
    intro c hh
    apply h
    ext i j
    rw [coeff_zero, coeff_zero]
    by_cases hi : m ≤ i
    · exact blend_fits f c hf i j (.inl hi)
    by_cases hj : n ≤ j
    · exact blend_fits f c hf i j (.inr hj)
    rw [blend_coeff]
    exact hh (⟨i,by omega⟩,⟨j,by omega⟩)
  simpa only [Fintype.card_prod, Fintype.card_fin] using hc

def basisRow (R : Type*) [CommRing R] {m n : ℕ} (w : Fin m × Fin n) : Plane R :=
  C (X^w.2.val) * X^w.1.val

theorem basisRow_fits (R : Type*) [CommRing R] {m n : ℕ} (w : Fin m × Fin n) :
    Fits m n (basisRow R w) := by
  intro i j hij
  rw [basisRow, coeff_C_mul_X_pow]
  split
  · rename_i h
    rw [coeff_X_pow, ite_eq_right (show j ≠ w.2.val by omega)]
  · rw [coeff_zero]

theorem basisRow_blend {m n : ℕ} (c : Fin m × Fin n → R) (w : Fin m × Fin n) :
    ((blend (basisRow R) c).coeff w.1.val).coeff w.2.val = c w := by
  rw [blend_coeff, sum_eq_single w]
  · rw [basisRow, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro t _ hn
    rw [basisRow, coeff_C_mul_X_pow]
    split
    · rename_i h
      have hn' : w.2.val ≠ t.2.val := fun he ↦ hn (Prod.ext (Fin.ext h.symm) (Fin.ext he.symm))
      rw [coeff_X_pow, ite_eq_right hn', mul_zero]
    · rw [coeff_zero, mul_zero]
  · simp

theorem basisRow_independent {m n : ℕ} (c : Fin m × Fin n → R)
    (h : blend (basisRow R) c = 0) (w : Fin m × Fin n) : c w = 0 := by
  rw [← basisRow_blend c w, h, coeff_zero, coeff_zero]

theorem blend_mul (f : I → Plane R) (c : I → R) (g : Plane R) :
    blend (fun i ↦ f i * g) c = blend f c * g := by
  simp only [blend, sum_mul, mul_assoc]

theorem blend_sum (f : I → Plane R) (g : J → Plane R) (c : I ⊕ J → R) :
    blend (Sum.elim f g) c =
      blend f (fun i ↦ c (.inl i)) + blend g (fun j ↦ c (.inr j)) := by
  simp only [blend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

def cut (x y : R) : Plane R →+* R[X] :=
  (compRingHom (X+C x)).comp (mapRingHom (evalRingHom y))

theorem cut_apply (x y : R) (f : Plane R) :
    cut x y f = (f.map (evalRingHom y)).comp (X+C x) := rfl

@[simp] theorem cut_C (x y : R) (f : R[X]) : cut x y (C f) = C (f.eval y) := by
  rw [cut_apply, Polynomial.map_C, C_comp]
  rfl

@[simp] theorem cut_X (x y : R) : cut x y X = X+C x := by
  rw [cut_apply, Polynomial.map_X, X_comp]

@[simp] theorem cut_CC (x y a : R) : cut x y (C (C a)) = C a := by
  rw [cut_C, eval_C]

@[simp] theorem cut_shift (x y : R) : cut x y (X - C (C x)) = X := by
  rw [map_sub, cut_X, cut_CC, add_sub_cancel_right]

theorem cut_degree (x y : R) (f : Plane R) : (cut x y f).natDegree ≤ f.natDegree := by
  rw [cut_apply, ← taylor_apply, natDegree_taylor]
  exact natDegree_map_le

theorem cut_zero_iff (x y : R) (f : Plane R) :
    cut x y f = 0 ↔ C (X - C y) ∣ f := by
  rw [cut_apply, ← taylor_apply, taylor_eq_zero, C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [dvd_iff_isRoot, IsRoot.def]
    have hh := congrArg (fun g : R[X] ↦ g.coeff i) h
    change (evalRingHom y) (f.coeff i) = 0
    simpa only [coeff_map, coeff_zero] using hh
  · intro h
    ext i
    rw [coeff_map, coeff_zero]
    exact (dvd_iff_isRoot.mp (h i))

theorem cut_derivative (x y : R) (f : Plane R) :
    cut x y (derivative f) = derivative (cut x y f) := by
  rw [cut_apply, cut_apply, derivative_comp, derivative_map, map_add, derivative_X,
    derivative_C, add_zero, one_mul]

theorem cut_map (φ : R →+* S) (x y : R) (f : Plane R) :
    (cut x y f).map φ = cut (φ x) (φ y) (planeMap φ f) := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, Polynomial.map_add, hg, hh, map_add, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, cut_C, cut_X,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_mul, map_pow,
      planeMap_C, planeMap_X, map_mul, map_pow, cut_C, cut_X, eval_map_apply]

theorem height_derivative_le (f : Plane R) : height (derivative f) ≤ height f := by
  apply height_le_iff.mpr
  intro i
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (height_le_iff.mp le_rfl _)

theorem order_derivative {n : ℕ} {f : R[X]} (h : X^n ∣ f) :
    X^(n-1) ∣ derivative f := by
  obtain ⟨g,rfl⟩ := h
  rw [derivative_mul, derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le _ _)) _)

variable [IsDomain R]

theorem cut_common_bound {f g : Plane R} (hfg : IsRelPrime f g)
    (x y : R) {n : ℕ} (hf : X^n ∣ cut x y f) (hg : X^n ∣ cut x y g) :
    n ≤ f.natDegree + g.natDegree := by
  have hh (a : Plane R) (ha : X^n ∣ cut x y a) (h : cut x y a ≠ 0) : n ≤ a.natDegree := by
    have hu := (natDegree_le_of_dvd ha h).trans (cut_degree x y a)
    rwa [natDegree_X_pow] at hu
  by_cases h : cut x y f = 0
  · have h' : cut x y g ≠ 0 := fun e ↦
      not_isUnit_X_sub_C y (isUnit_C.mp (hfg ((cut_zero_iff _ _ _).mp h)
        ((cut_zero_iff _ _ _).mp e)))
    exact (hh _ hg h').trans (Nat.le_add_left _ _)
  · exact (hh _ hf h).trans (Nat.le_add_right _ _)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def selector (y : I → R) (i : I) : R[X] :=
  ∏ j ∈ univ.erase i, (X-C (y j))

private theorem selector_degree (y : I → R) (i : I) :
    (selector y i).natDegree ≤ Fintype.card I := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 1 := sum_le_sum fun _ _ ↦ natDegree_X_sub_C_le _
    _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_one, ← card_univ]; exact card_erase_le

private theorem selector_off (y : I → R) {i j : I} (h : i ≠ j) :
    (selector y j).eval (y i) = 0 := by
  rw [selector, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩) (by simp)

private theorem selector_on [IsDomain R] {y : I → R} (h : Function.Injective y) (i : I) :
    (selector y i).eval (y i) ≠ 0 := by
  rw [selector, eval_prod, prod_ne_zero_iff]
  intro j hj
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (h.ne (mem_erase.mp hj).1.symm)

def focus (x y : I → R) (h : I → ℕ) (e : Σ i, Fin (h i)) : Plane R :=
  C (selector y e.1) * (X - C (C (x e.1)))^e.2.val

theorem focus_fits (x y : I → R) (h : I → ℕ) {m n : ℕ} (hm : ∀ i, h i ≤ m)
    (hn : Fintype.card I < n) (e : Σ i, Fin (h i)) :
    Fits m n (focus x y h e) := by
  unfold focus
  apply fits_of_lt
  · refine (natDegree_C_mul_le _ _).trans_lt (natDegree_pow_le.trans_lt ?_)
    have h' := Nat.mul_le_mul_left e.2.val (natDegree_X_sub_C_le (C (x e.1)))
    rw [mul_one] at h'
    exact h'.trans_lt (e.2.isLt.trans_le (hm _))
  · refine (height_mul_le _ _).trans_lt ?_
    have hs := (height_C_le (selector y e.1)).trans (selector_degree y e.1)
    have ha : height (X - C (C (x e.1))) ≤ 0 := by
      refine (height_sub_le _ _).trans ?_
      exact max_le height_X.le ((height_C_le _).trans (natDegree_C _).le)
    have hb := (height_pow_le _ e.2.val).trans (Nat.mul_le_mul_left _ ha)
    rw [mul_zero] at hb
    exact lt_of_le_of_lt (add_le_add hs hb) hn

private theorem focus_value (x y : I → R) (h : I → ℕ)
    (c : (Σ i, Fin (h i)) → R) (e : Σ i, Fin (h i)) :
    (cut (x e.1) (y e.1) (blend (focus x y h) c)).coeff e.2.val =
      c e * (selector y e.1).eval (y e.1) := by
  rw [blend, map_sum, finsetSum_coeff, sum_eq_single e]
  · rw [map_mul, cut_CC, focus, map_mul, cut_C, map_pow, cut_shift, coeff_C_mul,
      coeff_C_mul_X_pow, ite_eq_left rfl]
  · rintro ⟨i,k⟩ _ hne
    rcases e with ⟨j,l⟩
    rw [map_mul, cut_CC, focus, map_mul, cut_C, map_pow]
    by_cases hh : j = i
    · subst i
      have hk : l.val ≠ k.val := fun he ↦ hne (by rw [Fin.ext he])
      dsimp only
      rw [cut_shift, coeff_C_mul, coeff_C_mul_X_pow, ite_eq_right hk, mul_zero]
    · dsimp only
      rw [selector_off y hh, map_zero, zero_mul, mul_zero, coeff_zero]
  · simp

theorem focus_independent [IsDomain R] (x y : I → R) (hy : Function.Injective y)
    (h : I → ℕ) (c : (Σ i, Fin (h i)) → R)
    (hc : ∀ i, X^(h i) ∣ cut (x i) (y i) (blend (focus x y h) c)) :
    ∀ e, c e = 0 := by
  intro e
  have hu := X_pow_dvd_iff.mp (hc e.1) _ e.2.isLt
  rw [focus_value] at hu
  exact (mul_eq_zero.mp hu).resolve_right (selector_on hy _)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R I : Type*} [CommRing R] [IsDomain R]
variable [DecompositionMonoid (Plane R)]
variable {f g : Plane R} {a b c d : ℕ}

omit [DecompositionMonoid (Plane R)] [IsDomain R] in
private theorem shifted_fits (f : Plane R) {i j : ℕ} (w : Fin i × Fin j)
    (ha : i+f.natDegree ≤ a) (hb : j+height f ≤ b) :
    Fits a b (basisRow R w * f) := by
  by_cases h : basisRow R w = 0
  · rw [h, zero_mul]
    intro _ _ _
    simp
  have hw := basisRow_fits R w
  apply fits_of_lt
  · exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_right (hw.deg h) _).trans_le ha)
  · exact (height_mul_le _ _).trans_lt ((Nat.add_lt_add_right (hw.width h) _).trans_le hb)

private theorem neg_prod_dvd {A : Type*} [CommRing A] (u v : A) : v ∣ -(u*v) :=
  dvd_neg.mpr (dvd_mul_left _ _)

private theorem shifted_independent (hg : g ≠ 0) (hfg : IsRelPrime f g)
    (u : Fin g.natDegree × Fin c → R) (v : Fin f.natDegree × Fin d → R)
    (huv : blend (basisRow R) u * f + blend (basisRow R) v * g = 0) :
    (∀ w, u w = 0) ∧ ∀ w, v w = 0 := by
  have hd : g ∣ blend (basisRow R) u := by
    apply hfg.symm.dvd_of_dvd_mul_right
    rw [eq_neg_of_add_eq_zero_left huv]
    exact neg_prod_dvd _ _
  have hz : blend (basisRow R) u = 0 := by
    by_contra h
    have hu := blend_fits (basisRow R) u (basisRow_fits R)
    exact (hu.deg h).not_ge (natDegree_le_of_dvd hd h)
  rw [hz, zero_mul, zero_add] at huv
  exact ⟨basisRow_independent _ hz, basisRow_independent _ ((mul_eq_zero.mp huv).resolve_right hg)⟩

theorem plane_intersections [StrongRankCondition R] [Fintype I]
    (x y : I → R) (hy : Function.Injective y) (h : I → ℕ)
    (hg : g ≠ 0) (hfg : IsRelPrime f g)
    (uf : ∀ i, X^(h i) ∣ cut (x i) (y i) f)
    (ug : ∀ i, X^(h i) ∣ cut (x i) (y i) g) :
    ∑ i, h i ≤ g.natDegree * height f + f.natDegree * height g := by
  classical
  let s := Fintype.card I + 1
  let A := g.natDegree + f.natDegree
  let B := height g + height f + s
  let U := Fin g.natDegree × Fin (height g+s)
  let V := Fin f.natDegree × Fin (height f+s)
  let W := Σ i, Fin (h i)
  let m : U ⊕ V ⊕ W → Plane R := Sum.elim
    (fun w ↦ basisRow R w * f) (Sum.elim (fun w ↦ basisRow R w * g) (focus x y h))
  have hb : ∀ i, Fits A B (m i) := by
    rintro (i|i|i)
    · exact shifted_fits f i le_rfl (by dsimp [B]; omega)
    · exact shifted_fits g i (by dsimp [A]; omega) (by dsimp [B]; omega)
    · apply focus_fits x y h _ _ i
      · exact fun i ↦ by
          rw [show A = f.natDegree+g.natDegree from Nat.add_comm ..]
          exact cut_common_bound hfg _ _ (uf i) (ug i)
      · dsimp [B,s]
        omega
  have hfree : ∀ z : U ⊕ V ⊕ W → R, blend m z = 0 → ∀ i, z i = 0 := by
    intro z hz
    let u (w : U) := z (.inl w)
    let v (w : V) := z (.inr (.inl w))
    let t (w : W) := z (.inr (.inr w))
    unfold m at hz
    rw [blend_sum, blend_sum, blend_mul, blend_mul] at hz
    change blend (basisRow R) u * f +
      (blend (basisRow R) v * g + blend (focus x y h) t) = 0 at hz
    rw [← add_assoc] at hz
    have ht : ∀ w, t w = 0 := by
      apply focus_independent x y hy h t
      intro i
      rw [eq_neg_of_add_eq_zero_right hz, map_neg, map_add, map_mul, map_mul]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right (uf i) _)
        (dvd_mul_of_dvd_right (ug i) _))
    have ht' : blend (focus x y h) t = 0 := by simp [blend, ht]
    rw [ht', add_zero] at hz
    obtain ⟨hu,hv⟩ := shifted_independent hg hfg u v hz
    rintro (i|i|i)
    · exact hu i
    · exact hv i
    · exact ht i
  have hc := plane_dimension m hb hfree
  simp only [U,V,W,A,B,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
    Fintype.card_fin] at hc
  nlinarith only [hc]

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I]

def rowBlend (f : I → R[X]) (c : I → R) : R[X] := ∑ i, C (c i) * f i

theorem rowBlend_coeff (f : I → R[X]) (c : I → R) (j : ℕ) :
    (rowBlend f c).coeff j = ∑ i, c i * (f i).coeff j := by
  simp only [rowBlend, finsetSum_coeff, coeff_C_mul]

theorem rowBlend_bound (f : I → R[X]) (c : I → R) {t : ℕ}
    (h : ∀ i, (f i).natDegree < t) {j : ℕ} (hj : t ≤ j) :
    (rowBlend f c).coeff j = 0 := by
  rw [rowBlend_coeff]
  exact sum_eq_zero fun i _ ↦ by
    rw [coeff_eq_zero_of_natDegree_lt ((h i).trans_le hj), mul_zero]

variable {t : ℕ}

def monoBlend (c : Fin t → R) := rowBlend (fun i : Fin t ↦ (X:R[X])^i.val) c

theorem monoBlend_coeff (c : Fin t → R) (i : Fin t) : (monoBlend c).coeff i.val = c i := by
  rw [monoBlend, rowBlend_coeff, sum_eq_single i]
  · rw [coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [coeff_X_pow, ite_eq_right (show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)), mul_zero]
  · simp

theorem monoBlend_degree (c : Fin t → R) (hc : monoBlend c ≠ 0) :
    (monoBlend c).natDegree < t := by
  by_contra! h
  apply leadingCoeff_ne_zero.mpr hc
  exact rowBlend_bound _ _ (t := t) (fun i ↦ by
    exact natDegree_pow_le.trans_lt ((Nat.mul_le_mul_left _ natDegree_X_le).trans_lt
      (by rw [mul_one]; exact i.isLt))) h

theorem monoBlend_zero (c : Fin t → R) (hc : monoBlend c = 0) (i : Fin t) :
    c i = 0 := by rw [← monoBlend_coeff c i, hc, coeff_zero]

abbrev Slots (t : ℕ) := Fin t ⊕ Fin t

def colPair (t : ℕ) (a b : R[X]) : Slots t → R[X] :=
  Sum.elim (fun i ↦ X^i.val * a) (fun j ↦ X^j.val * b)

theorem colPair_map (φ : R →+* S) (a b : R[X]) (i : Slots t) :
    (colPair t a b i).map φ = colPair t (a.map φ) (b.map φ) i := by
  cases i <;> simp only [colPair, Sum.elim_inl, Sum.elim_inr, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

theorem colPair_degree {a b : R[X]} (ha : a.natDegree ≤ t) (hb : b.natDegree ≤ t)
    (i : Slots t) : (colPair t a b i).natDegree < t+t := by
  have hu {f : R[X]} (hf : f.natDegree ≤ t) (i : Fin t) :
      ((X:R[X])^i.val * f).natDegree < t+t := by
    refine natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le ?_ hf)
    exact natDegree_pow_le.trans_lt ((Nat.mul_le_mul_left _ natDegree_X_le).trans_lt
      (by rw [mul_one]; exact i.isLt))
  cases i with
  | inl i => exact hu ha i
  | inr i => exact hu hb i

theorem colPair_eq (a b : R[X]) (c : Slots t → R) :
    rowBlend (colPair t a b) c = monoBlend (fun i ↦ c (.inl i)) * a +
      monoBlend (fun i ↦ c (.inr i)) * b := by
  simp only [monoBlend, rowBlend, Fintype.sum_sum_type, colPair, Sum.elim_inl,
    Sum.elim_inr, sum_mul, mul_assoc]

theorem colPair_independent {K : Type*} [Field K] {a b : K[X]}
    (ha : a.natDegree = t) (ht : 0 < t) (hab : IsRelPrime a b)
    (c : Slots t → K) (h : rowBlend (colPair t a b) c = 0) (i : Slots t) :
    c i = 0 := by
  have ha' : a ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at ha
    omega
  rw [colPair_eq] at h
  have hd : a ∣ monoBlend (fun i ↦ c (.inr i)) := by
    apply hab.dvd_of_dvd_mul_right
    rw [eq_neg_of_add_eq_zero_right h]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hz : monoBlend (fun i ↦ c (.inr i)) = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd hd hn
    rw [ha] at hle
    exact (monoBlend_degree _ hn).not_ge hle
  rw [hz, zero_mul, add_zero] at h
  cases i with
  | inl i => exact monoBlend_zero _ ((mul_eq_zero.mp h).resolve_right ha') i
  | inr i => exact monoBlend_zero _ hz i

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K] {t : ℕ}

def coefficientMatrix (t : ℕ) (a b : R[X]) : Matrix (Slots t) (Slots t) R :=
  Matrix.of fun i j ↦ (colPair t a b j).coeff (finSumFinEquiv i).val

def planeDet (t : ℕ) (a b : R[X]) := (coefficientMatrix t a b).det

theorem planeDet_map (φ : R →+* S) (a b : R[X]) :
    φ (planeDet t a b) = planeDet t (a.map φ) (b.map φ) := by
  unfold planeDet
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change φ ((colPair t a b j).coeff (finSumFinEquiv i).val) =
    (colPair t (a.map φ) (b.map φ) j).coeff (finSumFinEquiv i).val
  rw [← colPair_map, coeff_map]

private theorem rowBlend_mulVec (a b : R[X]) (c : Slots t → R) (i : Slots t) :
    (rowBlend (colPair t a b) c).coeff (finSumFinEquiv i).val =
      (coefficientMatrix t a b).mulVec c i := by
  rw [rowBlend_coeff, Matrix.mulVec_apply]
  unfold dotProduct
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

theorem planeDet_ne_zero {a b : K[X]} (ha : a.natDegree = t) (hb : b.natDegree ≤ t)
    (ht : 0 < t) (hab : IsRelPrime a b) : planeDet t a b ≠ 0 := by
  unfold planeDet
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro c d he
  apply sub_eq_zero.mp
  funext i
  apply colPair_independent ha ht hab (c-d) _ i
  ext k
  rw [coeff_zero]
  by_cases hk : k < t+t
  · obtain ⟨j,hj⟩ := (finSumFinEquiv (m := t) (n := t)).surjective ⟨k,hk⟩
    have h := rowBlend_mulVec a b (c-d) j
    rw [hj, Matrix.mulVec_sub, he, sub_self] at h
    exact h
  · exact rowBlend_bound _ _ (colPair_degree ha.le hb) (le_of_not_gt hk)

theorem planeDet_combination {a b : R[X]} (ha : a.natDegree ≤ t) (hb : b.natDegree ≤ t)
    (ht : 0 < t) :
    ∃ u v : R[X], C (planeDet t a b) = u*a + v*b := by
  let M := coefficientMatrix t a b
  let i₀ : Slots t := finSumFinEquiv.symm ⟨0,by omega⟩
  let c : Slots t → R := fun j ↦ M.adjugate j i₀
  have h : rowBlend (colPair t a b) c = C (planeDet t a b) := by
    ext k
    rw [coeff_C]
    by_cases hk : k < t+t
    · let i : Slots t := finSumFinEquiv.symm ⟨k,hk⟩
      have he : finSumFinEquiv i = (⟨k,hk⟩ : Fin (t+t)) :=
        finSumFinEquiv.apply_symm_apply _
      have hz : i = i₀ ↔ k = 0 := by
        simp only [i, i₀, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq]
      have h := rowBlend_mulVec a b c i
      have hh : M.mulVec c i = (M*M.adjugate) i i₀ := by
        rw [Matrix.mulVec_apply, Matrix.mul_apply]
        rfl
      change _ = M.mulVec c i at h
      rw [he, hh, M.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
      simp only [hz] at h
      rw [h]
      change M.det * _ = if k = 0 then M.det else _
      split <;> simp
    · rw [rowBlend_bound _ _ (colPair_degree ha hb) (le_of_not_gt hk),
        ite_eq_right (show k ≠ 0 by omega)]
  rw [colPair_eq] at h
  exact ⟨_,_,h.symm⟩

theorem planeDet_vanish {a b : R[X]} (ha : a.natDegree ≤ t) (hb : b.natDegree ≤ t)
    (ht : 0 < t) (φ : R[X] →+* S) {d : S} (h₁ : d ∣ φ a) (h₂ : d ∣ φ b) :
    d ∣ φ (C (planeDet t a b)) := by
  obtain ⟨u,v,h⟩ := planeDet_combination ha hb ht
  rw [h, map_add, map_mul, map_mul]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R] {t d e : ℕ}

theorem planeDet_degree {a b : (Plane R)[X]}
    (ha : ∀ i, (a.coeff i).natDegree ≤ d) (hb : ∀ i, (b.coeff i).natDegree ≤ d) :
    (planeDet t a b).natDegree ≤ (t+t)*d := by
  have hx {f : (Plane R)[X]} (hf : ∀ i, (f.coeff i).natDegree ≤ d) (i j : ℕ) :
      ((X^i*f).coeff j).natDegree ≤ d := by
    rw [coeff_X_pow_mul']
    split
    · exact hf _
    · simp
  unfold planeDet
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
    (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Slots t, d := by
      apply sum_le_sum
      intro i _
      change ((colPair t a b i).coeff _).natDegree ≤ d
      cases i with
      | inl i => exact hx ha _ _
      | inr i => exact hx hb _ _
    _ = _ := by simp [Slots, Fintype.card_sum]

theorem planeDet_height {a b : (Plane R)[X]}
    (ha : ∀ i, height (a.coeff i) ≤ e) (hb : ∀ i, height (b.coeff i) ≤ e) :
    height (planeDet t a b) ≤ (t+t)*e := by
  rw [height, planeDet_map]
  apply planeDet_degree
  · intro i
    rw [coeff_map]
    exact ha i
  · intro i
    rw [coeff_map]
    exact hb i

end Erdos11.PrimePlane
end

#print axioms Erdos11.PrimePlane.basisRow_blend
#print axioms Erdos11.PrimePlane.basisRow_fits
#print axioms Erdos11.PrimePlane.basisRow_independent
#print axioms Erdos11.PrimePlane.blend_coeff
#print axioms Erdos11.PrimePlane.blend_fits
#print axioms Erdos11.PrimePlane.blend_mul
#print axioms Erdos11.PrimePlane.blend_sum
#print axioms Erdos11.PrimePlane.colPair_degree
#print axioms Erdos11.PrimePlane.colPair_eq
#print axioms Erdos11.PrimePlane.colPair_independent
#print axioms Erdos11.PrimePlane.colPair_map
#print axioms Erdos11.PrimePlane.column_count
#print axioms Erdos11.PrimePlane.cut_C
#print axioms Erdos11.PrimePlane.cut_CC
#print axioms Erdos11.PrimePlane.cut_X
#print axioms Erdos11.PrimePlane.cut_apply
#print axioms Erdos11.PrimePlane.cut_common_bound
#print axioms Erdos11.PrimePlane.cut_degree
#print axioms Erdos11.PrimePlane.cut_derivative
#print axioms Erdos11.PrimePlane.cut_map
#print axioms Erdos11.PrimePlane.cut_shift
#print axioms Erdos11.PrimePlane.cut_zero_iff
#print axioms Erdos11.PrimePlane.fits_of_lt
#print axioms Erdos11.PrimePlane.focus_fits
#print axioms Erdos11.PrimePlane.focus_independent
#print axioms Erdos11.PrimePlane.height_C
#print axioms Erdos11.PrimePlane.height_C_le
#print axioms Erdos11.PrimePlane.height_X
#print axioms Erdos11.PrimePlane.height_add_le
#print axioms Erdos11.PrimePlane.height_derivative_le
#print axioms Erdos11.PrimePlane.height_le_iff
#print axioms Erdos11.PrimePlane.height_mul
#print axioms Erdos11.PrimePlane.height_mul_le
#print axioms Erdos11.PrimePlane.height_of_dvd
#print axioms Erdos11.PrimePlane.height_one
#print axioms Erdos11.PrimePlane.height_pow
#print axioms Erdos11.PrimePlane.height_pow_le
#print axioms Erdos11.PrimePlane.height_prod_le
#print axioms Erdos11.PrimePlane.height_sub_le
#print axioms Erdos11.PrimePlane.height_sum_le
#print axioms Erdos11.PrimePlane.height_zero
#print axioms Erdos11.PrimePlane.monoBlend_coeff
#print axioms Erdos11.PrimePlane.monoBlend_degree
#print axioms Erdos11.PrimePlane.monoBlend_zero
#print axioms Erdos11.PrimePlane.order_derivative
#print axioms Erdos11.PrimePlane.planeDet_combination
#print axioms Erdos11.PrimePlane.planeDet_degree
#print axioms Erdos11.PrimePlane.planeDet_height
#print axioms Erdos11.PrimePlane.planeDet_map
#print axioms Erdos11.PrimePlane.planeDet_ne_zero
#print axioms Erdos11.PrimePlane.planeDet_vanish
#print axioms Erdos11.PrimePlane.planeMap_C
#print axioms Erdos11.PrimePlane.planeMap_X
#print axioms Erdos11.PrimePlane.planeMap_coeff
#print axioms Erdos11.PrimePlane.planeMap_deg
#print axioms Erdos11.PrimePlane.planeMap_height
#print axioms Erdos11.PrimePlane.plane_dimension
#print axioms Erdos11.PrimePlane.plane_intersections
#print axioms Erdos11.PrimePlane.reflect_C
#print axioms Erdos11.PrimePlane.reflect_X
#print axioms Erdos11.PrimePlane.reflect_coeff
#print axioms Erdos11.PrimePlane.reflect_ne
#print axioms Erdos11.PrimePlane.reflect_twice
#print axioms Erdos11.PrimePlane.rowBlend_bound
#print axioms Erdos11.PrimePlane.rowBlend_coeff
#print axioms Erdos11.PrimePlane.Fits.deg
#print axioms Erdos11.PrimePlane.Fits.width
#print axioms Erdos11.PrimePlane.basisRow.eq_1
#print axioms Erdos11.PrimePlane.blend.eq_1
#print axioms Erdos11.PrimePlane.colPair.eq_1
#print axioms Erdos11.PrimePlane.focus.congr_simp
#print axioms Erdos11.PrimePlane.focus.eq_1
#print axioms Erdos11.PrimePlane.height.eq_1
#print axioms Erdos11.PrimePlane.monoBlend.eq_1
#print axioms Erdos11.PrimePlane.rowBlend.eq_1
#print axioms Erdos11.PrimePlane.selector.eq_1
