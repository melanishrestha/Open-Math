module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.Ring
public import PrimeFactors
public import PrimeJets

@[expose] public section
noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

def Leibniz (D : AddMonoid.End R) := ∀ a b, D (a*b) = D a*b+a*D b

theorem Leibniz.one {D : AddMonoid.End R} (h : Leibniz D) : D 1 = 0 := by
  have H := h 1 1
  rw [one_mul,mul_one,one_mul] at H
  exact (add_left_cancel ((add_zero (D 1)).trans H)).symm

def coeffAction (D : AddMonoid.End R) : AddMonoid.End R[X] :=
  let a : R[X] ≃+ (ℕ →₀ R) := AddMonoidAlgebra.coeffAddEquiv
  a.symm.toAddMonoidHom.comp ((Finsupp.mapRange.addMonoidHom D).comp a.toAddMonoidHom)

theorem coeffAction_coeff (D : AddMonoid.End R) (f : R[X]) (n : ℕ) :
    (coeffAction D f).coeff n = D (f.coeff n) := rfl

theorem coeffAction_leibniz {D : AddMonoid.End R} (h : Leibniz D) :
    Leibniz (coeffAction D) := by
  intro a b
  ext n
  simp only [coeffAction_coeff, coeff_add, coeff_mul, map_sum, h _, sum_add_distrib]

def action (D : AddMonoid.End R) (a : R) : AddMonoid.End R[X] :=
  coeffAction D + (show AddMonoid.End R[X] from
    (AddMonoidHom.mulLeft (C a)).comp derivative.toAddMonoidHom)

theorem action_apply (D : AddMonoid.End R) (a : R) (f : R[X]) :
    action D a f = coeffAction D f + C a * derivative f := rfl

theorem action_leibniz {D : AddMonoid.End R} (h : Leibniz D) (a : R) : Leibniz (action D a) := by
  intro f g
  rw [action_apply, coeffAction_leibniz h f g, derivative_mul, action_apply, action_apply]
  ring

theorem action_C (D : AddMonoid.End R) (a b : R) : action D a (C b) = C (D b) := by
  rw [action_apply, derivative_C, mul_zero, add_zero]
  ext n
  rw [coeffAction_coeff, coeff_C,coeff_C]
  split <;> simp

theorem action_X {D : AddMonoid.End R} (h : Leibniz D) (a : R) :
    action D a X = C a := by
  have hz : coeffAction D X = 0 := by
    ext i
    rw [coeffAction_coeff, coeff_X, coeff_zero]
    split
    · exact h.one
    · exact map_zero _
  rw [action_apply, hz, zero_add, derivative_X, mul_one]

theorem action_degree (D : AddMonoid.End R) (a : R) (f : R[X]) :
    (action D a f).natDegree ≤ f.natDegree := by
  rw [action_apply]
  have hc : (coeffAction D f).natDegree ≤ f.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeffAction_coeff, coeff_eq_zero_of_natDegree_lt hn, map_zero]
  exact (natDegree_add_le _ _).trans (max_le hc
    ((natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (Nat.sub_le _ _))))

theorem action_map (φ : R →+* S) {D : AddMonoid.End R} {E : AddMonoid.End S}
    (h : ∀ x, φ (D x) = E (φ x)) (a : R) (f : R[X]) :
    (action D a f).map φ = action E (φ a) (f.map φ) := by
  have hc : (coeffAction D f).map φ = coeffAction E (f.map φ) := by
    ext i
    rw [coeff_map,coeffAction_coeff,coeffAction_coeff,coeff_map,h]
  rw [action_apply, action_apply, Polynomial.map_add, hc, Polynomial.map_mul,
    Polynomial.map_C, derivative_map]

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

theorem exists_descend (φ : R →+* S) (hs : Function.Surjective φ)
    {D : AddMonoid.End R} (hd : Leibniz D) (hk : ∀ x, φ x = 0 → φ (D x) = 0) :
    ∃ E : AddMonoid.End S, Leibniz E ∧ ∀ x, φ (D x) = E (φ x) := by
  have hs' := hs
  choose f hf using hs'
  let A : S → S := fun y ↦ φ (D (f y))
  have he (x : R) : φ (D x) = A (φ x) := by
    have h := hk (x-f (φ x)) (by rw [map_sub, hf, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h
  let E : AddMonoid.End S :=
    { toFun := A
      map_zero' := by simpa only [map_zero] using (he 0).symm
      map_add' := by
        intro a b
        obtain ⟨x,rfl⟩ := hs a
        obtain ⟨y,rfl⟩ := hs b
        rw [← map_add, ← he, ← he, ← he, map_add, map_add] }
  refine ⟨E,?_,he⟩
  intro a b
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨y,rfl⟩ := hs b
  change A _ = A _ * _ + _ * A _
  rw [← map_mul, ← he, ← he, ← he, hd, map_add, map_mul, map_mul]

def ordinary (R : Type*) [CommRing R] : AddMonoid.End R[X] := derivative.toAddMonoidHom

theorem ordinary_leibniz : Leibniz (ordinary R) := fun _ _ ↦ derivative_mul

def jetD (g : Plane R) : AddMonoid.End (Plane R)[X] := action (ordinary R[X]) g

theorem jetD_leibniz (g : Plane R) : Leibniz (R := (Plane R)[X]) (jetD g) :=
  action_leibniz ordinary_leibniz g

theorem jetD_C (g a : Plane R) : jetD g (C a) = C (derivative a) := action_C _ _ _

theorem jetD_X (g : Plane R) : jetD g X = C g := action_X ordinary_leibniz _

theorem jetD_degree (g : Plane R) (a : (Plane R)[X]) (n : ℕ) :
    ((jetD g)^[n] a).natDegree ≤ a.natDegree := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (action_degree _ _ _).trans ih

theorem rows_derivative {d e : ℕ} {a : (Plane R)[X]} (h : Rows d e a) :
    Rows d e (derivative a) := by
  intro i
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, ← C_eq_natCast, ← C_1,
    ← map_add, mul_comm]
  simpa only [zero_add] using (Box.const ((i:R)+1)).mul (h (i+1))

theorem rows_jetD {d e : ℕ} {a : (Plane R)[X]} (h : Rows d e a) (g : Plane R) :
    Rows (g.natDegree+d) (height g+e) (jetD g a) := by
  rw [jetD, action_apply]
  apply Rows.add _ ((rows_derivative h).mul (Box.all g))
  intro i
  rw [coeffAction_coeff]
  exact (h i).deriv.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem rows_iterate {d e : ℕ} {a : (Plane R)[X]} (h : Rows d e a) (g : Plane R) (n : ℕ) :
    Rows (n*g.natDegree+d) (n*height g+e) ((jetD g)^[n] a) := by
  induction n with
  | zero => simpa only [zero_mul,zero_add,Function.iterate_zero_apply] using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    convert rows_jetD ih g using 1 <;> ring

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R] {p : ℕ}

theorem action_specialise {g : Plane R} (x y : R) (z : R[X])
    (h : X^(p-1) ∣ cut x y g - derivative z) (a : (Plane R)[X]) :
    X^(p-1) ∣ specialise x y z (jetD g a) - derivative (specialise x y z a) := by
  induction a using Polynomial.induction_on with
  | C a =>
    rw [jetD_C, specialise_C, specialise_C, cut_derivative, sub_self]
    exact dvd_zero _
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact dvd_add ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, jetD_leibniz g _ _, map_add,
      map_mul (specialise x y z) _ X, map_mul (specialise x y z) _ (jetD g X),
      map_mul (specialise x y z) _ X,
      jetD_X, specialise_C, specialise_X, derivative_mul, add_sub_add_comm,
      ← sub_mul, ← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

theorem action_order {g : Plane R} (x y : R) (z : R[X])
    (h : X^(p-1) ∣ cut x y g - derivative z) (a : (Plane R)[X]) {r : ℕ}
    (hr : r ≤ p) (ha : X^r ∣ specialise x y z a) (n : ℕ) :
    X^(r-n) ∣ specialise x y z ((jetD g)^[n] a) :=
  iterate_jet_order (jetD g) (specialise x y z) (action_specialise x y z h) a hr ha n

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R K E : Type*} [CommRing R] [Field K] [Field E] {p t : ℕ}
variable [Fact p.Prime] [CharP K p] [CharP E p]

theorem reduced_iterates (κ : R[X] →+* K) (hκ : Function.Injective κ)
    {f : Plane R} (hpos : 0 < f.natDegree) (hshort : f.natDegree < p)
    (φ : K[X] →+* E) (hs : Function.Surjective φ)
    (hk : ∀ a, φ a = 0 ↔ (f.map κ).comp (X^p) ∣ a)
    (J : (Plane R)[X]) (hJ : J.map (φ.comp (mapRingHom κ)) ≠ 0)
    (hdeg : J.natDegree ≤ t) (ht : t < p) (q : E[X]) (hq : Prime q) :
    ∃ n ≤ t, ¬q ∣ (((jetD (jetDir p f))^[n] J).map (φ.comp (mapRingHom κ))) := by
  have hker (a : K[X]) (h : φ a = 0) : φ (ordinary K a) = 0 := by
    obtain ⟨g,rfl⟩ := (hk _).mp h
    apply (hk _).mpr
    change _ ∣ derivative _
    rw [derivative_mul, derivative_comp, derivative_X_pow, CharP.cast_eq_zero K p,
      map_zero, zero_mul, zero_mul, zero_mul, zero_add]
    exact dvd_mul_right _ _
  obtain ⟨D,hd,hD⟩ := exists_descend φ hs ordinary_leibniz hker
  let ψ := φ.comp (mapRingHom κ)
  let G := jetDir p f
  let A := action D (ψ G)
  have hcomm (a : Plane R) : ψ (ordinary R[X] a) = D (ψ a) := by
    change φ ((derivative a).map κ) = D (φ (a.map κ))
    rw [← derivative_map]
    exact hD _
  have hpow (n : ℕ) : ((jetD G)^[n] J).map ψ = A^[n] (J.map ψ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (action_map ψ hcomm _ _).trans (congrArg A ih)
  have hc (a : K[X]) : A (C (φ a)) = C (φ (derivative a)) := by
    rw [show A = action D (ψ G) from rfl, action_C, ← hD]
    rfl
  have hx : A X = C (φ (jetCoefficient p (f.map κ))) := by
    rw [show A = action D (ψ G) from rfl, action_X hd]
    change C (φ ((jetDir p f).map κ)) = _
    rw [jetDir_map]
    rfl
  have h₁ : 0 < (f.map κ).natDegree := by rwa [natDegree_map_eq_of_injective hκ]
  have h₂ : (f.map κ).natDegree < p := by rwa [natDegree_map_eq_of_injective hκ]
  have h₃ : (J.map ψ).natDegree ≤ t := natDegree_map_le.trans hdeg
  obtain ⟨n,hn,hne⟩ := inseparable_jet_coprime h₁ h₂ φ hs hk A (action_leibniz hd _)
    hc hx _ hJ (h₃.trans_lt ht) _ hq
  exact ⟨n,hn.trans h₃,fun h ↦ hne ((hpow n) ▸ h)⟩

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R K : Type*} [CommRing R] [Field K] {q A B P : K[X]}

theorem only_one_bad (hq : Prime q) (ha : ¬q ∣ A)
    {c d : K} (hc : q ∣ A + C c * B) (hd : q ∣ A + C d * B) :
    c = d := by
  by_contra hn
  have h : q ∣ C (d-c) * A := by
    convert dvd_sub (dvd_mul_of_dvd_right hc (C d)) (dvd_mul_of_dvd_right hd (C c)) using 1
    rw [map_sub]
    ring
  have h' := (hq.dvd_or_dvd h).resolve_right ha
  exact hq.not_isUnit (isUnit_of_dvd_unit h'
    ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hn))).map C))

theorem forbidden_scalars (φ : R →+* K) (hφ : Function.Injective φ)
    (hp : P ≠ 0) (ha : IsRelPrime P A) (B : K[X]) :
    ∃ s : Finset R, ∀ c ∉ s, IsRelPrime P (A+C (φ c)*B) := by
  classical
  revert ha
  refine prime_powers_induction (P := fun f ↦ IsRelPrime f A →
    ∃ s : Finset R, ∀ c ∉ s, IsRelPrime f (A+C (φ c)*B)) P hp ?_ ?_
  · intro a hu _
    exact ⟨∅,fun _ _ _ h _ ↦ isUnit_of_dvd_unit h hu⟩
  · intro a g m hq hm _ _ ih ha
    have hag : IsRelPrime a A :=
      ha.of_dvd_left ((dvd_pow_self a hm.ne').trans (dvd_mul_right _ _))
    obtain ⟨s,hs⟩ := ih (ha.of_dvd_left (dvd_mul_left _ _))
    have hh : ∃ t : Finset R, ∀ c ∉ t, ¬a ∣ A + C (φ c)*B := by
      by_cases h : ∃ c, a ∣ A + C (φ c)*B
      · obtain ⟨d,hd⟩ := h
        exact ⟨{d},fun c hc he ↦ hc (mem_singleton.mpr
          (hφ (only_one_bad hq (hq.irreducible.isRelPrime_iff_not_dvd.mp hag) he hd)))⟩
      · exact ⟨∅,fun c _ he ↦ h ⟨c,he⟩⟩
    obtain ⟨t,ht⟩ := hh
    refine ⟨s∪t,fun c hc ↦ ?_⟩
    rw [mem_union,not_or] at hc
    exact (hq.irreducible.isRelPrime_iff_not_dvd.mpr (ht c hc.2)).pow_left.mul_left (hs c hc.1)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R K α : Type*} [CommRing R] [Infinite R] [Field K]

theorem choose_coprime (φ : R →+* K) (hφ : Function.Injective φ)
    (A : α → K[X]) (P : α → Prop) (hp : ∃ a, P a)
    (hc : ∀ a b, P a → P b → ∀ c : R, ∃ d, P d ∧ A d = A a + C (φ c) * A b)
    (hw : ∀ q : K[X], Prime q → ∃ a, P a ∧ ¬q ∣ A a)
    (F : K[X]) (hf : F ≠ 0) :
    ∃ a, P a ∧ IsRelPrime F (A a) := by
  classical
  refine prime_powers_induction (P := fun f ↦ ∃ a, P a ∧ IsRelPrime f (A a)) F hf ?_ ?_
  · intro f hu
    obtain ⟨a,ha⟩ := hp
    exact ⟨a,ha,fun _ h _ ↦ isUnit_of_dvd_unit h hu⟩
  · intro q g m hq _ hg _ ih
    obtain ⟨a,ha,hg'⟩ := ih
    by_cases h : q ∣ A a
    · obtain ⟨b,hb,hn⟩ := hw q hq
      obtain ⟨s,hs⟩ := forbidden_scalars φ hφ hg hg' (A b)
      obtain ⟨c,hh⟩ := Infinite.exists_notMem_finset (insert 0 s)
      rw [mem_insert, not_or] at hh
      obtain ⟨d,hd,he⟩ := hc a b ha hb c
      refine ⟨d,hd,?_⟩
      rw [he]
      apply IsRelPrime.mul_left _ (hs _ hh.2)
      apply IsRelPrime.pow_left
      apply hq.irreducible.isRelPrime_iff_not_dvd.mpr
      intro hu
      have hu' := (dvd_add_right h).mp hu
      have hv := (hq.dvd_or_dvd hu').resolve_right hn
      have hn' : φ c ≠ 0 := by rw [← map_zero φ]; exact fun h ↦ hh.1 (hφ h)
      exact hq.not_isUnit (isUnit_of_dvd_unit hv ((isUnit_iff_ne_zero.mpr hn').map C))
    · exact ⟨a,ha,(hq.irreducible.isRelPrime_iff_not_dvd.mpr h).pow_left.mul_left hg'⟩

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R K : Type*} [CommRing R] [Infinite R] [Field K] {d e m : ℕ}

def Vanishing (P : (Plane R)[X] → Prop) (V : Plane R) :=
  ∀ (x y : R) (z : R[X]) (n : ℕ),
    (∀ a, P a → X^n ∣ specialise x y z a) → X^n ∣ cut x y V

theorem eliminate (ψ : Plane R →+* K) (hi : Function.Injective (ψ.comp (C.comp C)))
    (P : (Plane R)[X] → Prop) (J : (Plane R)[X]) (hJ : P J) (hne : ψ J.leadingCoeff ≠ 0)
    (hm : 0 < m) (ht : J.natDegree ≤ m) (hd : ∀ a, P a → a.natDegree ≤ J.natDegree)
    (hr : ∀ a, P a → Rows d e a)
    (hc : ∀ a b, P a → P b → ∀ c : R, P (a+C (C (C c))*b))
    (hw : ∀ q : K[X], Prime q → ∃ a, P a ∧ ¬q ∣ a.map ψ) :
    ∃ V, ψ V ≠ 0 ∧ Box ((m+m)*d) ((m+m)*e) V ∧ Vanishing P V := by
  by_cases hz : J.natDegree = 0
  · refine ⟨J.coeff 0,?_,?_,?_⟩
    · rwa [← coeff_natDegree,hz] at hne
    · exact (hr J hJ 0).mono (Nat.le_mul_of_pos_left _ (by omega))
        (Nat.le_mul_of_pos_left _ (by omega))
    · intro x y z n h
      have hh := h J hJ
      rwa [eq_C_of_natDegree_eq_zero hz,specialise_C] at hh
  have hcoeff : (J.map ψ).coeff J.natDegree ≠ 0 := by
    rw [coeff_map, coeff_natDegree]
    exact hne
  have hmap : J.map ψ ≠ 0 := fun he ↦ hcoeff (by rw [he,coeff_zero])
  have he : (J.map ψ).natDegree = J.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le hcoeff
  obtain ⟨U,hU,hcop⟩ := choose_coprime (ψ.comp (C.comp C)) hi
    (fun a : (Plane R)[X] ↦ a.map ψ) P ⟨J,hJ⟩ (fun a b ha hb c ↦
      ⟨_,hc a b ha hb c, by rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]; rfl⟩)
    hw _ hmap
  refine ⟨planeDet J.natDegree J U,?_,?_,?_⟩
  · rw [planeDet_map]
    exact planeDet_ne_zero he (natDegree_map_le.trans (hd _ hU)) (Nat.pos_of_ne_zero hz) hcop
  · exact ⟨(planeDet_degree (fun i ↦ (hr J hJ i).deg) (fun i ↦ (hr U hU i).deg)).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add ht ht)),
      (planeDet_height (fun i ↦ (hr J hJ i).width) (fun i ↦ (hr U hU i).width)).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add ht ht))⟩
  · intro x y z n h
    rw [← specialise_C x y z]
    exact planeDet_vanish le_rfl (hd U hU) (Nat.pos_of_ne_zero hz)
      (specialise x y z) (h J hJ) (h U hU)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R] {d e m : ℕ} {g : Plane R} {J : (Plane R)[X]}

def Follows (g : Plane R) (J a : (Plane R)[X]) :=
  ∀ (x y : R) (z : R[X]) (n : ℕ),
    (∀ i ≤ J.natDegree, X^n ∣ specialise x y z ((jetD g)^[i] J)) →
    X^n ∣ specialise x y z a

structure Candidate (d e : ℕ) (g : Plane R) (J a : (Plane R)[X]) : Prop where
  degree : a.natDegree ≤ J.natDegree
  rows : Rows d e a
  follows : Follows g J a

theorem candidate_iterate (h : Rows d e J) (g : Plane R) (hm : J.natDegree ≤ m)
    (i : ℕ) (hi : i ≤ J.natDegree) :
    Candidate (m*g.natDegree+d) (m*height g+e) g J ((jetD g)^[i] J) := by
  refine ⟨jetD_degree g J i,?_,fun _ _ _ _ h ↦ h i hi⟩
  exact (rows_iterate h g i).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hi.trans hm)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hi.trans hm)) _)

theorem candidate_add {a b : (Plane R)[X]} (ha : Candidate d e g J a)
    (hb : Candidate d e g J b) (c : R) : Candidate d e g J (a+C (C (C c))*b) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le ha.degree
    ((natDegree_C_mul_le _ _).trans hb.degree)),ha.rows.add ?_,?_⟩
  · simpa only [zero_add] using hb.rows.mul (Box.const c)
  · intro x y z n h
    rw [map_add, map_mul]
    exact dvd_add (ha.follows _ _ _ _ h) (dvd_mul_of_dvd_right (hb.follows _ _ _ _ h) _)

theorem candidate_vanish {V : Plane R} (hv : Vanishing (Candidate d e g J) V)
    {x y : R} (z : R[X]) {n : ℕ}
    (h : ∀ i ≤ J.natDegree, X^n ∣ specialise x y z ((jetD g)^[i] J)) :
    X^n ∣ cut x y V :=
  hv x y z n fun _ ha ↦ ha.follows x y z n h

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R K E : Type*} [CommRing R] [Field K] [Field E] {d e m p : ℕ}

structure Envelope (d e m : ℕ) (F g : Plane R) (J : (Plane R)[X]) (V : Plane R) : Prop where
  avoids : ¬F ∣ V
  size : Box ((m+m)*(m*g.natDegree+d)) ((m+m)*(m*height g+e)) V
  vanishes : Vanishing (Candidate (m*g.natDegree+d) (m*height g+e) g J) V

variable [IsDomain R] [Infinite R] [Fact p.Prime] [CharP K p] [CharP E p]

omit [Infinite R] in
theorem scalar_injective (ψ : Plane R →+* E) {F : Plane R}
    (hf : 0 < F.natDegree) (hk : ∀ a, ψ a = 0 ↔ F ∣ a) :
    Function.Injective (ψ.comp (C.comp C)) := by
  intro a b he
  change ψ (C (C a)) = ψ (C (C b)) at he
  rw [← sub_eq_zero, ← map_sub, hk, ← map_sub, ← map_sub] at he
  by_contra h
  have hn : (C (C (a-b)) : Plane R) ≠ 0 := by
    rw [Ne,C_eq_zero,C_eq_zero]
    exact sub_ne_zero.mpr h
  have hd := natDegree_le_of_dvd he hn
  rw [natDegree_C] at hd
  exact hf.not_ge hd

theorem field_envelope (κ : R[X] →+* K) (hκ : Function.Injective κ)
    {f : Plane R} (hpos : 0 < f.natDegree) (hshort : f.natDegree < p)
    (φ : K[X] →+* E) (hs : Function.Surjective φ)
    (hk : ∀ a, φ a = 0 ↔ (f.map κ).comp (X^p) ∣ a)
    {F : Plane R} (hf : 0 < F.natDegree)
    (hker : ∀ a : Plane R, φ (a.map κ) = 0 ↔ F ∣ a)
    {J : (Plane R)[X]} (hJ : ¬F ∣ J.leadingCoeff)
    (hr : Rows d e J) (hm : 0 < m) (ht : J.natDegree ≤ m) (hlt : m < p) :
    ∃ V, Envelope d e m F (jetDir p f) J V := by
  let ψ := φ.comp (mapRingHom κ)
  let G := jetDir p f
  let P := Candidate (m*G.natDegree+d) (m*height G+e) G J
  have hj : P J := candidate_iterate hr G ht 0 (Nat.zero_le _)
  have hn : ψ J.leadingCoeff ≠ 0 := (hker _).not.mpr hJ
  have hn' : J.map ψ ≠ 0 := by
    intro he
    apply hn
    rw [← coeff_natDegree, ← coeff_map, he, coeff_zero]
  have hw : ∀ q : E[X], Prime q → ∃ a, P a ∧ ¬q ∣ a.map ψ := by
    intro q hq
    obtain ⟨n,hn,hnd⟩ := reduced_iterates κ hκ hpos hshort φ hs hk J hn' le_rfl
      (ht.trans_lt hlt) q hq
    exact ⟨_,candidate_iterate hr G ht n hn,hnd⟩
  obtain ⟨V,hv,hsize,hvan⟩ := eliminate ψ (scalar_injective ψ hf hker) P J hj hn hm ht
    (fun _ h ↦ h.degree) (fun _ h ↦ h.rows) (fun _ _ ↦ candidate_add) hw
  exact ⟨V,(hker _).not.mp hv,hsize,hvan⟩

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R] [IsDomain R] [Infinite R] [IsGCDMonoid R[X]]
variable {d e m p : ℕ} [Fact p.Prime] [CharP R p]

theorem fraction_envelope {F f : Plane R} (hf : Prime F) (hpos : 0 < F.natDegree)
    (hshort : F.natDegree < p^2) (he : F = expand R[X] p f)
    {J : (Plane R)[X]} (hJ : ¬F ∣ J.leadingCoeff)
    (hr : Rows d e J) (hm : 0 < m) (ht : J.natDegree ≤ m) (hlt : m < p) :
    ∃ V, Envelope d e m F (jetDir p f) J V := by
  let K := FractionRing R[X]
  let κ := algebraMap R[X] K
  have hk : Function.Injective κ := IsFractionRing.injective _ _
  have hprim := hf.irreducible.isPrimitive hpos.ne'
  have hirr : Irreducible (F.map κ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf.irreducible
  let : Fact (Irreducible (F.map κ)) := ⟨hirr⟩
  let φ := AdjoinRoot.mk (F.map κ)
  let : CharP (AdjoinRoot (F.map κ)) p :=
    CharP.of_ringHom_of_ne_zero φ p (Fact.out : p.Prime).ne_zero
  have hmap (a : K[X]) : φ a = 0 ↔ (f.map κ).comp (X^p) ∣ a := by
    unfold φ
    rw [ AdjoinRoot.mk_eq_zero, he, map_expand, expand_eq_comp_X_pow]
  have hker (a : Plane R) : φ (a.map κ) = 0 ↔ F ∣ a :=
    AdjoinRoot.mk_eq_zero.trans (hprim.dvd_iff_fraction_map_dvd_fraction_map K).symm
  have hd : F.natDegree = f.natDegree*p := by
    rw [he, expand_eq_comp_X_pow, natDegree_comp, natDegree_X_pow]
  have hp : 0 < f.natDegree := by
    rw [hd] at hpos
    exact (Nat.pos_of_mul_pos_right hpos)
  have hs : f.natDegree < p := by
    rw [hd, pow_two] at hshort
    exact lt_of_mul_lt_mul_right hshort (Nat.zero_le p)
  exact field_envelope κ hk hp hs φ AdjoinRoot.mk_surjective hmap hpos hker hJ hr hm ht hlt

end Erdos11.PrimePlane
end

#print axioms Erdos11.PrimePlane.action_C
#print axioms Erdos11.PrimePlane.action_X
#print axioms Erdos11.PrimePlane.action_apply
#print axioms Erdos11.PrimePlane.action_degree
#print axioms Erdos11.PrimePlane.action_leibniz
#print axioms Erdos11.PrimePlane.action_map
#print axioms Erdos11.PrimePlane.action_order
#print axioms Erdos11.PrimePlane.action_specialise
#print axioms Erdos11.PrimePlane.candidate_add
#print axioms Erdos11.PrimePlane.candidate_iterate
#print axioms Erdos11.PrimePlane.candidate_vanish
#print axioms Erdos11.PrimePlane.choose_coprime
#print axioms Erdos11.PrimePlane.coeffAction_coeff
#print axioms Erdos11.PrimePlane.coeffAction_leibniz
#print axioms Erdos11.PrimePlane.eliminate
#print axioms Erdos11.PrimePlane.exists_descend
#print axioms Erdos11.PrimePlane.field_envelope
#print axioms Erdos11.PrimePlane.forbidden_scalars
#print axioms Erdos11.PrimePlane.fraction_envelope
#print axioms Erdos11.PrimePlane.jetD_C
#print axioms Erdos11.PrimePlane.jetD_X
#print axioms Erdos11.PrimePlane.jetD_degree
#print axioms Erdos11.PrimePlane.jetD_leibniz
#print axioms Erdos11.PrimePlane.only_one_bad
#print axioms Erdos11.PrimePlane.ordinary_leibniz
#print axioms Erdos11.PrimePlane.reduced_iterates
#print axioms Erdos11.PrimePlane.rows_derivative
#print axioms Erdos11.PrimePlane.rows_iterate
#print axioms Erdos11.PrimePlane.rows_jetD
#print axioms Erdos11.PrimePlane.scalar_injective
#print axioms Erdos11.PrimePlane.Candidate.degree
#print axioms Erdos11.PrimePlane.Candidate.follows
#print axioms Erdos11.PrimePlane.Candidate.rows
#print axioms Erdos11.PrimePlane.Envelope.avoids
#print axioms Erdos11.PrimePlane.Envelope.size
#print axioms Erdos11.PrimePlane.Envelope.vanishes
#print axioms Erdos11.PrimePlane.Leibniz.one
#print axioms Erdos11.PrimePlane.jetD.eq_1
