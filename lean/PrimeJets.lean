module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PrimeSurface

@[expose] public section
noncomputable section
namespace Erdos11
open Polynomial

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

private theorem nonzero_short_cast (K : Type*) [Field K] {p : ℕ} [CharP K p]
    {n : ℕ} (hn : 0 < n) (hlt : n < p) : (n : K) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt hn hlt ((CharP.cast_eq_zero_iff K p n).mp h)

private theorem no_constant_factor (q : K[X]) (hq : 0 < q.natDegree)
    {a : K} (ha : a ≠ 0) : ¬ q ∣ C a := by
  intro h
  exact (not_le_of_gt hq) <|
    (natDegree_le_of_dvd h (C_eq_zero.not.mpr ha)).trans (natDegree_C _).le

theorem differential_not_stable (D : K[X] → K[X])
    (hd : ∀ a b, D (a*b) = D a * b + a * D b)
    {γ : K} (hγ : γ ≠ 0) (hiter : ∀ f, D^[p] f = C γ * derivative f)
    (q : K[X]) (hq : Prime q) (hpos : 0 < q.natDegree)
    (hdeg : q.natDegree < p) : ¬ q ∣ D q := by
  intro hs
  have hdvd (i : ℕ) : q ∣ D^[i] q := by
    induction i with
    | zero => exact dvd_refl q
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      rw [Function.iterate_succ_apply', ha, hd]
      exact dvd_add (dvd_mul_of_dvd_left hs a) (dvd_mul_right q _)
  have h := hdvd p
  rw [hiter] at h
  have hne : derivative q ≠ 0 := by
    intro hz
    have hc := coeff_derivative q (q.natDegree - 1)
    rw [hz, coeff_zero, ← Nat.cast_add_one, Nat.sub_add_cancel hpos,
        coeff_natDegree] at hc
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hq.ne_zero)
      (nonzero_short_cast K hpos hdeg)) hc.symm
  exact (natDegree_derivative_lt (Nat.ne_of_gt hpos)).not_ge
    (natDegree_le_of_dvd ((hq.dvd_mul.mp h).resolve_left
      (no_constant_factor q hpos hγ)) hne)

private theorem leibniz_power (D : K[X] → K[X])
    (hd : ∀ a b, D (a*b) = D a * b + a * D b) (q : K[X]) (m : ℕ) :
    D (q^(m+1)) = (m+1 : K[X]) * q^m * D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ q (m+1), hd, ih, pow_succ, Nat.cast_succ]
    ring

private theorem differential_removes_power (D : K[X] → K[X])
    (hd : ∀ a b, D (a*b) = D a * b + a * D b)
    (q : K[X]) (hq : Prime q) (hpos : 0 < q.natDegree) (hD : ¬ q ∣ D q)
    {m : ℕ} (hm : m < p) {a : K[X]} (ha : ¬ q ∣ a) :
    ¬ q ∣ D^[m] (q^m * a) := by
  induction m generalizing a with
  | zero => simpa using ha
  | succ m ih =>
    have hcast : ¬ q ∣ (m+1 : K[X]) := by
      have hu := no_constant_factor q hpos (nonzero_short_cast K (Nat.succ_pos m) hm)
      rwa [C_eq_natCast, Nat.cast_succ] at hu
    have hstep : D (q^(m+1) * a) = q^m * ((m+1 : K[X]) * D q * a + q * D a) := by
      rw [hd, leibniz_power _ hd, pow_succ]
      ring
    rw [Function.iterate_succ_apply, hstep]
    apply ih (by omega)
    rw [dvd_add_left (dvd_mul_right q (D a)), hq.dvd_mul, hq.dvd_mul]
    exact not_or_intro (not_or_intro hcast hD) ha

theorem differential_no_common_factor (D : K[X] → K[X])
    (hd : ∀ a b, D (a*b) = D a * b + a * D b)
    {γ : K} (hγ : γ ≠ 0) (hiter : ∀ f, D^[p] f = C γ * derivative f)
    (J : K[X]) (hJ : J ≠ 0) (hw : J.natDegree < p)
    (q : K[X]) (hq : Prime q) :
    ∃ n ≤ J.natDegree, ¬ q ∣ D^[n] J := by
  by_cases hdvd : q ∣ J
  · have hpos : 0 < q.natDegree := by
      by_contra! hn
      have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
      have hnz : q.coeff 0 ≠ 0 := by
        intro h
        rw [h, map_zero] at hc
        exact hq.ne_zero hc
      exact hq.not_isUnit (hc.symm ▸ (isUnit_iff_ne_zero.mpr hnz).map C)
    have hD := differential_not_stable D hd hγ hiter q hq hpos
      ((natDegree_le_of_dvd hdvd hJ).trans_lt hw)
    have hdgle (n : ℕ) (h : q^n ∣ J) : n ≤ J.natDegree := by
      have hl := natDegree_le_of_dvd h hJ
      rw [natDegree_pow] at hl
      exact (Nat.le_mul_of_pos_right n hpos).trans hl
    have hfin : FiniteMultiplicity q J :=
      ⟨J.natDegree, fun h ↦ Nat.not_succ_le_self _ (hdgle _ h)⟩
    obtain ⟨a,ha,ha'⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    have hle := hdgle _ (pow_multiplicity_dvd q J)
    refine ⟨multiplicity q J, hle, ?_⟩
    have hu := differential_removes_power D hd q hq hpos hD (hle.trans_lt hw) ha'
    rwa [← ha] at hu
  · exact ⟨0,Nat.zero_le _,hdvd⟩

end Erdos11
end


noncomputable section
namespace Erdos11
open Polynomial

variable {p : ℕ}

private theorem end_characteristic (R : Type*) [Ring R] [CharP R p] :
    CharP (AddMonoid.End R) p := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff R p]
  constructor
  · intro h
    have he := DFunLike.congr_fun h (1:R)
    change n • (1:R) = 0 at he
    simpa only [nsmul_eq_mul, mul_one] using he
  · intro h
    exact AddMonoidHom.ext fun x ↦ by
      change n • x = 0
      rw [nsmul_eq_mul, h, zero_mul]

private theorem power_application {R : Type*} [Ring R] (D : AddMonoid.End R) (x : R)
    (n : ℕ) : (D^n) x = D^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

theorem leibniz_characteristic_iterate {R : Type*} [Ring R] [Fact p.Prime] [CharP R p]
    (D : AddMonoid.End R) (hd : ∀ a b, D (a*b) = D a * b + a * D b)
    (x y : R) : (D^p) (x*y) = (D^p) x * y + x * (D^p) y := by
  let : CharP (AddMonoid.End R) p := end_characteristic R
  let : CharP (AddMonoid.End (AddMonoid.End R)) p := end_characteristic (AddMonoid.End R)
  let L := AddMonoid.End.mulLeft D
  let T := AddMonoid.End.mulRight D
  let M := AddMonoid.End.mulLeft (R := R)
  have hc : Commute L T := by
    change L*T = T*L
    apply AddMonoidHom.ext
    intro f
    exact (mul_assoc D f D).symm
  have hl (n : ℕ) (f : AddMonoid.End R) : (L^n) f = D^n*f := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' D, mul_assoc]
      change D*((L^n) f) = _
      rw [ih]
  have ht (n : ℕ) (f : AddMonoid.End R) : (T^n) f = f*D^n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ D, ← mul_assoc]
      change (T^n) f * D = _
      rw [ih]
  have hm (u : R) : (L-T) (M u) = M (D u) := by
    apply AddMonoidHom.ext
    intro v
    change D (u*v) - u*D v = D u*v
    rw [hd, add_sub_cancel_right]
  have hi (n : ℕ) : ((L-T)^n) (M x) = M ((D^n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' D]
      change (L-T) (((L-T)^n) (M x)) = M (D ((D^n) x))
      rw [ih, hm]
  have hu := hi p
  rw [sub_pow_char_of_commute _ hc] at hu
  change (L^p) (M x) - (T^p) (M x) = M ((D^p) x) at hu
  rw [hl, ht] at hu
  have hy := DFunLike.congr_fun hu y
  change (D^p) (x*y) - x * (D^p) y = (D^p) x * y at hy
  exact sub_eq_iff_eq_add.mp hy

variable {K : Type*} [Field K] [CharP K p] [Fact p.Prime]

theorem characteristic_polynomial_iterate (D : AddMonoid.End K[X])
    (hd : ∀ a b, D (a*b) = D a * b + a * D b)
    (hc : ∀ a : K, D^[p] (C a) = 0)
    {γ : K} (hx : D^[p] X = C γ)
    (f : K[X]) : D^[p] f = C γ * derivative f := by
  rw [← power_application]
  induction f using Polynomial.induction_on with
  | C a => rw [power_application, hc, derivative_C, mul_zero]
  | add a b ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, leibniz_characteristic_iterate D hd, derivative_mul, ih,
      derivative_X, power_application D X, hx]
    ring

theorem differential_coprime_window (D : AddMonoid.End K[X])
    (hd : ∀ a b, D (a*b) = D a * b + a * D b)
    (hc : ∀ a : K, D^[p] (C a) = 0)
    {γ : K} (hγ : γ ≠ 0) (hx : D^[p] X = C γ)
    (J : K[X]) (hJ : J ≠ 0) (hw : J.natDegree < p)
    (q : K[X]) (hq : Prime q) :
    ∃ n ≤ J.natDegree, ¬ q ∣ D^[n] J :=
  differential_no_common_factor D hd hγ (characteristic_polynomial_iterate D hd hc hx)
    J hJ hw q hq

end Erdos11
end


noncomputable section
namespace Erdos11
open Polynomial

variable {K E : Type*} [Field K] [Field E] {p : ℕ} [CharP K p] [Fact p.Prime]

private theorem derivative_prime_iterate (f : K[X]) : derivative^[p] f = 0 := by
  rw [iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul]
  have hp := (Fact.out : p.Prime)
  have hz : ((p.factorial : ℕ) : K[X]) = 0 :=
    (CharP.cast_eq_zero_iff K[X] p _).mpr (Nat.dvd_factorial hp.pos le_rfl)
  rw [hz, zero_mul]

omit [Fact p.Prime] in
private theorem short_derivative {F : K[X]} (hpos : 0 < F.natDegree)
    (hd : F.natDegree < p) : derivative F ≠ 0 := by
  have hF : F ≠ 0 := by
    rintro rfl
    simp at hpos
  intro hz
  have hc := coeff_derivative F (F.natDegree - 1)
  rw [hz, coeff_zero, ← Nat.cast_add_one, Nat.sub_add_cancel hpos, coeff_natDegree] at hc
  have hne : (F.natDegree : K) ≠ 0 := fun h ↦
    Nat.not_dvd_of_pos_of_lt hpos hd ((CharP.cast_eq_zero_iff K p _).mp h)
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hF) hne) hc.symm

def jetCoefficient (p : ℕ) (F : K[X]) : K[X] :=
  X^(p-1) * (derivative F).comp (X^p)

omit [Fact p.Prime] in
theorem jetCoefficient_iterate (F : K[X]) :
    derivative^[p-1] (jetCoefficient p F) =
      C ((p-1).factorial : K) * (derivative F).comp (X^p) := by
  have hder : derivative ((derivative F).comp (X^p)) = 0 := by
    rw [derivative_comp, derivative_X_pow, CharP.cast_eq_zero K p, map_zero,
      zero_mul, zero_mul]
  have hmul (n : ℕ) : derivative^[n] (jetCoefficient p F) =
      (derivative^[n] (X^(p-1) : K[X])) * (derivative F).comp (X^p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, derivative_mul, hder, mul_zero, add_zero,
        Function.iterate_succ_apply']
  rw [hmul, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self,
    Nat.sub_self, pow_zero, mul_one]

theorem jetCoefficient_not_dvd {F : K[X]} (hpos : 0 < F.natDegree)
    (hd : F.natDegree < p) :
    ¬ F.comp (X^p) ∣ derivative^[p-1] (jetCoefficient p F) := by
  have hp := (Fact.out : p.Prime)
  have hfac' (m : ℕ) (hm : m < p) : (m.factorial : K) ≠ 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (fun h ↦ Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm
        ((CharP.cast_eq_zero_iff K p _).mp h)) (ih (by omega))
  have hfac := hfac' (p-1) (Nat.sub_lt hp.pos (by decide))
  have hne : (derivative F).comp (X^p) ≠ 0 := by
    intro h
    have hc := ((comp_eq_zero_iff.mp h).resolve_left (short_derivative hpos hd)).2
    have hdd := congrArg Polynomial.natDegree hc
    rw [natDegree_X_pow, natDegree_C] at hdd
    exact hp.ne_zero hdd
  rw [jetCoefficient_iterate]
  intro h
  have ht := natDegree_le_of_dvd h (mul_ne_zero (C_eq_zero.not.mpr hfac) hne)
  rw [natDegree_comp, natDegree_C_mul hfac, natDegree_comp, natDegree_X_pow] at ht
  exact (Nat.mul_lt_mul_of_pos_right (natDegree_derivative_lt hpos.ne') hp.pos).not_ge ht

variable [CharP E p]

private theorem descend_derivative (D : AddMonoid.End E[X]) (φ : K[X] →+* E)
    (hc : ∀ f, D (C (φ f)) = C (φ (derivative f))) (n : ℕ) (f : K[X]) :
    D^[n] (C (φ f)) = C (φ (derivative^[n] f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hc, Function.iterate_succ_apply']

theorem inseparable_jet_coprime {F : K[X]} (hpos : 0 < F.natDegree)
    (hd : F.natDegree < p) (φ : K[X] →+* E) (hsur : Function.Surjective φ)
    (hker : ∀ f, φ f = 0 ↔ F.comp (X^p) ∣ f) (D : AddMonoid.End E[X])
    (hprod : ∀ a b, D (a*b) = D a * b + a * D b)
    (hc : ∀ f, D (C (φ f)) = C (φ (derivative f)))
    (hx : D X = C (φ (jetCoefficient p F)))
    (J : E[X]) (hJ : J ≠ 0) (hw : J.natDegree < p) (q : E[X]) (hq : Prime q) :
    ∃ n ≤ J.natDegree, ¬ q ∣ D^[n] J := by
  have hc' (a : E) : D^[p] (C a) = 0 := by
    obtain ⟨f,rfl⟩ := hsur a
    rw [descend_derivative _ _ hc, derivative_prime_iterate, map_zero, map_zero]
  have hγ : φ (derivative^[p-1] (jetCoefficient p F)) ≠ 0 :=
    (hker _).not.mpr (jetCoefficient_not_dvd hpos hd)
  have hx' : D^[p] X = C (φ (derivative^[p-1] (jetCoefficient p F))) := by
    have hp := (Fact.out : p.Prime)
    conv_lhs => rw [← Nat.sub_add_cancel hp.pos]
    rw [Function.iterate_succ_apply, hx, descend_derivative _ _ hc]
  exact differential_coprime_window D hprod hc' hγ hx' J hJ hw q hq

end Erdos11
end


noncomputable section
namespace Erdos11
open Polynomial Finset

variable {R : Type*} [CommRing R] {p : ℕ}

private theorem shift_power {P a b : R} (ha : P ∣ a) (hb : P ∣ b)
    (hab : P^2 ∣ a-b) (j : ℕ) : P^(j+1) ∣ a^j - b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := mul_dvd_mul ((pow_dvd_pow_of_dvd ha j)) hab
    have h₂ := mul_dvd_mul ih hb
    rw [← pow_add] at h₁
    rw [← pow_succ] at h₂
    rw [show a^(j+1) - b^(j+1) =
      a^j * (a-b) + (a^j - b^j) * b by ring]
    exact dvd_add h₁ h₂

private theorem shift_term {P a b q r : R} (ha : P ∣ a) (hb : P ∣ b)
    (hab : P^2 ∣ a-b) (hqr : P ∣ q-r)
    {u v w : ℕ} (h : w ≤ u+v) :
    P^(w+1) ∣ P^u * a^v * q - P^u * b^v * r := by
  have h₁ := mul_dvd_mul (pow_dvd_pow_of_dvd ha v) hqr
  rw [← pow_succ] at h₁
  have h₂ := dvd_mul_of_dvd_left (shift_power ha hb hab v) r
  have hh := mul_dvd_mul (dvd_refl (P^u)) (dvd_add h₁ h₂)
  rw [← pow_add] at hh
  apply (pow_dvd_pow P (show w+1 ≤ u+(v+1) by omega)).trans
  convert hh using 1
  ring

theorem weighted_jet_stability {ι : Type*} (s : Finset ι)
    (P a b : R) (ha : P ∣ a) (hb : P ∣ b) (hab : P^2 ∣ a-b)
    (u v : ι → ℕ) (w : ℕ) (hw : ∀ i ∈ s, w ≤ u i + v i)
    (f g : ι → R) (hfg : ∀ i ∈ s, P ∣ f i-g i) :
    P^(w+1) ∣ (∑ i ∈ s, P^(u i) * a^(v i) * f i) -
              ∑ i ∈ s, P^(u i) * b^(v i) * g i := by
  rw [← sum_sub_distrib]
  exact dvd_sum fun i hi ↦ shift_term ha hb hab (hfg i hi) (hw i hi)

theorem weighted_jet_order {ι : Type*} (s : Finset ι)
    (P a : R) (ha : P ∣ a)
    (u v : ι → ℕ) (w : ℕ) (hw : ∀ i ∈ s, w ≤ u i + v i) (f : ι → R) :
    P^w ∣ ∑ i ∈ s, P^(u i) * a^(v i) * f i := by
  apply dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow P (hw i hi)).trans
  rw [pow_add]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ha _)

theorem weighted_slope_interpolation [Fact p.Prime] {ι : Type*} [Fintype ι]
    (s : ι → ℤ) (hs : Function.Injective (fun i ↦ (s i : ZMod p)))
    (f : ℤ[X]) (w : ℕ) (hw : ∀ i, (p:ℤ)^(w+1) ∣ (p:ℤ)^w * f.eval (s i))
    (hf : f.natDegree < Fintype.card ι) : f.map (Int.castRingHom (ZMod p)) = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hs ?_
    (natDegree_map_le.trans_lt hf)
  intro i
  change (f.map (Int.castRingHom (ZMod p))).eval ((Int.castRingHom (ZMod p)) (s i)) = 0
  rw [eval_map_apply, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp := (Fact.out : p.Prime).ne_zero
  have h := hw i
  rw [pow_succ] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero w (Int.natCast_ne_zero.mpr hp))).mp h

private theorem derivative_preserves_order {K : Type*} [CommRing K] {f : K[X]} {r : ℕ}
    (hf : X^(r+1) ∣ f) : X^r ∣ derivative f := by
  obtain ⟨g,rfl⟩ := hf
  rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

theorem iterate_jet_order {K S : Type*} [CommRing K] (D : S → S) (A : S → K[X])
    (hD : ∀ f, X^(p-1) ∣ A (D f) - derivative (A f))
    (f : S) {r : ℕ} (hr : r ≤ p) (hf : X^r ∣ A f) (j : ℕ) :
    X^(r-j) ∣ A (D^[j] f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    by_cases h : r ≤ j
    · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ j+1), pow_zero]
      exact one_dvd _
    rw [Function.iterate_succ_apply']
    have h₁ := (pow_dvd_pow (X:K[X]) (show r-(j+1) ≤ p-1 by omega)).trans (hD (D^[j] f))
    rw [show r-j = r-(j+1)+1 by omega] at ih
    simpa only [sub_add_cancel] using dvd_add h₁ (derivative_preserves_order ih)

end Erdos11
end


noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S] {d e g h p : ℕ}

structure Box (d e : ℕ) (f : Plane R) : Prop where
  deg : f.natDegree ≤ d
  width : height f ≤ e

namespace Box
variable {f u : Plane R}

theorem zero : Box d e (0 : Plane R) := ⟨by simp,by simp⟩

theorem all (f : Plane R) : Box f.natDegree (height f) f := ⟨le_rfl,le_rfl⟩

theorem mono (hf : Box d e f) (hd : d ≤ g) (he : e ≤ h) : Box g h f :=
  ⟨hf.deg.trans hd,hf.width.trans he⟩

theorem add (hf : Box d e f) (hu : Box d e u) : Box d e (f+u) :=
  ⟨(natDegree_add_le _ _).trans (max_le hf.deg hu.deg),
    (height_add_le _ _).trans (max_le hf.width hu.width)⟩

theorem sub (hf : Box d e f) (hu : Box d e u) : Box d e (f-u) :=
  ⟨(natDegree_sub_le _ _).trans (max_le hf.deg hu.deg),
    (height_sub_le _ _).trans (max_le hf.width hu.width)⟩

theorem mul (hf : Box d e f) (hu : Box g h u) : Box (d+g) (e+h) (f*u) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hf.deg hu.deg),
    (height_mul_le _ _).trans (Nat.add_le_add hf.width hu.width)⟩

theorem pow (hf : Box d e f) (m : ℕ) : Box (m*d) (m*e) (f^m) :=
  ⟨natDegree_pow_le.trans (Nat.mul_le_mul_left _ hf.deg),
    (height_pow_le _ _).trans (Nat.mul_le_mul_left _ hf.width)⟩

theorem map (hf : Box d e f) (φ : R →+* S) : Box d e (planeMap φ f) :=
  ⟨(planeMap_deg _ _).trans hf.deg,(planeMap_height _ _).trans hf.width⟩

theorem of_dvd [IsDomain R] (hf : Box d e f) (hu : u ∣ f) (hn : f ≠ 0) : Box d e u :=
  ⟨(natDegree_le_of_dvd hu hn).trans hf.deg,(height_of_dvd hu hn).trans hf.width⟩

theorem lift {f : Space (ZMod p)} (hf : Box d e f) : Box d e (liftT p f) :=
  ⟨(liftT_degree f).trans hf.deg,(liftT_height f).trans hf.width⟩

theorem of_prime [Fact p.Prime] {f : Space ℤ} (hf : Box d e (primeT p * f)) :
    Box d e f := by
  refine ⟨?_,?_⟩
  · rw [← primeT_deg p]
    exact hf.deg
  · rw [← primeT_height p]
    exact hf.width

theorem const (r : R) : Box 0 0 (C (C r)) := ⟨by simp,by rw [height_C,natDegree_C]⟩

theorem deriv (hf : Box d e f) : Box d e (derivative f) :=
  ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hf.deg),
    (height_derivative_le _).trans hf.width⟩

end Box

def Rows (d e : ℕ) (a : (Plane R)[X]) := ∀ i, Box d e (a.coeff i)

namespace Rows
variable {a b : (Plane R)[X]}

theorem zero : Rows d e (0 : (Plane R)[X]) := fun _ ↦ by rw [coeff_zero]; exact Box.zero

theorem mono (ha : Rows d e a) (hd : d ≤ g) (he : e ≤ h) : Rows g h a :=
  fun i ↦ (ha i).mono hd he

theorem add (ha : Rows d e a) (hb : Rows d e b) : Rows d e (a+b) := by
  intro i
  rw [coeff_add]
  exact (ha i).add (hb i)

theorem monomial {f : Plane R} (hf : Box d e f) (m : ℕ) : Rows d e (C f * X^m) := by
  intro i
  rw [coeff_C_mul_X_pow]
  split
  · exact hf
  · exact Box.zero

theorem mul (ha : Rows d e a) {f : Plane R} (hf : Box g h f) :
    Rows (g+d) (h+e) (C f * a) := by
  intro i
  rw [coeff_C_mul]
  exact hf.mul (ha i)

end Rows

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}

def jetDir (p : ℕ) (f : R[X]) := X^(p-1) * (derivative f).comp (X^p)

theorem jetDir_map (p : ℕ) (φ : R →+* S) (f : R[X]) :
    (jetDir p f).map φ = jetDir p (f.map φ) := by
  rw [jetDir, jetDir, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, derivative_map]

theorem height_expand (hp : 0 < p) (f : Plane R) : height (expand R[X] p f) = height f := by
  apply le_antisymm
  · apply height_le_iff.mpr
    intro i
    rw [coeff_expand hp]
    split
    · exact height_le_iff.mp le_rfl _
    · simp
  · apply height_le_iff.mpr
    intro i
    rw [← coeff_expand_mul hp f i]
    exact height_le_iff.mp le_rfl _

theorem jetDir_height (hp : 0 < p) (f : Plane R) :
    height (jetDir p f) ≤ height (expand R[X] p f) := by
  rw [jetDir, ← expand_eq_comp_X_pow]
  refine (height_mul_le _ _).trans ?_
  rw [height_expand hp, height_expand hp]
  have hz : height ((X:Plane R)^(p-1)) = 0 :=
    Nat.eq_zero_of_le_zero ((height_pow_le _ _).trans (by simp))
  rw [hz, zero_add]
  exact height_derivative_le _

theorem jetDir_degree [IsDomain R] (p : ℕ) (f : R[X]) :
    (jetDir p f).natDegree ≤ (expand R p f).natDegree := by
  by_cases hz : f.natDegree = 0
  · rw [jetDir, eq_C_of_natDegree_eq_zero hz, derivative_C, zero_comp, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  rw [jetDir, expand_eq_comp_X_pow, natDegree_comp, natDegree_X_pow]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow, natDegree_comp, natDegree_X_pow]
  have h := Nat.mul_le_mul_right p (natDegree_derivative_lt hz)
  rw [Nat.succ_mul] at h
  omega

theorem cut_inseparable [IsDomain R] [CharP R p] (hp : 0 < p) {f : Plane R}
    (hf : derivative f = 0) {x y : R} (h : X ∣ cut x y f) : X^p ∣ cut x y f := by
  have hd : derivative (cut x y f) = 0 := by rw [← cut_derivative, hf, map_zero]
  rw [X_pow_dvd_iff]
  intro i hi
  by_cases hz : i = 0
  · rw [hz]
    exact X_dvd_iff.mp h
  rw [← expand_contract p hd hp.ne', coeff_expand hp,
    ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz) hi)]

def liftExpand (p : ℕ) (g : Space (ZMod p)) := expand (Plane ℤ) p (liftT p g)

variable [Fact p.Prime]

@[simp] theorem red_expand (g : Space (ZMod p)) :
    red p (liftExpand p g) = expand (Plane (ZMod p)) p g := by
  change Polynomial.map (resYZ p) (expand _ p _) = _
  rw [map_expand]
  exact congrArg (expand _ p) (red_lift g)

theorem liftExpand_degree (g : Space (ZMod p)) :
    (liftExpand p g).natDegree ≤ (expand (Plane (ZMod p)) p g).natDegree := by
  rw [liftExpand, expand_eq_comp_X_pow, expand_eq_comp_X_pow, natDegree_comp,
    natDegree_comp, natDegree_X_pow, natDegree_X_pow]
  exact Nat.mul_le_mul_right _ (liftT_degree g)

theorem liftExpand_height (g : Space (ZMod p)) :
    height (liftExpand p g) ≤ height (expand (Plane (ZMod p)) p g) := by
  rw [liftExpand, height_expand (Fact.out : p.Prime).pos, height_expand (Fact.out : p.Prime).pos]
  exact liftT_height g

omit [Fact p.Prime] in
theorem liftExpand_derivative (g : Space (ZMod p)) :
    derivative (liftExpand p g) = primeT p * jetDir p (liftT p g) := by
  rw [liftExpand, derivative_expand, expand_eq_comp_X_pow, jetDir, primeT, primeYZ, primeZ,
    C_eq_natCast, C_eq_natCast, C_eq_natCast]
  ring

theorem red_jetDir (g : Space (ZMod p)) :
    red p (jetDir p (liftT p g)) = jetDir p g := by
  change Polynomial.map (resYZ p) _ = _
  rw [jetDir_map]
  exact congrArg (jetDir p) (red_lift g)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p w v : ℕ} {a b : Plane ℤ} {z y : Plane (ZMod p)}

def Visible (p w : ℕ) (a : Plane ℤ) (z : Plane (ZMod p)) : Prop :=
  ∃ A, X^p ∣ a - primeYZ p ^ w * A ∧ resYZ p A = z

namespace Visible

theorem base (p : ℕ) (a : Plane ℤ) : Visible p 0 a (resYZ p a) :=
  ⟨a,by rw [pow_zero,one_mul,sub_self]; exact dvd_zero _,rfl⟩

theorem add (ha : Visible p w a z) (hb : Visible p w b y) :
    Visible p w (a+b) (z+y) := by
  obtain ⟨A,hA,rfl⟩ := ha
  obtain ⟨B,hB,rfl⟩ := hb
  refine ⟨A+B,?_,map_add _ _ _⟩
  rw [mul_add, add_sub_add_comm]
  exact dvd_add hA hB

theorem mul (ha : Visible p w a z) (hb : Visible p v b y) :
    Visible p (w+v) (a*b) (z*y) := by
  obtain ⟨A,hA,rfl⟩ := ha
  obtain ⟨B,hB,rfl⟩ := hb
  refine ⟨A*B,?_,map_mul _ _ _⟩
  rw [pow_add]
  convert dvd_add (dvd_mul_of_dvd_left hA b)
    (dvd_mul_of_dvd_right hB (primeYZ p ^ w * A)) using 1
  ring

theorem prime (p : ℕ) : Visible p 1 (primeYZ p) 1 :=
  ⟨1,by rw [pow_one,mul_one,sub_self]; exact dvd_zero _,map_one _⟩

theorem pow (ha : Visible p 1 a z) (n : ℕ) : Visible p n (a^n) (z^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,← map_one (resYZ p)]
    exact base p _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul ha

theorem lower (ha : Visible p w a z) (h : v < w) : Visible p v a 0 := by
  obtain ⟨A,hA,_⟩ := ha
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc] at hA
  refine ⟨_,hA,?_⟩
  rw [map_mul, resYZ_primeYZ, zero_mul]

theorem shift (ha : Visible p 1 a z) (hab : primeYZ p^2 ∣ b-a) : Visible p 1 b z := by
  obtain ⟨k,hk⟩ := hab
  have hb : Visible p 2 (b-a) (resYZ p k) :=
    ⟨k,by rw [hk, sub_self]; exact dvd_zero _, rfl⟩
  simpa only [sub_add_cancel,zero_add] using (hb.lower (by decide : 1 < 2)).add ha

theorem coeff (ha : Visible p w a z) {n : ℕ} (hn : n < p) :
    ∃ A, a.coeff n = primeZ p ^ w * A ∧ resZ p A = z.coeff n := by
  obtain ⟨A,hA,rfl⟩ := ha
  have h := X_pow_dvd_iff.mp hA n hn
  rw [coeff_sub, primeYZ, ← map_pow, coeff_C_mul, sub_eq_zero] at h
  exact ⟨A.coeff n,h,(planeMap_coeff (res p) A n).symm⟩

end Visible

theorem tilted_reduce (p : ℕ) (x y : ℤ) (f : Space ℤ) :
    Visible p 0 (tilted x y f) (tilted (res p x) (res p y) (red p f)) := by
  rw [← tilted_map]
  exact Visible.base p _

theorem extract_visible [Fact p.Prime] (h : X^p ∣ resYZ p a) : ∃ z, Visible p 1 a z := by
  obtain ⟨b,hb⟩ := h
  have h₁ : primeYZ p ∣ a - X^p * liftYZ p b := by
    rw [← resYZ_zero, map_sub, map_mul, map_pow, resYZ_lift, hb]
    rw [resYZ, planeMap_X, sub_self]
  obtain ⟨A,hA⟩ := h₁
  refine ⟨_, A, ?_, rfl⟩
  rw [pow_one, ← hA, sub_sub_cancel]
  exact dvd_mul_right _ _

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R]

def specialise (x y : R) (z : R[X]) : (Plane R)[X] →+* R[X] :=
  eval₂RingHom (cut x y) z

@[simp] theorem specialise_C (x y : R) (z : R[X]) (f : Plane R) :
    specialise x y z (C f) = cut x y f := by
  change eval₂ _ _ (C f) = _
  rw [eval₂_C]

@[simp] theorem specialise_X (x y : R) (z : R[X]) :
    specialise x y z X = z := by
  change eval₂ _ _ X = _
  rw [eval₂_X]

def viewJet (x y : ℤ) {p : ℕ} (z : Plane (ZMod p)) :=
  specialise (C (res p x)) (sloped (res p x) (res p y)) z

abbrev JetPoly (p : ℕ) := (Space (ZMod p))[X]

variable {p d e w n : ℕ} {F : Space (ZMod p)} {f T : Space ℤ} {J : JetPoly p}

def ShowsAt (f T : Space ℤ) (w : ℕ) (J : JetPoly p) :=
  ∀ x y z, Visible p 1 (tilted x y f) z →
    Visible p w (tilted x y T) (viewJet x y z J)

structure Stage (d e : ℕ) (F : Space (ZMod p)) (f T : Space ℤ) (w : ℕ)
    (J : JetPoly p) : Prop where
  degree : J.natDegree ≤ w
  rows : Rows d e J
  leading : J ≠ 0 → ¬F ∣ J.leadingCoeff
  showsAt : ShowsAt f T w J

theorem stage_prime (h : Stage d e F f T w J) :
    Stage d e F f (primeT p*T) (w+1) J := by
  refine ⟨h.degree.trans (Nat.le_succ _),h.rows,h.leading,?_⟩
  intro x y z hz
  rw [map_mul, tilted_primeT, add_comm]
  simpa only [one_mul] using (Visible.prime p).mul (h.showsAt x y z hz)

theorem stage_zero : Stage d e F f (primeT p*T) 0 0 := by
  refine ⟨by simp, Rows.zero, fun h ↦ False.elim (h rfl),?_⟩
  intro x y z _
  rw [map_mul, tilted_primeT, map_zero]
  simpa only [map_mul, resYZ_primeYZ, zero_mul] using
    (Visible.base p (primeYZ p*tilted x y T))

theorem stage_lower (h : Stage d e F f T w J) (hn : n < w) :
    Stage d e F f T n 0 := by
  refine ⟨by simp, Rows.zero, fun h ↦ False.elim (h rfl),?_⟩
  intro x y z hz
  rw [map_zero]
  exact (h.showsAt x y z hz).lower hn

theorem showsAt_head {q : Space ℤ} (p j : ℕ) (f : Space ℤ) :
    ShowsAt f (f^j*q) j (C (red p q)*X^j) := by
  intro x y z hz
  rw [map_mul, map_pow, viewJet, map_mul, specialise_C, map_pow, specialise_X, mul_comm]
  simpa only [zero_add, tilted] using (tilted_reduce p x y q).mul (hz.pow j)

theorem showsAt_add {S : Space ℤ} {U : JetPoly p} (h : ShowsAt f T w J)
    (k : ShowsAt f S w U) : ShowsAt f (T+S) w (J+U) := by
  intro x y z hz
  rw [map_add, map_add]
  exact (h x y z hz).add (k x y z hz)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p d e j w : ℕ} {F : Space (ZMod p)} {f S q : Space ℤ} {U : JetPoly p}

theorem stage_resume (hq : Box d e (red p q)) (hn : ¬F ∣ red p q)
    (hu : Stage d e F f S j U) (ht : U = 0 ∨ U.natDegree < j) :
    ∃ V, Stage d e F f (f^j*q+S) j V ∧ V ≠ 0 := by
  let V := C (red p q)*X^j+U
  have hc : V.coeff j = red p q := by
    unfold V
    rw [ coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl]
    rcases ht with rfl|h
    · rw [coeff_zero, add_zero]
    · rw [coeff_eq_zero_of_natDegree_lt h, add_zero]
  have hv : V.coeff j ≠ 0 := by
    rw [hc]
    exact fun h ↦ hn (h.symm ▸ dvd_zero F)
  have hdeg : V.natDegree ≤ j := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
      ((Nat.mul_le_mul_left _ natDegree_X_le).trans (by rw [mul_one])))) hu.degree)
  refine ⟨V,⟨hdeg,(Rows.monomial hq j).add hu.rows,?_,?_⟩,?_⟩
  · intro _
    rw [← coeff_natDegree, natDegree_eq_of_le_of_coeff_ne_zero hdeg hv, hc]
    exact hn
  · exact showsAt_add (showsAt_head p j f) hu.showsAt
  · intro h
    exact hv (by rw [h,coeff_zero])

theorem stage_prepend (hq : Box d e (red p q)) (hn : ¬F ∣ red p q)
    (hu : Stage d e F f S w U) (ht : U = 0 ∨ U.natDegree < w) (j : ℕ) :
    ∃ k V, k ≤ w ∧ Stage d e F f (f^j*q+S) k V ∧
      (V = 0 → U = 0 ∧ w < j ∧ k = w) := by
  by_cases h : j ≤ w
  · obtain ⟨V,hV,hne⟩ : ∃ V, Stage d e F f (f^j*q+S) j V ∧ V ≠ 0 := by
      rcases h.eq_or_lt with rfl|h
      · exact stage_resume hq hn hu ht
      · exact stage_resume hq hn (stage_lower hu h) (.inl rfl)
    exact ⟨j,V,h,hV,fun he ↦ False.elim (hne he)⟩
  · have hlt := not_le.mp h
    refine ⟨w,U,le_rfl,⟨hu.degree,hu.rows,hu.leading,?_⟩,fun he ↦ ⟨he,hlt,rfl⟩⟩
    intro x y z hz
    rw [map_add]
    have hd := (showsAt_head (q := q) p j f x y z hz).lower hlt
    simpa only [zero_add] using hd.add (hu.showsAt x y z hz)

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p d e n m : ℕ} [Fact p.Prime] {F Q : Space (ZMod p)} {T f : Space ℤ}

structure Lifted (F : Space (ZMod p)) (f : Space ℤ) : Prop where
  pos : 0 < F.natDegree
  reduces : red p f = F
  deg : f.natDegree ≤ F.natDegree
  width : height f ≤ height F

def Qualified (d e : ℕ) (F : Space (ZMod p)) (f T : Space ℤ) (n : ℕ) : Prop :=
  ∃ w J, w ≤ n ∧ Stage d e F f T w J ∧ (J = 0 → w = n ∧ F^(n+1) ∣ red p T)

def Available (d e : ℕ) (F : Space (ZMod p)) (f : Space ℤ) (n : ℕ) : Prop :=
  ∀ S, Box d e S → ∃ w U, w ≤ n ∧ Stage d e F f (primeT p*S) w U ∧
    (U = 0 ∨ U.natDegree < w) ∧ (U = 0 → w = n)

omit [Fact p.Prime] in
theorem Lifted.ne (h : Lifted F f) : F ≠ 0 := by
  intro he
  have hh := h.pos
  rw [he,natDegree_zero] at hh
  exact Nat.lt_irrefl _ hh

theorem Lifted.split (h : Lifted F f) (ht : Box d e T)
    (he : red p T = F^m*Q) (hn : ¬F ∣ Q) :
    ∃ S, T = f^m*liftT p Q + primeT p*S ∧ Box d e S ∧ Box d e Q := by
  have hq : Q ≠ 0 := fun he ↦ hn (by rw [he]; exact dvd_zero _)
  have hf := pow_ne_zero m h.ne
  have hred : Box d e (F^m*Q) := by
    rw [← he]
    exact ht.map (resZ p)
  have hQ := hred.of_dvd (dvd_mul_left _ _) (mul_ne_zero hf hq)
  have hsize : Box d e (f^m*liftT p Q) := by
    have h₁ : Box F.natDegree (height F) f := ⟨h.deg,h.width⟩
    refine ((h₁.pow m).mul (Box.all Q).lift).mono ?_ ?_
    · have hh := hred.deg
      rwa [natDegree_mul hf hq,natDegree_pow] at hh
    · have hh := hred.width
      rwa [height_mul hf hq,height_pow] at hh
  have hd : primeT p ∣ T - f^m*liftT p Q := by
    rw [← red_zero, map_sub, map_mul, map_pow, h.reduces, red_lift, he, sub_self]
  obtain ⟨S,hS⟩ := hd
  refine ⟨S,by rw [← hS, add_sub_cancel],Box.of_prime (p := p) ?_,hQ⟩
  rw [← hS]
  exact ht.sub hsize

theorem Lifted.choose (h : Lifted F f) (ht : Box d e T) (ha : Available d e F f n) :
    Qualified d e F f T n := by
  by_cases hz : red p T = 0
  · obtain ⟨S,hs⟩ := (red_zero _).mp hz
    rw [hs] at ht ⊢
    obtain ⟨w,U,hw,hu,_,he⟩ := ha S (Box.of_prime ht)
    exact ⟨w,U,hw,hu,fun h ↦ ⟨he h,by rw [← hs,hz]; exact dvd_zero _⟩⟩
  have hfin : FiniteMultiplicity F (red p T) := by
    refine ⟨(red p T).natDegree,fun hd ↦ ?_⟩
    have hh := natDegree_le_of_dvd hd hz
    rw [natDegree_pow] at hh
    exact Nat.not_succ_le_self _ ((Nat.le_mul_of_pos_right _ h.pos).trans hh)
  obtain ⟨Q,hQ,hn⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨S,hS,hs,hq⟩ := h.split ht hQ hn
  obtain ⟨w,U,hw,hu,hdeg,he⟩ := ha S hs
  obtain ⟨k,V,hk,hv,hz'⟩ := stage_prepend (q := liftT p Q)
    (by rw [red_lift]; exact hq) (by rw [red_lift]; exact hn) hu hdeg (multiplicity F (red p T))
  refine ⟨k,V,hk.trans hw,by rw [hS]; exact hv,?_⟩
  intro hv0
  obtain ⟨hU,hw',rfl⟩ := hz' hv0
  rw [he hU] at hw' ⊢
  exact ⟨rfl,(pow_dvd_pow _ hw').trans (pow_multiplicity_dvd F _)⟩

theorem Lifted.qualified (h : Lifted F f) (n : ℕ) (ht : Box d e T) : Qualified d e F f T n := by
  induction n generalizing T with
  | zero =>
    apply h.choose ht
    exact fun _ _ ↦ ⟨0,0,le_rfl,stage_zero,.inl rfl,fun _ ↦ rfl⟩
  | succ n ih =>
    apply h.choose ht
    intro S hs
    obtain ⟨w,U,hw,hu,he⟩ := ih hs
    exact ⟨w+1,U,Nat.succ_le_succ hw,stage_prime hu,.inr (Nat.lt_succ_of_le hu.degree),
      fun h ↦ congrArg Nat.succ (he h).1⟩

theorem Lifted.exists_stage (h : Lifted F f) (ht : Box d e T)
    (he : red p T = F^m*Q) (hn : ¬F ∣ Q) :
    ∃ w J, w ≤ m ∧ Stage d e F f T w J ∧ J ≠ 0 := by
  obtain ⟨w,J,hw,hj,hz⟩ := h.qualified m ht
  refine ⟨w,J,hw,hj,?_⟩
  intro hJ
  have hd := (hz hJ).2
  rw [he, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ h.ne)] at hd
  exact hn hd

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {R : Type*} [CommRing R] {p w n : ℕ}

theorem cut_difference (x y z : R) (f : Plane R) : C (y-z) ∣ cut x y f - cut x z f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, cut_C, cut_X,
      map_mul, map_pow, cut_C, cut_X, ← sub_mul, ← map_sub]
    exact dvd_mul_of_dvd_left (_root_.map_dvd C (sub_dvd_eval_sub y z a)) _

theorem tilted_difference (x y z : ℤ) (f : Space ℤ) (h : (p:ℤ)^2 ∣ y-z) :
    primeYZ p^2 ∣ tilted x y f - tilted x z f := by
  apply dvd_trans _ (cut_difference _ _ _ _)
  rw [sloped, sloped, sub_sub_sub_cancel_right, ← map_sub, primeYZ, primeZ,
    ← map_pow, ← map_pow]
  exact _root_.map_dvd C (_root_.map_dvd C h)

variable [Fact p.Prime] {a : Plane ℤ} {z : Plane (ZMod p)}

theorem Visible.degree (ha : Visible p w a z) (hn : n < p) :
    (z.coeff n).natDegree ≤ (a.coeff n).natDegree := by
  obtain ⟨A,hA,hz⟩ := ha.coeff hn
  rw [← hz, hA]
  by_cases h : A = 0
  · simp [h]
  rw [natDegree_mul (pow_ne_zero _ (primeZ_ne p)) h, natDegree_pow, primeZ,
    natDegree_C, mul_zero, zero_add]
  exact natDegree_map_le

theorem Visible.vanish (ha : Visible p w a z) (hn : n < p) (s : ℤ)
    (h : a.map (evalRingHom s) = 0) :
    (z.coeff n).eval (res p s) = 0 := by
  obtain ⟨A,hA,hz⟩ := ha.coeff hn
  have he := congrArg (fun f : ℤ[X] ↦ f.coeff n) h
  change (a.map (evalRingHom s)).coeff n = (0:ℤ[X]).coeff n at he
  rw [coeff_map, coeff_zero, coe_evalRingHom, hA, eval_mul, eval_pow, primeZ_eval] at he
  have hp := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hA' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero w hp)
  rw [← hz, resZ, mapRing_apply, eval_map_apply, hA', map_zero]

theorem ShowsAt.adjust {f T : Space ℤ} {J : JetPoly p} (h : ShowsAt f T w J)
    (x y y' : ℤ) (hz : Visible p 1 (tilted x y f) z) (hd : (p:ℤ)^2 ∣ y'-y) :
    Visible p w (tilted x y' T) (viewJet x y z J) := by
  have he : res p y' = res p y := by
    rw [← sub_eq_zero, ← map_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  have ht := h x y' z (hz.shift (tilted_difference x y' y f hd))
  unfold viewJet at *
  rwa [he] at ht

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime] {z : Plane (ZMod p)} {x y : ℤ}

theorem visible_direction {f g : Space ℤ} (hder : derivative f = primeT p*g)
    (hz : Visible p 1 (tilted x y f) z) :
    X^(p-1) ∣ tilted (res p x) (res p y) (red p g) - derivative z := by
  obtain ⟨A,hA,rfl⟩ := hz
  have hd := order_derivative hA
  rw [pow_one, map_sub, tilted, ← cut_derivative, hder, map_mul, cut_primeT,
    derivative_mul, primeYZ, derivative_C, zero_mul, zero_add, ← mul_sub] at hd
  have he : X^(p-1) ∣ tilted x y g - derivative A := by
    rw [X_pow_dvd_iff]
    intro j hj
    have hh := X_pow_dvd_iff.mp hd j hj
    rw [coeff_C_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (primeZ_ne p)
  have hr := _root_.map_dvd (resYZ p) he
  rw [map_pow, map_sub, resYZ, planeMap_X, tilted_map] at hr
  rw [resYZ, planeMap, mapRing_apply, derivative_map]
  exact hr

theorem visible_jetDir (g : Space (ZMod p)) (hz : Visible p 1 (tilted x y (liftExpand p g)) z) :
    X^(p-1) ∣ tilted (res p x) (res p y) (jetDir p g) - derivative z := by
  rw [← red_jetDir]
  exact visible_direction (liftExpand_derivative g) hz

theorem visible_of_contact (g : Space (ZMod p)) (hf : derivative (expand (Plane (ZMod p)) p g) = 0)
    (hx : X ∣ tilted (res p x) (res p y) (expand (Plane (ZMod p)) p g)) :
    ∃ z, Visible p 1 (tilted x y (liftExpand p g)) z := by
  apply extract_visible
  rw [resYZ, tilted_map, red_expand]
  exact cut_inseparable (Fact.out : p.Prime).pos hf hx

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} {p d e w : ℕ} [Fact p.Prime] {f T : Space ℤ}
variable {U : JetPoly p} {z : Plane (ZMod p)}

namespace Config

variable (c : Config p I J)

theorem jet_line (hT : Surface c.a c.b p d e T) (h : ShowsAt f T w U)
    {i : I} {j : J} (hj : j ∈ c.hits i) (hz : Visible p 1 (tilted (c.x i) (c.y i) f) z)
    {n : ℕ} (hn : n < p) :
    ((viewJet (c.x i) (c.y i) z U).coeff n).eval (res p (c.a j)) = 0 := by
  have hd := dvd_sub_comm.mp (c.incident i j hj)
  have hv := h.adjust _ _ _ hz hd
  exact hv.vanish hn (c.a j) (by rw [line_tilted, hT.vanish, zero_comp])

theorem jet_order (hT : Surface c.a c.b p d e T) (h : ShowsAt f T w U)
    (i : I) (hz : Visible p 1 (tilted (c.x i) (c.y i) f) z) :
    X^(c.r i-e) ∣ viewJet (c.x i) (c.y i) z U := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hp := hn.trans_le ((Nat.sub_le _ _).trans (c.r_le i))
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (c.slopes i) ?_ ?_
  · exact fun j ↦ c.jet_line hT h j.property hz hp
  · rw [Fintype.card_coe]
    exact ((h _ _ _ hz).degree hp).trans_lt ((Regular.of_tilted _ _ _ hT.slope n).trans_lt (by
      unfold r at hn
      omega))

end Config

end Erdos11.PrimePlane
end

#print axioms Erdos11.characteristic_polynomial_iterate
#print axioms Erdos11.differential_coprime_window
#print axioms Erdos11.differential_no_common_factor
#print axioms Erdos11.differential_not_stable
#print axioms Erdos11.inseparable_jet_coprime
#print axioms Erdos11.iterate_jet_order
#print axioms Erdos11.jetCoefficient_iterate
#print axioms Erdos11.jetCoefficient_not_dvd
#print axioms Erdos11.leibniz_characteristic_iterate
#print axioms Erdos11.weighted_jet_order
#print axioms Erdos11.weighted_jet_stability
#print axioms Erdos11.weighted_slope_interpolation
#print axioms Erdos11.PrimePlane.cut_difference
#print axioms Erdos11.PrimePlane.cut_inseparable
#print axioms Erdos11.PrimePlane.extract_visible
#print axioms Erdos11.PrimePlane.height_expand
#print axioms Erdos11.PrimePlane.jetDir_degree
#print axioms Erdos11.PrimePlane.jetDir_height
#print axioms Erdos11.PrimePlane.jetDir_map
#print axioms Erdos11.PrimePlane.liftExpand_degree
#print axioms Erdos11.PrimePlane.liftExpand_derivative
#print axioms Erdos11.PrimePlane.liftExpand_height
#print axioms Erdos11.PrimePlane.red_expand
#print axioms Erdos11.PrimePlane.red_jetDir
#print axioms Erdos11.PrimePlane.showsAt_add
#print axioms Erdos11.PrimePlane.showsAt_head
#print axioms Erdos11.PrimePlane.specialise_C
#print axioms Erdos11.PrimePlane.specialise_X
#print axioms Erdos11.PrimePlane.stage_lower
#print axioms Erdos11.PrimePlane.stage_prepend
#print axioms Erdos11.PrimePlane.stage_prime
#print axioms Erdos11.PrimePlane.stage_resume
#print axioms Erdos11.PrimePlane.stage_zero
#print axioms Erdos11.PrimePlane.tilted_difference
#print axioms Erdos11.PrimePlane.tilted_reduce
#print axioms Erdos11.PrimePlane.visible_direction
#print axioms Erdos11.PrimePlane.visible_jetDir
#print axioms Erdos11.PrimePlane.visible_of_contact
#print axioms Erdos11.PrimePlane.Box.add
#print axioms Erdos11.PrimePlane.Box.all
#print axioms Erdos11.PrimePlane.Box.const
#print axioms Erdos11.PrimePlane.Box.deg
#print axioms Erdos11.PrimePlane.Box.deriv
#print axioms Erdos11.PrimePlane.Box.lift
#print axioms Erdos11.PrimePlane.Box.map
#print axioms Erdos11.PrimePlane.Box.mono
#print axioms Erdos11.PrimePlane.Box.mul
#print axioms Erdos11.PrimePlane.Box.of_dvd
#print axioms Erdos11.PrimePlane.Box.of_prime
#print axioms Erdos11.PrimePlane.Box.pow
#print axioms Erdos11.PrimePlane.Box.sub
#print axioms Erdos11.PrimePlane.Box.width
#print axioms Erdos11.PrimePlane.Box.zero
#print axioms Erdos11.PrimePlane.Config.jet_line
#print axioms Erdos11.PrimePlane.Config.jet_order
#print axioms Erdos11.PrimePlane.Lifted.choose
#print axioms Erdos11.PrimePlane.Lifted.deg
#print axioms Erdos11.PrimePlane.Lifted.exists_stage
#print axioms Erdos11.PrimePlane.Lifted.ne
#print axioms Erdos11.PrimePlane.Lifted.pos
#print axioms Erdos11.PrimePlane.Lifted.qualified
#print axioms Erdos11.PrimePlane.Lifted.reduces
#print axioms Erdos11.PrimePlane.Lifted.split
#print axioms Erdos11.PrimePlane.Lifted.width
#print axioms Erdos11.PrimePlane.Rows.add
#print axioms Erdos11.PrimePlane.Rows.mono
#print axioms Erdos11.PrimePlane.Rows.monomial
#print axioms Erdos11.PrimePlane.Rows.mul
#print axioms Erdos11.PrimePlane.Rows.zero
#print axioms Erdos11.PrimePlane.ShowsAt.adjust
#print axioms Erdos11.PrimePlane.Stage.degree
#print axioms Erdos11.PrimePlane.Stage.leading
#print axioms Erdos11.PrimePlane.Stage.rows
#print axioms Erdos11.PrimePlane.Stage.showsAt
#print axioms Erdos11.PrimePlane.Visible.add
#print axioms Erdos11.PrimePlane.Visible.base
#print axioms Erdos11.PrimePlane.Visible.coeff
#print axioms Erdos11.PrimePlane.Visible.degree
#print axioms Erdos11.PrimePlane.Visible.lower
#print axioms Erdos11.PrimePlane.Visible.mul
#print axioms Erdos11.PrimePlane.Visible.pow
#print axioms Erdos11.PrimePlane.Visible.prime
#print axioms Erdos11.PrimePlane.Visible.shift
#print axioms Erdos11.PrimePlane.Visible.vanish
#print axioms Erdos11.PrimePlane.jetDir.eq_1
#print axioms Erdos11.PrimePlane.liftExpand.eq_1
#print axioms Erdos11.PrimePlane.planeMap.eq_1
#print axioms Erdos11.PrimePlane.resYZ.eq_1
#print axioms Erdos11.PrimePlane.resZ.eq_1
#print axioms Erdos11.PrimePlane.viewJet.eq_1
