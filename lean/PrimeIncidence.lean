module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PrimeElimination
public import Pairs

@[expose] public section
noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I R : Type*} [Fintype I] [CommRing R] [IsDomain R] [StrongRankCondition R]
variable [DecompositionMonoid (Plane R)] {d m : ℕ}

theorem contact_mass (x y : I → R) (hy : Function.Injective y) (t : I → ℕ)
    {F V : Plane R} (hf : Prime F) (hv : ¬F ∣ V) (hb : Box (8*d*m) (8*d*m) V)
    (h : ∀ i, X ∣ cut (x i) (y i) F →
      X^(t i) ∣ cut (x i) (y i) F ∧ X^(t i) ∣ cut (x i) (y i) V) :
    mass x y t F ≤ 8*d * (m * perimeter F) := by
  classical
  let w (i : I) := if X ∣ cut (x i) (y i) F then t i else 0
  have hh (i : I) : X^(w i) ∣ cut (x i) (y i) F ∧ X^(w i) ∣ cut (x i) (y i) V := by
    unfold w
    split
    · exact h i ‹_›
    · rw [pow_zero]
      exact ⟨one_dvd _,one_dvd _⟩
  have hcop := (hf.irreducible.isRelPrime_iff_not_dvd.mpr hv).symm
  have hbound := plane_intersections x y hy w hf.ne_zero hcop
    (fun i ↦ (hh i).2) (fun i ↦ (hh i).1)
  exact hbound.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hb.width)
    (Nat.mul_le_mul_right _ hb.deg)).trans (le_of_eq (by unfold perimeter; ring)))

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p d m : ℕ} [Fact p.Prime] {F g Q : Space (ZMod p)}

structure FactorData (d m : ℕ) (F g : Space (ZMod p)) : Prop where
  prime : Prime F
  pos : 0 < F.natDegree
  small : F.natDegree < p^2
  deriv : derivative F = 0
  expand : F = Polynomial.expand (Plane (ZMod p)) p g
  mult : 0 < m
  weight : m ≤ (d+d)/p
  short : m < p
  degree : m * (jetDir p g).natDegree ≤ d+d
  width : m * height (jetDir p g) ≤ d

theorem factor_data (hp : d+d < p^2) (hb : Box (d+d) d (F^m*Q)) (hf : Prime F)
    (hm : 0 < m) (hpos : 0 < F.natDegree) (hder : derivative F = 0) (hn : ¬F ∣ Q) :
    ∃ g, FactorData d m F g := by
  have hp' := (Fact.out : p.Prime).pos
  let g := contract p F
  have he : F = expand (Plane (ZMod p)) p g := (expand_contract p hder hp'.ne').symm
  have he' : F.natDegree = g.natDegree*p := by
    rw [he, expand_eq_comp_X_pow, natDegree_comp, natDegree_X_pow]
  have hge : p ≤ F.natDegree := by
    rw [he'] at hpos ⊢
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hpos)
  have hq : Q ≠ 0 := fun h ↦ hn (by rw [h]; exact dvd_zero _)
  have hbf := hb.of_dvd (dvd_mul_right _ _) (mul_ne_zero (pow_ne_zero m hf.ne_zero) hq)
  have hx := hbf.deg
  have hy := hbf.width
  rw [natDegree_pow] at hx
  rw [height_pow] at hy
  have hmul := (Nat.mul_le_mul_left m hge).trans hx
  have hs := hmul.trans_lt hp
  rw [pow_two] at hs
  refine ⟨g,hf,hpos,(Nat.le_mul_of_pos_left _ hm).trans_lt (hx.trans_lt hp),hder,he,hm,
    (Nat.le_div_iff_mul_le hp').mpr hmul,lt_of_mul_lt_mul_right hs (Nat.zero_le _),?_,?_⟩
  · rw [he] at hx
    exact (Nat.mul_le_mul_left m (jetDir_degree p g)).trans hx
  · rw [he] at hy
    exact (Nat.mul_le_mul_left m (jetDir_height hp' g)).trans hy

theorem FactorData.envelope_size (h : FactorData d m F g) {V : Space (ZMod p)}
    (hv : Box ((m+m)*(m*(jetDir p g).natDegree+(d+d)))
      ((m+m)*(m*height (jetDir p g)+d)) V) :
    Box (8*d*m) (8*d*m) V := by
  refine hv.mono ?_ ?_
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.degree _)).trans (le_of_eq (by ring))
  · refine (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.width _)).trans ?_
    nlinarith

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p d m : ℕ} [Fact p.Prime] {F g Q : Space (ZMod p)} {T : Space ℤ}

theorem FactorData.lifted (h : FactorData d m F g) : Lifted F (liftExpand p g) := by
  refine ⟨h.pos, (red_expand g).trans h.expand.symm,?_,?_⟩
  · rw [h.expand]
    exact liftExpand_degree g
  · rw [h.expand]
    exact liftExpand_height g

theorem FactorData.witness (h : FactorData d m F g) (hb : Box (d+d) d T)
    (he : red p T = F^m*Q) (hn : ¬F ∣ Q) :
    ∃ (w : ℕ) (J : JetPoly p) (V : Space (ZMod p)), J.natDegree ≤ m ∧
      ShowsAt (liftExpand p g) T w J ∧ Envelope (d+d) d m F (jetDir p g) J V := by
  obtain ⟨w,J,hw,hj,hne⟩ := h.lifted.exists_stage hb he hn
  have ht := hj.degree.trans hw
  obtain ⟨V,hV⟩ := fraction_envelope h.prime h.pos h.small h.expand (hj.leading hne)
    hj.rows h.mult ht h.short
  exact ⟨w,J,V,ht,hj.showsAt,hV⟩

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} {p d e m w : ℕ} [Fact p.Prime] {F g V : Space (ZMod p)}
variable {T : Space ℤ} {U : JetPoly p}

namespace Config

variable (c : Config p I J)

theorem jet_contact (hf : FactorData d m F g) (hs : Surface c.a c.b p d e T)
    (hu : U.natDegree ≤ m) (hshow : ShowsAt (liftExpand p g) T w U)
    (hv : Envelope (d+d) d m F (jetDir p g) U V) (i : I)
    (hx : X ∣ cut (c.px i) (c.py i) F) :
    X^(c.excess d e i) ∣ cut (c.px i) (c.py i) F ∧
      X^(c.excess d e i) ∣ cut (c.px i) (c.py i) V := by
  have hp := (Fact.out : p.Prime).pos
  have hr := c.r_le i
  refine ⟨(pow_dvd_pow _ ((Nat.sub_le _ _).trans hr)).trans
    (cut_inseparable hp hf.deriv hx),?_⟩
  have hz := hf.deriv
  rw [hf.expand] at hz hx
  obtain ⟨z,hz⟩ := visible_of_contact (x := c.x i) (y := c.y i) g hz hx
  have hh := c.jet_order hs hshow i hz
  apply candidate_vanish hv.vanishes z
  intro j hj
  have hl := (hj.trans hu).trans hf.weight
  have hw : c.excess d e i ≤ c.r i-e-j := by
    unfold excess
    generalize (d+d)/p = k at *
    omega
  refine (pow_dvd_pow _ hw).trans ?_
  exact action_order (c.px i) (c.py i) z (visible_jetDir g hz) U
    ((Nat.sub_le _ _).trans hr) hh j

end Config

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} {p d e : ℕ} [Fact p.Prime]

namespace Config

variable (c : Config p I J) [Fintype I]

theorem inseparable_bound (hp : d+d < p^2) {T : Space ℤ}
    (hf : Surface c.a c.b p d e T) : c.BadBound d e T := by
  intro F m Q hF hm hpos hder he hn
  have ht : Box (d+d) d T := ⟨hf.degree,hf.width⟩
  have hb : Box (d+d) d (F^m*Q) := by
    rw [← he]
    exact ht.map (resZ p)
  obtain ⟨g,hg⟩ := factor_data hp hb hF hm hpos hder hn
  obtain ⟨w,U,V,hU,hshow,hV⟩ := hg.witness ht he hn
  exact contact_mass c.px c.py c.py_injective (c.excess d e) hF hV.avoids
    (hg.envelope_size hV.size) (c.jet_contact hg hf hU hshow hV)

theorem incidence_bound [Fintype J] (hp : d+d < p^2)
    (hs : Fintype.card J * (d+d+1) < (e+1)*((d+1)*(d+1))) :
    c.total ≤ 29*d^2 + Fintype.card J + Fintype.card I * (e+1+(d+d)/p) := by
  obtain ⟨T,hT⟩ := exists_surface (p := p) c.a c.b hs
  exact c.count_surface hT (c.inseparable_bound hp hT)

end Config

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p m n d i : ℕ}

theorem surface_columns (n d : ℕ) :
    n * (d+d+1) < (2*n/(d+1)+1) * ((d+1)*(d+1)) := by
  have h := Nat.lt_mul_div_succ (2*n) (Nat.succ_pos d)
  have h' := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos d)
  nlinarith

theorem scale_cost (hnm : n ≤ m) (hmn : m ≤ 4*n) (hm : m ≤ p^2)
    (hu : m*n < 27*(d+1)^3) (hd : 128 ≤ d) :
    29*d^2 + n + m*(2*n/(d+1)+1+(d+d)/p) ≤ 90*d^2 := by
  have hsize := scale_m_le hmn hu hd
  have hmd : m ≤ d*p := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,pow_two m]
    exact Nat.mul_le_mul hsize hm
  have h₁ : m*(2*n/(d+1)) ≤ 54*(d+1)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
    have h := Nat.mul_le_mul_left m (Nat.div_mul_le_self (2*n) (d+1))
    nlinarith
  have h₂ : m*((d+d)/p) ≤ 2*d^2 := by
    have h := Nat.mul_le_mul_left d (Nat.mul_div_le (d+d) p)
    exact (Nat.mul_le_mul_right _ hmd).trans (by nlinarith only [h])
  have h₃ := Nat.pow_le_pow_left (show 64*(d+1) ≤ 65*d by omega) 2
  nlinarith

theorem balanced_number (hp : 0 < p) (hnm : n ≤ m) (hmn : m ≤ 4*n) (hm : m ≤ p^2)
    (hen : i^2 ≤ n*(i+m^2))
    (h : ∀ d, d+d < p^2 → i ≤ 29*d^2 + n + m*(2*n/(d+1)+1+(d+d)/p)) :
    i^3 ≤ 1000*m^2*n^2 := by
  obtain ⟨d,hl,hu⟩ := incidence_scale m n
  by_cases hd : 128 ≤ d
  · have hd' := scale_inside hp hm (hnm.trans hm) hl hd
    have hi := (h d hd').trans (scale_cost hnm hmn hm hu hd)
    calc
      _ ≤ (90*d^2)^3 := Nat.pow_le_pow_left hi _
      _ = 1000*(27*d^3)^2 := by ring
      _ ≤ 1000*(m*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
      _ = _ := by ring
  · exact small_balanced hnm hmn (hu.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) hen

variable {I J : Type*} [Fintype I] [Fintype J] [Fact p.Prime]

theorem Config.balanced_bound (c : Config p I J)
    (hnm : Fintype.card J ≤ Fintype.card I) (hmn : Fintype.card I ≤ 4*Fintype.card J) :
    c.total^3 ≤ 1000*(Fintype.card I)^2*(Fintype.card J)^2 := by
  have hm := Fintype.card_le_of_injective _ c.points
  rw [Fintype.card_prod, ZMod.card, ← pow_two] at hm
  exact balanced_number (Fact.out : p.Prime).pos hnm hmn hm c.energy
    (fun d hd ↦ c.incidence_bound hd (surface_columns _ _))

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {i m n d p : ℕ}

private theorem strict_share {a b s t : ℕ}
    (h : (9*a)^3 ≤ b^3*t) (hb : 0 < b) (ht : 1000*t < s^3) : 90*a < b*s := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = 1000*(9*a)^3 := by ring
    _ ≤ 1000*(b^3*t) := Nat.mul_le_mul_left _ h
    _ = b^3*(1000*t) := by ring
    _ < b^3*s^3 := Nat.mul_lt_mul_of_pos_left ht (pow_pos hb _)
    _ = _ := (mul_pow _ _ _).symm

theorem scale_excess (hp : 0 < p) (hm : m^2 ≤ p^3*n)
    (hl : 27*d^3 ≤ m*n) (hu : m*n < 27*(d+1)^3) :
    (29*d^2 + m*(2*n/(d+1)) + m*((d+d)/p))^3 ≤ 1000*(m*n)^2 := by
  have h₁ : (9*(29*d^2))^3 ≤ 29^3 * (m*n)^2 := by
    convert Nat.mul_le_mul_left (29^3) (Nat.pow_le_pow_left hl 2) using 1
    ring
  have h₂ : (9*(m*(2*n/(d+1))))^3 ≤ 54^3 * (m*n)^2 := by
    have h := Nat.mul_le_mul_left m (Nat.div_mul_le_self (2*n) (d+1))
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < d+1 by omega) 3)
    calc
      _ = (9*(m*(2*n/(d+1)*(d+1))))^3 := by ring
      _ ≤ (9*(m*(2*n)))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
      _ = 18^3 * (m*n)^2 * (m*n) := by ring
      _ ≤ 18^3 * (m*n)^2 * (27*(d+1)^3) := Nat.mul_le_mul_left _ hu.le
      _ = _ := by ring
  have h₃ : (9*(m*((d+d)/p)))^3 ≤ 6^3 * (m*n)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 3)
    calc
      _ = (9*(m*((d+d)/p*p)))^3 := by ring
      _ ≤ (9*(m*(d+d)))^3 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))) _
      _ = 6^3*m^3 * (27*d^3) := by ring
      _ ≤ 6^3*m^3 * (m*n) := Nat.mul_le_mul_left _ hl
      _ = (6^3*m^2*n) * m^2 := by ring
      _ ≤ (6^3*m^2*n) * (p^3*n) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  by_contra! h
  have a := strict_share h₁ (by decide) h
  have b := strict_share h₂ (by decide) h
  have c := strict_share h₃ (by decide) h
  generalize 29*d^2 = u, m*(2*n/(d+1)) = v, m*((d+d)/p) = w at a b c
  omega

theorem general_number (hp : 0 < p) (hm : m ≤ p^2) (hn : n ≤ p^2)
    (hi : i ≤ n*p)
    (h : ∀ d, d+d < p^2 → i ≤ 29*d^2 + n + m*(2*n/(d+1)+1+(d+d)/p)) :
    (i-m-n)^3 ≤ 1000*(m*n)^2 := by
  by_cases he : m^2 ≤ p^3*n
  · obtain ⟨d,hl,hu⟩ := incidence_scale m n
    have hd : d+d < p^2 := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
      have hx := hl.trans (Nat.mul_le_mul hm hn)
      have hy : p^2*p^2 ≤ (p^2)^3 := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right (pow_pos hp _) (by decide)
      nlinarith [hx.trans hy, pow_pos (pow_pos hp 2) 3]
    have hc := h d hd
    refine (Nat.pow_le_pow_left ?_ 3).trans (scale_excess hp he hl hu)
    rw [mul_add m, mul_add m, mul_one] at hc
    omega
  · calc
      _ ≤ (n*p)^3 := Nat.pow_le_pow_left
        ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hi)) _
      _ = (p^3*n)*n^2 := by ring
      _ ≤ m^2*n^2 := Nat.mul_le_mul_right _ (not_le.mp he).le
      _ ≤ _ := by rw [mul_pow]; omega

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]

namespace Config

variable (c : Config p I J)

omit [Fintype J] in
theorem per_line (j : J) [DecidableEq J] :
    (univ.filter fun i ↦ j ∈ c.hits i).card ≤ p := by
  let u := univ.filter fun i ↦ j ∈ c.hits i
  have hin : Function.Injective (fun i : u ↦ res p (c.x i.val)) := by
    intro i k he
    change res p (c.x i.val) = res p (c.x k.val) at he
    apply Subtype.ext
    apply c.points
    refine Prod.ext he ?_
    have hi := c.projected (mem_filter.mp i.property).2
    have hk := c.projected (mem_filter.mp k.property).2
    rw [he] at hi
    exact hi.trans hk.symm
  have h := Fintype.card_le_of_injective _ hin
  rwa [Fintype.card_coe,ZMod.card] at h

theorem trivial_bound : c.total ≤ Fintype.card J * p := by
  classical
  have hh (i : I) : c.r i = ∑ j, if j ∈ c.hits i then 1 else 0 := by
    rw [← sum_filter]
    simp [r]
  unfold total
  simp only [hh]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : J, p := by
      apply sum_le_sum
      intro j _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact c.per_line j
    _ = _ := by simp

theorem general_bound :
    (c.total - Fintype.card I - Fintype.card J)^3 ≤
      1000*(Fintype.card I*Fintype.card J)^2 := by
  have hm := Fintype.card_le_of_injective _ c.points
  have hn := Fintype.card_le_of_injective _ c.lines
  rw [Fintype.card_prod, ZMod.card, ← pow_two] at hm hn
  exact general_number (Fact.out : p.Prime).pos hm hn c.trivial_bound
    fun d hd ↦ c.incidence_bound hd (surface_columns _ _)

end Config

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11
open Finset

variable {L p r : ℕ}

theorem modulus_dvd_square (p : ℕ) : p ∣ p^2 := dvd_pow_self p (by decide : 2 ≠ 0)

def squareReduction (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (modulus_dvd_square p) (ZMod p)

def gridPowers (p L : ℕ) : Finset (ZMod (p^2)) :=
  (range L).image (((2:ℕ) : ZMod (p^2)) ^ ·)

def gridIncidences (A B : Finset (ZMod (p^2))) (u : ZMod (p^2)) :=
  {w ∈ (A ×ˢ A) ×ˢ (B ×ˢ B) | w.2.1*w.1.1 + w.2.2*w.1.2 = u}

def gridIncidenceEstimate (p : ℕ) : Prop :=
  ∀ (A B : Finset (ZMod (p^2))) (u : ZMod (p^2)),
    Set.InjOn (squareReduction p) A → Set.InjOn (squareReduction p) B →
    (∀ x ∈ B, IsUnit x) → IsUnit u →
    B.card ≤ A.card → A.card ≤ 2 * B.card →
    (gridIncidences A B u).card ^ 3 ≤ 1000 * A.card ^ 4 * B.card ^ 4

private theorem grid_power_eq (ho : L ≤ orderOf (2 : ZMod p)) {i j : ℕ}
    (hi : i < L) (hj : j < L)
    (he : squareReduction p (2^i) = squareReduction p (2^j)) : i = j := by
  rw [map_pow, map_pow, map_ofNat] at he
  exact pow_injOn_Iio_orderOf (hi.trans_le ho) (hj.trans_le ho) he

theorem gridPowers_injective (ho : L ≤ orderOf (2 : ZMod p)) :
    Set.InjOn (squareReduction p) (gridPowers p L) := by
  intro x hx y hy he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [grid_power_eq ho (mem_range.mp hi) (mem_range.mp hj) he]

theorem gridPowers_card (ho : L ≤ orderOf (2 : ZMod p)) :
    (gridPowers p L).card = L := by
  refine (card_image_of_injOn ?_).trans (card_range _)
  exact fun _ hi _ hj he ↦ grid_power_eq ho (mem_range.mp hi) (mem_range.mp hj)
    (congrArg (squareReduction p) he)

end Erdos11
end

noncomputable section
namespace Erdos11.PrimePlane
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

abbrev Square (p : ℕ) := ZMod (p^2)

def liftPoint (x : Square p) : ℤ := x.val

theorem liftPoint_res (x : Square p) : res p (liftPoint x) = squareReduction p x := by
  have h := map_natCast (squareReduction p) x.val
  rw [ZMod.natCast_zmod_val] at h
  change ((x.val:ℤ):ZMod p) = _
  rw [Int.cast_natCast]
  exact h.symm

theorem square_points {A D : Finset (Square p)}
    (hA : Set.InjOn (squareReduction p) A) (hD : Set.InjOn (squareReduction p) D) :
    Function.Injective (fun i : A ×ˢ D ↦
      (res p (liftPoint i.val.1),res p (liftPoint i.val.2))) := by
  intro i j h
  simp only [liftPoint_res,Prod.mk.injEq] at h
  obtain ⟨h₁,h₂⟩ := mem_product.mp i.property
  obtain ⟨h₃,h₄⟩ := mem_product.mp j.property
  exact Subtype.ext (Prod.ext (hA h₁ h₃ h.1) (hD h₂ h₄ h.2))

theorem square_lines {B : Finset (Square p)} (hB : Set.InjOn (squareReduction p) B)
    {u : Square p} (hu : IsUnit u) {v : (B ×ˢ B) → Square p}
    (hv : ∀ j : B ×ˢ B, j.val.2 * v j = 1) :
    Function.Injective (fun j : B ×ˢ B ↦
      (res p (liftPoint (-(j.val.1*v j))),res p (liftPoint (u*v j)))) := by
  let π := squareReduction p
  have hp (j : B ×ˢ B) : π j.val.2 * π (v j) = 1 := by rw [← map_mul,hv,map_one]
  intro i j h
  simp only [liftPoint_res,Prod.mk.injEq,map_neg,map_mul,neg_inj] at h
  have he : π (v i) = π (v j) := mul_left_cancel₀ (hu.map π).ne_zero h.2
  have hne : π (v i) ≠ 0 := right_ne_zero_of_mul (hp i ▸ one_ne_zero)
  obtain ⟨h₁,h₂⟩ := mem_product.mp i.property
  obtain ⟨h₃,h₄⟩ := mem_product.mp j.property
  refine Subtype.ext (Prod.ext (hB h₁ h₃ ?_) (hB h₂ h₄ ?_))
  · apply mul_right_cancel₀ hne
    exact h.1.trans (by rw [← he])
  · apply mul_right_cancel₀ hne
    exact (hp i).trans (by rw [he]; exact (hp j).symm)

theorem square_incident {x y a b u v : Square p} (hv : b*v = 1) (he : a*x+b*y = u) :
    (p:ℤ)^2 ∣ liftPoint y - (liftPoint (-(a*v))*liftPoint x+liftPoint (u*v)) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [liftPoint, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero]
  rw [← he]
  calc
    y = b*v*y := by rw [hv,one_mul]
    _ = _ := by ring

private theorem filtered_card {α : Type*} (u : Finset α) (q : α → Prop) [DecidablePred q] :
    (u.filter q).card = ∑ x ∈ u, if q x then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem grid_count {I J : Type*} (s : Finset I) (t : Finset J)
    (P : I × J → Prop) [DecidablePred P] :
    ((s ×ˢ t).filter P).card = ∑ i : s, (univ.filter fun j : t ↦ P (i.val,j.val)).card := by
  simp only [filtered_card, sum_product]
  rw [← sum_attach s]
  exact sum_congr rfl fun i _ ↦ (sum_attach t (fun j ↦ if P (i.val,j) then 1 else 0)).symm

end Erdos11.PrimePlane
end

noncomputable section
namespace Erdos11
open PrimePlane Finset

variable {p L r : ℕ}

theorem square_incidence_bound {p : ℕ} [Fact p.Prime] (s t : Finset (Square p × Square p))
    (hs : Set.InjOn (fun z : Square p × Square p ↦ (squareReduction p z.1, squareReduction p z.2)) s)
    (ht : Set.InjOn (fun z : Square p × Square p ↦ (squareReduction p z.1, squareReduction p z.2)) t) :
    (((s ×ˢ t).filter (fun w ↦ w.1.2 = w.2.1*w.1.1+w.2.2)).card - s.card - t.card)^3 ≤
      1000*(s.card*t.card)^2 := by
  let P (w : (Square p × Square p) × Square p × Square p) :=
    w.1.2 = w.2.1*w.1.1+w.2.2
  have h {u : Finset (Square p × Square p)}
      (hu : Set.InjOn (fun z : Square p × Square p ↦ (squareReduction p z.1, squareReduction p z.2)) u) :
      Function.Injective (fun i : u ↦
        (res p (liftPoint i.val.1),res p (liftPoint i.val.2))) := by
    intro i j he
    simp only [liftPoint_res] at he
    exact Subtype.ext (hu i.property j.property he)
  let c : Config p s t :=
    { x := fun i ↦ liftPoint i.val.1
      y := fun i ↦ liftPoint i.val.2
      a := fun j ↦ liftPoint j.val.1
      b := fun j ↦ liftPoint j.val.2
      hits := fun i ↦ univ.filter (fun j ↦ P (i.val,j.val))
      points := h hs
      lines := h ht
      incident := by
        intro i j h'
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [liftPoint, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_eq_zero]
        exact (mem_filter.mp h').2 }
  have hgen := c.general_bound
  rw [Fintype.card_coe,Fintype.card_coe] at hgen
  have hc : ((s ×ˢ t).filter (fun w ↦ w.1.2 = w.2.1*w.1.1+w.2.2)).card = c.total :=
    grid_count s t P
  rw [hc]
  exact hgen

def rectangleGrid (A D B : Finset (Square p)) (u : Square p) :=
  {w ∈ (A ×ˢ D) ×ˢ B ×ˢ B | w.2.1*w.1.1 + w.2.2*w.1.2 = u}

theorem rectangle_estimate (hp : p.Prime) {A D B : Finset (Square p)} {u : Square p}
    (hA : Set.InjOn (squareReduction p) A) (hD : Set.InjOn (squareReduction p) D)
    (hB : Set.InjOn (squareReduction p) B) (hb : ∀ b ∈ B, IsUnit b) (hu : IsUnit u)
    (hDA : D.card = A.card) (hBA : B.card ≤ A.card) (hAB : A.card ≤ 2*B.card) :
    (rectangleGrid A D B u).card^3 ≤ 1000*A.card^4*B.card^4 := by
  let : Fact p.Prime := ⟨hp⟩
  have hunit (j : B ×ˢ B) : ∃ v : Square p, j.val.2*v = 1 :=
    (hb _ (mem_product.mp j.property).2).exists_right_inv
  choose v hv using hunit
  let P (w : (Square p × Square p) × Square p × Square p) :=
    w.2.1*w.1.1 + w.2.2*w.1.2 = u
  let c : Config p (A ×ˢ D) (B ×ˢ B) :=
    { x := fun i ↦ liftPoint i.val.1
      y := fun i ↦ liftPoint i.val.2
      a := fun j ↦ liftPoint (-(j.val.1 * v j))
      b := fun j ↦ liftPoint (u * v j)
      hits := fun i ↦ univ.filter (fun j ↦ P (i.val,j.val))
      points := square_points hA hD
      lines := square_lines hB hu hv
      incident := fun i j h ↦ square_incident (hv j) (mem_filter.mp h).2 }
  have hi : (rectangleGrid A D B u).card = c.total := grid_count _ _ P
  have ha : Fintype.card (A ×ˢ D) = A.card^2 := by
    rw [Fintype.card_coe,card_product,hDA,pow_two A.card]
  have hb' : Fintype.card (B ×ˢ B) = B.card^2 := by rw [Fintype.card_coe,card_product,pow_two B.card]
  have hmn : Fintype.card (A ×ˢ D) ≤ 4*Fintype.card (B ×ˢ B) := by
    rw [ha,hb']
    exact (Nat.pow_le_pow_left hAB 2).trans (le_of_eq (by ring))
  have h := c.balanced_bound (by rw [ha,hb']; exact Nat.pow_le_pow_left hBA _) hmn
  rw [hi]
  rw [ha,hb',← pow_mul,← pow_mul] at h
  exact h

theorem grid_estimate (hp : p.Prime) : gridIncidenceEstimate p := by
  intro A B u hA hB hb hu hBA hAB
  exact rectangle_estimate hp hA hA hB hb hu rfl hBA hAB

variable {s a b : ℕ} {S : Finset (ℕ × ℕ)}

private def shiftedPowers (p a s : ℕ) : Finset (Square p) :=
  (gridPowers p s).image fun x ↦ (2:Square p)^a*x

private theorem shiftedPowers_info (h₂ : IsUnit (2 : Square p))
    (hd : s ≤ orderOf (2 : ZMod p)) (a : ℕ) :
    Set.InjOn (squareReduction p) (shiftedPowers p a s) ∧ (shiftedPowers p a s).card = s := by
  have hu := h₂.pow a
  constructor
  · intro x hx y hy he
    obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
    rw [map_mul,map_mul] at he
    rw [gridPowers_injective hd hx₀ hy₀ ((hu.map _).mul_right_inj.mp he)]
  · exact (card_image_of_injective _ (fun _ _ h ↦ hu.mul_right_inj.mp h)).trans
      (gridPowers_card hd)

private theorem pow_eq_in_Ico (hd : s ≤ orderOf (2 : ZMod p)) {x y : ℕ}
    (hx : x ∈ Ico a (a+s)) (hy : y ∈ Ico a (a+s))
    (he : (2:ZMod p)^x = 2^y) : x = y := by
  obtain ⟨hx,hx'⟩ := mem_Ico.mp hx
  obtain ⟨hy,hy'⟩ := mem_Ico.mp hy
  have hu : IsUnit (2 : ZMod p) := (orderOf_pos_iff.mp (by omega)).isUnit
  have he' : (2:ZMod p)^(x-a) = 2^(y-a) := by
    apply (hu.pow a).mul_right_inj.mp
    rw [← pow_add,← pow_add,Nat.add_sub_of_le hx,Nat.add_sub_of_le hy,he]
  have heq : x-a = y-a := pow_injOn_Iio_orderOf
    (show x-a < orderOf (2:ZMod p) by omega) (show y-a < orderOf (2:ZMod p) by omega) he'
  omega

private theorem tile_maximum {α : Type*} {T : Finset α} (f : α → ℕ × ℕ)
    {k : ℕ} (hs : 0 < s)
    (h : ∀ z ∈ T, f z ∈ Ico a (a+k*s) ×ˢ Ico b (b+k*s)) :
    ∃ (U : Finset α) (c d : ℕ), U ⊆ T ∧
      (∀ z ∈ U, f z ∈ Ico c (c+s) ×ˢ Ico d (d+s)) ∧ T.card ≤ k^2*U.card := by
  rcases T.eq_empty_or_nonempty with he|⟨z,hz⟩
  · exact ⟨∅,0,0,by simp [he]⟩
  let g (z : α) := (((f z).1-a)/s,((f z).2-b)/s)
  let B := range k ×ˢ range k
  let F (u : ℕ × ℕ) := T.filter fun z ↦ g z = u
  have hmap : Set.MapsTo g T B := by
    intro z hz
    have h' := h z hz
    simp only [mem_product,mem_Ico] at h'
    exact mem_product.mpr
      ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (by omega)),
       mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (by omega))⟩
  obtain ⟨u,_,hu⟩ := exists_max_image B (fun v ↦ (F v).card) ⟨_,hmap hz⟩
  refine ⟨F u,a+u.1*s,b+u.2*s,filter_subset _ _,?_,?_⟩
  · have hx {i c : ℕ} (hi : i ∈ Ico c (c+k*s)) :
        i ∈ Ico (c+(i-c)/s*s) (c+(i-c)/s*s+s) := by
      have hh := Nat.lt_mul_div_succ (i-c) hs
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s ((i-c)/s)] at hh
      rw [mem_Ico] at hi ⊢
      have := Nat.div_mul_le_self (i-c) s
      omega
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨x,y⟩ := mem_product.mp (h v hv)
    rw [← he]
    exact mem_product.mpr ⟨hx x,hx y⟩
  · rw [card_eq_sum_card_fiberwise hmap]
    have hsum := sum_le_card_nsmul B (fun v ↦ (F v).card) _ hu
    rw [nsmul_eq_mul,Nat.cast_id,show B.card = k^2 by simp [B,pow_two]] at hsum
    exact hsum

private def augmented (s : ℕ) (w : (ℕ × ℕ) × ℕ × ℕ) :=
  (s-w.2.1+w.1.1,s-w.2.2+w.1.2)

private theorem shifted_incidence_lower {t : ℕ} {T : Finset ((ℕ × ℕ) × ℕ × ℕ)}
    (hd : s ≤ orderOf (2 : ZMod p)) (ht : t ≤ orderOf (2 : ZMod p))
    (hT : T ⊆ S ×ˢ range s ×ˢ range s)
    (hh : ∀ z ∈ S, 2^z.1 + 2^z.2 ≡ r [MOD p^2])
    (hA : ∀ z ∈ T, augmented s z ∈ Ico a (a+2*s) ×ˢ Ico b (b+2*s))
    {g : ℕ × ℕ → ℕ × ℕ}
    (hsep : ∀ z ∈ T, augmented s z ∈ Ico (g z.2).1 ((g z.2).1+t) ×ˢ
      Ico (g z.2).2 ((g z.2).2+t)) :
    T.card ≤ (rectangleGrid (shiftedPowers p a (2*s)) (shiftedPowers p b (2*s))
      (gridPowers p s) ((2:Square p)^s*r)).card := by
  let f (w : (ℕ × ℕ) × ℕ × ℕ) :=
    (((2:Square p)^(augmented s w).1, (2:Square p)^(augmented s w).2),
      (2:Square p)^w.2.1, (2:Square p)^w.2.2)
  have hmem {a x : ℕ} (hx : x ∈ Ico a (a+2*s)) :
      (2:Square p)^x ∈ shiftedPowers p a (2*s) := by
    rw [mem_Ico] at hx
    refine mem_image.mpr ⟨_, mem_image.mpr ⟨x-a,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le hx.1]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨z,c,d⟩ hw
    obtain ⟨hz,hc,hd'⟩ := show z ∈ S ∧ c < s ∧ d < s from by
      simpa only [mem_product,mem_range] using hT hw
    obtain ⟨hx,hy⟩ := mem_product.mp (hA _ hw)
    have he := hh z hz
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at he
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hmem hx,hmem hy⟩,
      mem_product.mpr ⟨mem_image.mpr ⟨c,mem_range.mpr hc,rfl⟩,
        mem_image.mpr ⟨d,mem_range.mpr hd',rfl⟩⟩⟩,?_⟩
    dsimp only [f,augmented]
    rw [← pow_add,← pow_add,show c+(s-c+z.1) = s+z.1 by omega,
        show d+(s-d+z.2) = s+z.2 by omega,pow_add,pow_add,← mul_add,he]
  · rintro ⟨z,c,d⟩ hw ⟨w,e,u⟩ hv he
    have step {a x y l : ℕ} (hl : l ≤ orderOf (2:ZMod p))
        (hx : x ∈ Ico a (a+l)) (hy : y ∈ Ico a (a+l))
        (hxy : (2:Square p)^x = 2^y) : x = y := by
      apply pow_eq_in_Ico hl hx hy
      simpa only [map_pow,map_ofNat] using congrArg (squareReduction p) hxy
    have plain {x y : ℕ} (hx : x ∈ range s) (hy : y ∈ range s)
        (hxy : (2:Square p)^x = 2^y) : x = y :=
      step (a:=0) hd (mem_Ico.mpr ⟨Nat.zero_le _,by simpa using hx⟩)
        (mem_Ico.mpr ⟨Nat.zero_le _,by simpa using hy⟩) hxy
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨hc,hd'⟩ := mem_product.mp (mem_product.mp (hT hw)).2
    obtain ⟨he',hu⟩ := mem_product.mp (mem_product.mp (hT hv)).2
    have hce : c = e := plain hc he' he.2.1
    have hdu : d = u := plain hd' hu he.2.2
    subst e u
    obtain ⟨hx,hy⟩ := mem_product.mp (hsep _ hw)
    obtain ⟨hx',hy'⟩ := mem_product.mp (hsep _ hv)
    have h₁ := step ht hx hx' he.1.1
    have h₂ := step ht hy hy' he.1.2
    dsimp only [augmented] at h₁ h₂
    rw [Prod.ext (Nat.add_left_cancel h₁) (Nat.add_left_cancel h₂)]

theorem pairHits_cube_augmented_unit {k : ℕ} (hp : p.Prime) (ho : Odd p) (hs : 0 < s)
    (hd : 2*s ≤ orderOf (2 : ZMod p)) (hr : IsUnit (r : Square p))
    (hL : L+s ≤ k*(2*s)) (hS : S ⊆ Ico a (a+L) ×ˢ Ico b (b+L))
    (hh : ∀ z ∈ S, 2^z.1 + 2^z.2 ≡ r [MOD p^2]) :
    S.card^3 * s^4 ≤ 16000*(k*s)^6 := by
  let T := S ×ˢ range s ×ˢ range s
  have ht : ∀ z ∈ T, augmented s z ∈ Ico a (a+k*(2*s)) ×ˢ Ico b (b+k*(2*s)) := by
    rintro ⟨z,c,d⟩ hz
    obtain ⟨h,hc,hd'⟩ := show z ∈ S ∧ c < s ∧ d < s from by
      simpa only [T,mem_product,mem_range] using hz
    have h' := hS h
    simp only [mem_product,mem_Ico,augmented] at h' ⊢
    omega
  obtain ⟨U,c,d,hU,hA,hm⟩ := tile_maximum _ (by omega) ht
  have h₂ : IsUnit (2:Square p) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 (p^2)).mpr
      (ho.coprime_two_left.pow_right 2)
  have hd' : s ≤ orderOf (2 : ZMod p) := by omega
  obtain ⟨hc,hC⟩ := shiftedPowers_info h₂ hd c
  obtain ⟨hd'',hD⟩ := shiftedPowers_info h₂ hd d
  have hu (x : Square p) (hx : x ∈ gridPowers p s) : IsUnit x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h₂.pow i
  have h := rectangle_estimate hp hc hd'' (gridPowers_injective hd') hu ((h₂.pow s).mul hr)
    (hD.trans hC.symm) (by rw [hC,gridPowers_card hd']; omega) (by rw [hC,gridPowers_card hd'])
  rw [hC,gridPowers_card hd'] at h
  have hgrid := shifted_incidence_lower hd' hd hU hh hA (g:=fun _ ↦ (c,d)) hA
  have hh' := hm.trans (Nat.mul_le_mul_left _ hgrid)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hs 2)
  calc
    _ = T.card^3 := by simp only [T,card_product,card_range]; ring
    _ ≤ _ := Nat.pow_le_pow_left hh' 3
    _ = _ := mul_pow _ _ 3
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem pairHits_cube_shifted_unit (hp : p.Prime) (ho : Odd p) (hs : 0 < s)
    (hd : 2*s ≤ orderOf (2 : ZMod p)) (hr : IsUnit (r : Square p))
    (hS : S ⊆ Ico a (a+s) ×ˢ Ico b (b+s))
    (hh : ∀ z ∈ S, 2^z.1 + 2^z.2 ≡ r [MOD p^2]) :
    S.card^3 ≤ 16000*s^2 := by
  have h := pairHits_cube_augmented_unit (k:=1) hp ho hs hd hr (by omega) hS hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hs 4)
  convert h using 1
  ring

theorem pairHits_le_gridIncidences (ho : L ≤ orderOf (2 : ZMod p)) (r : ℕ) :
    (pairHits L p r).card * L ^ 2 ≤
      (gridIncidences (gridPowers p (2*L)) (gridPowers p L) ((2 : ZMod (p^2))^L*r)).card := by
  let T := pairHits L p r ×ˢ range L ×ˢ range L
  let g (z : ℕ × ℕ) := (L-z.1,L-z.2)
  have hsep : ∀ z ∈ T, augmented L z ∈ Ico (g z.2).1 ((g z.2).1+L) ×ˢ
      Ico (g z.2).2 ((g z.2).2+L) := by
    intro z hz
    have hm := (mem_filter.mp (mem_product.mp hz).1).1
    simp only [mem_product,mem_range,mem_Ico,augmented,g] at hm ⊢
    omega
  have hA : ∀ z ∈ T, augmented L z ∈ Ico 0 (0+2*L) ×ˢ Ico 0 (0+2*L) := by
    intro z hz
    have h := hsep z hz
    simp only [mem_product,mem_Ico,g] at h ⊢
    omega
  have h := shifted_incidence_lower (S:=pairHits L p r) (r:=r) (T:=T) ho ho (Subset.refl _)
    (fun _ h ↦ (mem_filter.mp h).2) hA (g:=g) hsep
  have h0 : shiftedPowers p 0 (2*L) = gridPowers p (2*L) := by simp [shiftedPowers]
  have hcard : T.card = (pairHits L p r).card*L^2 := by
    simp only [T,card_product,card_range,pow_two]
  rw [h0,hcard] at h
  exact h

theorem pairHits_cube_of_gridEstimate (hgrid : gridIncidenceEstimate p)
    (ho : 2 * L ≤ orderOf (2 : ZMod p)) (h2 : IsUnit (2 : ZMod (p^2)))
    (hr : IsUnit (r : ZMod (p^2))) :
    (pairHits L p r).card ^ 3 ≤ 16000 * L ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · unfold pairHits
    simp
  have ho' : L ≤ orderOf (2 : ZMod p) := by omega
  have hB (x : ZMod (p^2)) (hx : x ∈ gridPowers p L) : IsUnit x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h2.pow i
  have h := hgrid _ _ _ (gridPowers_injective ho) (gridPowers_injective ho') hB
    ((h2.pow L).mul hr) (by rw [gridPowers_card ho', gridPowers_card ho]; omega)
    (by rw [gridPowers_card ho, gridPowers_card ho'])
  rw [gridPowers_card ho, gridPowers_card ho'] at h
  have hle := (Nat.pow_le_pow_left (pairHits_le_gridIncidences ho' r) 3).trans h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hL 6)
  convert hle using 1 <;> ring

theorem pairHits_cube (hp : p.Prime) (ho : 2*L ≤ orderOf (2 : ZMod p))
    (h2 : IsUnit (2 : ZMod (p^2))) (hr : IsUnit (r : ZMod (p^2))) :
    (pairHits L p r).card ^ 3 ≤ 16000 * L^2 :=
  pairHits_cube_of_gridEstimate (grid_estimate hp) ho h2 hr

end Erdos11
end

noncomputable section
namespace Erdos11
open Finset

variable {p L r : ℕ}

theorem unit_square_of_projection (n p : ℕ) (h : IsUnit (n : ZMod p)) :
    IsUnit (n : ZMod (p^2)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (((ZMod.isUnit_iff_coprime _ _).mp h).pow_right 2)

theorem unit_of_short_hit (hp : p.Prime) (ho : 2*L ≤ orderOf (2 : ZMod p))
    (h : (pairHits L p r).Nonempty) :
    IsUnit (2 : ZMod (p^2)) ∧ IsUnit (r : ZMod (p^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨i,j⟩,hij⟩ := h
  obtain ⟨hm,he⟩ := mem_filter.mp hij
  simp only [mem_product,mem_range] at hm
  have h2 : IsUnit (2 : ZMod p) :=
    (orderOf_pos_iff.mp (by omega)).isUnit
  have hu := unit_square_of_projection 2 p (by simpa only [Nat.cast_ofNat] using h2)
  rw [Nat.cast_ofNat] at hu
  refine ⟨hu,unit_square_of_projection r p ?_⟩
  rw [isUnit_iff_ne_zero]
  intro hr
  have hmod : 2^i+2^j ≡ r [MOD p] :=
    he.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, hr] at hmod
  have hs : (2:ZMod p)^(i*2) = 2^(j*2) := by
    rw [pow_mul, pow_mul, eq_neg_of_add_eq_zero_left hmod, neg_sq]
  have heq : i*2 = j*2 :=
    pow_injOn_Iio_orderOf (show i*2 < orderOf (2 : ZMod p) by omega)
      (show j*2 < orderOf (2 : ZMod p) by omega) hs
  have hi : i = j := by omega
  rw [hi,← two_mul] at hmod
  exact (h2.mul (h2.pow j)).ne_zero hmod

theorem pairHits_cube_half_order (hp : p.Prime) (ho : 2*L ≤ orderOf (2 : ZMod p)) (r : ℕ) :
    (pairHits L p r).card^3 ≤ 16000*L^2 := by
  by_cases h : (pairHits L p r).Nonempty
  · obtain ⟨h₂,hr⟩ := unit_of_short_hit hp ho h
    exact pairHits_cube hp ho h₂ hr
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

end Erdos11
end

noncomputable section
namespace Erdos11
open PrimePlane Finset

variable {p L r : ℕ}

private theorem grid_union (A D B : Finset (Square p)) (u : Square p) :
    (gridIncidences (A ∪ D) B u).card ≤
      ((rectangleGrid A A B u).card + (rectangleGrid A D B u).card) +
      ((rectangleGrid D A B u).card + (rectangleGrid D D B u).card) := by
  have hs : gridIncidences (A ∪ D) B u ⊆
      (rectangleGrid A A B u ∪ rectangleGrid A D B u) ∪
      (rectangleGrid D A B u ∪ rectangleGrid D D B u) := by
    intro w hw
    simp only [gridIncidences,rectangleGrid,mem_filter,mem_product,mem_union] at hw ⊢
    obtain ⟨⟨⟨hx,hy⟩,hb⟩,hu⟩ := hw
    rcases hx with h|h <;> rcases hy with k|k
    · exact .inl (.inl ⟨⟨⟨h,k⟩,hb⟩,hu⟩)
    · exact .inl (.inr ⟨⟨⟨h,k⟩,hb⟩,hu⟩)
    · exact .inr (.inl ⟨⟨⟨h,k⟩,hb⟩,hu⟩)
    · exact .inr (.inr ⟨⟨⟨h,k⟩,hb⟩,hu⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))

private theorem four_cubes {a b c d i n : ℕ} (hi : i ≤ a+b+(c+d))
    (ha : a^3 ≤ n) (hb : b^3 ≤ n) (hc : c^3 ≤ n) (hd : d^3 ≤ n) : i^3 ≤ 64*n := by
  have h {x y : ℕ} (hx : x^3 ≤ n) (hy : y^3 ≤ n) : (max x y)^3 ≤ n := by
    rcases max_choice x y with e|e
    · rwa [e]
    · rwa [e]
  have hh := h (h ha hb) (h hc hd)
  calc
    _ ≤ (4*max (max a b) (max c d))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 64 * (max (max a b) (max c d))^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private theorem doubled_window (p L : ℕ) :
    gridPowers p (2*L) =
      gridPowers p L ∪ (gridPowers p L).image (fun x ↦ (2:Square p)^L*x) := by
  ext x
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    by_cases he : i < L
    · exact .inl (mem_image.mpr ⟨i,mem_range.mpr he,rfl⟩)
    · exact .inr (mem_image.mpr ⟨_,mem_image.mpr ⟨i-L,mem_range.mpr (by omega),rfl⟩,
        by rw [Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le (not_lt.mp he)]⟩)
  · rintro (h|h)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le (by omega)),rfl⟩
    · obtain ⟨_,hx,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [mem_range] at hi
      exact mem_image.mpr ⟨L+i,mem_range.mpr (by omega),pow_add _ _ _⟩

theorem pairHits_cube_order_unit (hp : p.Prime) (ho : L ≤ orderOf (2 : ZMod p))
    (h₂ : IsUnit (2 : Square p)) (hr : IsUnit (r : Square p)) :
    (pairHits L p r).card^3 ≤ 64000 * L^2 := by
  rcases Nat.eq_zero_or_pos L with rfl|hl
  · unfold pairHits
    simp
  let A := gridPowers p L
  let s := (2:Square p)^L
  let D := A.image (fun x ↦ s*x)
  have hs : IsUnit s := h₂.pow _
  have hb (x : Square p) (hx : x ∈ A) : IsUnit x := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact h₂.pow j
  have ha := gridPowers_injective ho
  obtain ⟨hd,hD⟩ : Set.InjOn (squareReduction p) D ∧ D.card = L := shiftedPowers_info h₂ ho L
  have hA : A.card = L := gridPowers_card ho
  have hrect {X Y : Finset (Square p)} (hx : Set.InjOn (squareReduction p) X)
      (hy : Set.InjOn (squareReduction p) Y) (hX : X.card = L) (hY : Y.card = L) :
      (rectangleGrid X Y A (s*r)).card^3 ≤ 1000*L^4*L^4 := by
    have h := rectangle_estimate hp hx hy ha hb (hs.mul hr)
      (hY.trans hX.symm) (hA.trans hX.symm).le (by rw [hX,gridPowers_card ho];omega)
    rwa [hX,gridPowers_card ho] at h
  have hbound := four_cubes (grid_union A D A (s*r))
    (hrect ha ha hA hA) (hrect ha hd hA hD) (hrect hd ha hD hA) (hrect hd hd hD hD)
  have hh := pairHits_le_gridIncidences ho r
  rw [doubled_window] at hh
  have hu := (Nat.pow_le_pow_left hh 3).trans hbound
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hl 6)
  convert hu using 1 <;> ring

end Erdos11
end

noncomputable section
namespace Erdos11
open PrimePlane Finset

variable {p L r : ℕ} [Fact p.Prime]

theorem square_unit_of_nonzero {a : Square p} (h : squareReduction p a ≠ 0) : IsUnit a := by
  have he := map_natCast (squareReduction p) a.val
  rw [ZMod.natCast_zmod_val] at he
  have hu := unit_square_of_projection a.val p (isUnit_iff_ne_zero.mpr (he ▸ h))
  rwa [ZMod.natCast_zmod_val] at hu

variable {s a b : ℕ}

private theorem nonunit_collision {t : ℕ} {z w : ℕ × ℕ}
    (hs : s ≤ orderOf (2:ZMod p)) (hd : t ≤ orderOf (2:ZMod p))
    (hz : squareReduction p (r:Square p) = 0) (hr : (r:Square p) ≠ 0)
    (hx : 2^z.1+2^z.2 ≡ r [MOD p^2]) (hy : 2^w.1+2^w.2 ≡ r [MOD p^2])
    (hu : z.1 ∈ Ico a (a+s)) (hv : w.1 ∈ Ico a (a+s))
    (hxy : z.1+w.2 ∈ Ico b (b+t)) (hyx : w.1+z.2 ∈ Ico b (b+t)) :
    z = w := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hx hy
  have hcross : ((2:Square p)^z.1-2^w.1)*r = 2^(z.1+w.2)-2^(w.1+z.2) := by
    rw [sub_mul,pow_add,pow_add]
    calc
      _ = (2:Square p)^z.1 * (2^w.1 + 2^w.2) - 2^w.1 * (2^z.1 + 2^z.2) := by
        rw [hx,hy]
      _ = _ := by ring
  have he := congrArg (squareReduction p) hcross
  rw [map_mul,hz,mul_zero,map_sub,map_pow,map_pow,map_ofNat,eq_comm,sub_eq_zero] at he
  have hc := pow_eq_in_Ico hd hxy hyx he
  rw [hc,sub_self] at hcross
  have ht : squareReduction p ((2:Square p)^z.1-2^w.1) = 0 := by
    by_contra h
    exact hr ((square_unit_of_nonzero h).mul_right_eq_zero.mp hcross)
  rw [map_sub,map_pow,map_pow,map_ofNat,sub_eq_zero] at ht
  have hxw := pow_eq_in_Ico hs hu hv ht
  exact Prod.ext hxw (by omega)

private theorem sorted_congruent {u v : ℕ × ℕ}
    (ho : L ≤ orderOf (2 : ZMod p)) (hr : squareReduction p (r : Square p) = 0)
    (hne : (r:Square p) ≠ 0) (hu : u ∈ pairHits L p r) (hv : v ∈ pairHits L p r)
    (hs : u.1 ≤ u.2) (ht : v.1 ≤ v.2) : u = v := by
  obtain ⟨hu,hx⟩ := mem_filter.mp hu
  obtain ⟨hv,hy⟩ := mem_filter.mp hv
  simp only [mem_product,mem_range] at hu hv
  exact nonunit_collision (z:=u) (w:=v) (a:=0) (b:=u.1+v.1) ho ho hr hne hx hy
    (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))
    (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))

omit [Fact p.Prime] in
private theorem swap_hit {u : ℕ × ℕ} (hu : u ∈ pairHits L p r) : u.swap ∈ pairHits L p r := by
  obtain ⟨hm,he⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hm).symm,by
    rw [Prod.fst_swap,Prod.snd_swap,add_comm]
    exact he⟩

theorem pairHits_nonunit_le_two (ho : L ≤ orderOf (2 : ZMod p)) (_h₂ : IsUnit (2 : Square p))
    (hr : ¬IsUnit (r : Square p)) (hne : (r:Square p) ≠ 0) :
    (pairHits L p r).card ≤ 2 := by
  have hz : squareReduction p (r : Square p) = 0 := by
    by_contra h
    exact hr (square_unit_of_nonzero h)
  let P (u : ℕ × ℕ) := u.1 ≤ u.2
  have h₁ : ((pairHits L p r).filter P).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    obtain ⟨hj,ht⟩ := mem_filter.mp hj
    exact sorted_congruent ho hz hne hi hj hs ht
  have h₂' : ((pairHits L p r).filter fun i ↦ ¬P i).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    obtain ⟨hj,ht⟩ := mem_filter.mp hj
    exact Prod.swap_injective (sorted_congruent ho hz hne (swap_hit hi) (swap_hit hj)
      (le_of_not_ge hs) (le_of_not_ge ht))
  rw [← card_filter_add_card_filter_not P]
  exact Nat.add_le_add h₁ h₂'

end Erdos11
end

noncomputable section
namespace Erdos11
open PrimePlane Finset

variable {p L r : ℕ}

theorem pairHits_cube_order (hp : p.Prime) (ho : L ≤ orderOf (2 : ZMod p))
    (hr : ¬r ≡ 0 [MOD p^2]) : (pairHits L p r).card^3 ≤ 64000*L^2 := by
  let : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos L with rfl|hl
  · unfold pairHits
    simp
  have h₂ : IsUnit (2 : ZMod (p^2)) := by
    have hu : IsUnit (2 : ZMod p) := (orderOf_pos_iff.mp (hl.trans_le ho)).isUnit
    simpa only [Nat.cast_ofNat] using
      (unit_square_of_projection 2 p (by simpa only [Nat.cast_ofNat] using hu))
  by_cases hu : IsUnit (r : ZMod (p^2))
  · exact pairHits_cube_order_unit hp ho h₂ hu
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero] at hr
  have h := pairHits_nonunit_le_two ho h₂ hu hr
  exact (Nat.pow_le_pow_left h 3).trans ((show 2^3 ≤ 64000 by decide).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hl 2)))

variable {s a b : ℕ} {S : Finset (ℕ × ℕ)}

theorem shifted_nonunit_le_one (hp : p.Prime)
    (hd : 2*s ≤ orderOf (2 : ZMod p)) (hu : ¬IsUnit (r : Square p))
    (hr : (r : Square p) ≠ 0) (hS : S ⊆ Ico a (a+s) ×ˢ Ico b (b+s))
    (hh : ∀ z ∈ S, 2^z.1 + 2^z.2 ≡ r [MOD p^2]) : S.card ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : squareReduction p (r:Square p) = 0 := by
    by_contra h
    exact hu (square_unit_of_nonzero h)
  have hsum {z w : ℕ × ℕ} (hx : z ∈ S) (hy : w ∈ S) :
      z.1+w.2 ∈ Ico (a+b) (a+b+2*s) := by
    have x := mem_Ico.mp (mem_product.mp (hS hx)).1
    have y := mem_Ico.mp (mem_product.mp (hS hy)).2
    exact mem_Ico.mpr (by omega)
  apply card_le_one_iff.mpr
  intro z w hx hy
  exact nonunit_collision (z:=z) (w:=w) (show s ≤ orderOf (2:ZMod p) by omega)
    hd hz hr (hh z hx) (hh w hy) (mem_product.mp (hS hx)).1 (mem_product.mp (hS hy)).1
    (hsum hx hy) (hsum hy hx)

theorem pairHits_cube_shifted (hp : p.Prime) (ho : Odd p) (hs : 0 < s)
    (hd : 2*s ≤ orderOf (2 : ZMod p)) (hr : ¬r ≡ 0 [MOD p^2])
    (hS : S ⊆ Ico a (a+s) ×ˢ Ico b (b+s))
    (hh : ∀ z ∈ S, 2^z.1 + 2^z.2 ≡ r [MOD p^2]) :
    S.card^3 ≤ 16000*s^2 := by
  by_cases hu : IsUnit (r:Square p)
  · exact pairHits_cube_shifted_unit hp ho hs hd hu hS hh
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero] at hr
  have h := shifted_nonunit_le_one hp hd hu hr hS hh
  exact (Nat.pow_le_pow_left h 3).trans ((show 1^3 ≤ 16000 by decide).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hs _)))

theorem pairHits_cube_augmented {k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hk : L+s ≤ k*(2*s)) (hd : 2*s ≤ orderOf (2 : ZMod p))
    (hr : ¬r ≡ 0 [MOD p^2]) :
    (pairHits L p r).card^3 * s^4 ≤ 16000*(k*s)^6 := by
  have hh : ∀ z ∈ pairHits L p r, 2^z.1+2^z.2 ≡ r [MOD p^2] := fun _ h ↦ (mem_filter.mp h).2
  have hS {N : ℕ} (hN : L ≤ N) : pairHits L p r ⊆ Ico 0 (0+N) ×ˢ Ico 0 (0+N) := by
    intro z hz
    have hm := (mem_filter.mp hz).1
    simp only [mem_product,mem_range,mem_Ico] at hm ⊢
    omega
  by_cases hu : IsUnit (r:Square p)
  · exact pairHits_cube_augmented_unit hp ho hs hd hu hk (hS le_rfl) hh
  have hk' : L ≤ (2*k)*s := by
    rw [mul_assoc,mul_left_comm]
    omega
  obtain ⟨T,a,b,hT,ht,hm⟩ := tile_maximum (T:=pairHits L p r) id hs
    (fun _ hv ↦ hS hk' hv)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero] at hr
  have ht' := shifted_nonunit_le_one (a:=a) (b:=b) (S:=T) hp hd hu hr
    (fun _ hz ↦ ht _ hz) (fun _ hz ↦ hh _ (hT hz))
  have h := hm.trans (Nat.mul_le_mul_left _ ht')
  calc
    _ ≤ ((2*k)^2*1)^3 * s^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = 64*k^6*s^4 := by ring
    _ ≤ 16000*k^6*s^6 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      (Nat.pow_le_pow_right hs (by decide))
    _ = _ := by ring

theorem pairHits_cube_tiles {k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hL : L ≤ k*s) (hd : 2*s ≤ orderOf (2 : ZMod p))
    (hr : ¬r ≡ 0 [MOD p^2]) :
    (pairHits L p r).card^3 * s^4 ≤ 16000*(k*s)^6 := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have hL' : L = 0 := by simpa using hL
    simp [hL',pairHits]
  have h := Nat.le_mul_of_pos_left s hk
  apply pairHits_cube_augmented hp ho hs _ hd hr
  rw [mul_left_comm]
  omega

theorem pairHits_cube_periodic_long (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hL : 2*s ≤ L) (hd : 2*s ≤ orderOf (2 : ZMod p))
    (hr : ¬r ≡ 0 [MOD p^2]) :
    (pairHits L p r).card^3 * s^4 ≤ 16000*L^6 := by
  have hk : L+s ≤ L/s*(2*s) := by
    have h := Nat.lt_mul_div_succ L hs
    rw [Nat.mul_comm,Nat.add_mul,one_mul] at h
    have h' := Nat.mul_le_mul_right s ((Nat.le_div_iff_mul_le hs).mpr hL)
    rw [mul_left_comm]
    omega
  exact (pairHits_cube_augmented hp ho hs hk hd hr).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self L s) _))

theorem pairHits_cube_periodic (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hL : s ≤ L) (hd : 2*s ≤ orderOf (2 : ZMod p))
    (hr : ¬r ≡ 0 [MOD p^2]) :
    (pairHits L p r).card^3 * s^4 ≤ 64000*L^6 := by
  rcases le_total L (2*s) with h|h
  · calc
      _ ≤ 64000*L^2*L^4 := Nat.mul_le_mul (pairHits_cube_order hp (h.trans hd) hr)
        (Nat.pow_le_pow_left hL _)
      _ = 64000*L^6 := by ring
  exact (pairHits_cube_periodic_long hp ho hs h hd hr).trans
    (Nat.mul_le_mul_right _ (by decide))

theorem pairHits_cube_periodic_unit (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hL : s ≤ L) (hd : 2*s ≤ orderOf (2 : ZMod p))
    (hr : IsUnit (r:Square p)) :
    (pairHits L p r).card^3 * s^4 ≤ 64000*L^6 := by
  let : Fact p.Prime := ⟨hp⟩
  apply pairHits_cube_periodic hp ho hs hL hd
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_zero]
  intro he
  exact (hr.map (squareReduction p)).ne_zero (by rw [he,map_zero])

theorem pairHits_cube_periodic_of_not_dvd (hp : p.Prime) (ho : Odd p)
    (hs : 0 < s) (hL : s ≤ L) (hd : 2*s ≤ orderOf (2 : ZMod p)) (hr : ¬p ∣ r) :
    (pairHits L p r).card^3 * s^4 ≤ 64000*L^6 :=
  pairHits_cube_periodic hp ho hs hL hd fun he ↦
    hr ((modulus_dvd_square p).trans (Nat.modEq_zero_iff_dvd.mp he))

theorem shifted_zero_diagonal {p s C : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : 2 ∣ squareOrder p) (hs : C < s) :
    ∃ (a : ℕ) (S : Finset (ℕ × ℕ)), S ⊆ Ico a (a+s) ×ˢ Ico 0 s ∧
      (∀ z ∈ S, 2^z.1+2^z.2 ≡ 0 [MOD p^2]) ∧ C*s^2 < S.card^3 := by
  obtain ⟨k,hk⟩ := hd
  let S := (range s).image fun i ↦ (i+k,i)
  have hS : S.card = s :=
    (card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)).trans (card_range _)
  refine ⟨k,S,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [mem_range] at hi
    exact mem_product.mpr ⟨mem_Ico.mpr (by omega),mem_Ico.mpr (by omega)⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (pair_zero_iff_half_period hp ho).mpr ⟨k,hk,Nat.ModEq.refl _⟩
  · rw [hS,show s^3 = s*s^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right hs (pow_pos (by omega) _)

theorem shifted_zero_every_constant (C : ℕ) :
    ∃ (p s : ℕ), p.Prime ∧ Odd p ∧ 0 < s ∧ 2*s = orderOf (2:ZMod p) ∧
      ∃ (a : ℕ) (S : Finset (ℕ × ℕ)), S ⊆ Ico a (a+s) ×ˢ Ico 0 s ∧
        (∀ z ∈ S, 2^z.1+2^z.2 ≡ 0 [MOD p^2]) ∧ C*s^2 < S.card^3 := by
  have hs : C < 2^C := Nat.lt_two_pow_self
  have hpos : 0 < 2^(2^C) := Nat.two_pow_pos _
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show 2^(2^C)+1 ≠ 1 by omega)
  have ho := hp.odd_of_ne_two ((even_two.pow_of_ne_zero (by omega : 2^C ≠ 0)).add_one.ne_two_of_dvd_nat hd)
  let : Fact p.Prime := ⟨hp⟩
  have hm : (2:ZMod p)^(2^C) + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    rwa [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h
  have he : orderOf (2:ZMod p) = 2^(C+1) := by
    apply orderOf_eq_prime_pow
    · intro h
      rw [h,one_add_one_eq_two] at hm
      exact ((ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left).ne_zero
        (by simpa only [Nat.cast_ofNat] using hm)
    · rw [pow_succ,pow_mul,eq_neg_of_add_eq_zero_left hm,neg_one_sq]
  have hdiv : orderOf (squareReduction p 2) ∣ squareOrder p :=
    orderOf_map_dvd (squareReduction p).toMonoidHom 2
  rw [map_ofNat,he,pow_succ'] at hdiv
  refine ⟨p,2^C,hp,ho,by omega,by rw [he,pow_succ'],?_⟩
  exact shifted_zero_diagonal hp ho ((dvd_mul_right _ _).trans hdiv) hs

theorem pairHits_zero_window (hp : p.Prime) (ho : Odd p) (hr : r ≡ 0 [MOD p^2]) (L : ℕ) :
    (pairHits L p r).card * squareOrder p ≤ 4*L^2 := by
  let t := squareOrder p
  have ht : 0 < t := squareOrder_pos hp ho
  rcases (pairHits L p r).eq_empty_or_nonempty with h|⟨z,hz⟩
  · rw [h]
    simp
  obtain ⟨hm,he⟩ := mem_filter.mp hz
  obtain ⟨k,hk,he'⟩ := pair_zero_half_period hp ho (he.trans hr)
  simp only [mem_product,mem_range] at hm
  have htL : t ≤ 2*L := by
    change t = 2*k at hk
    by_contra! hh
    have := Nat.ModEq.eq_of_lt_of_lt he' (by omega) (by omega)
    omega
  let N := (L/t+1)*t
  have hN : L ≤ N := by
    unfold N
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ L ht).le
  have hN' : N ≤ 2*L := by
    unfold N
    rcases lt_or_ge L t with h|h
    · rwa [Nat.div_eq_of_lt h,zero_add,one_mul]
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self L t
    omega
  have hsub : pairHits L p r ⊆ pairHits N p 0 := by
    intro w hw
    obtain ⟨hm,he⟩ := mem_filter.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr ((mem_range.mp hx).trans_le hN),
       mem_range.mpr ((mem_range.mp hy).trans_le hN)⟩,he.trans hr⟩
  calc
    _ ≤ (pairHits N p 0).card * squareOrder p := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ = N^2 := by
      unfold pairHits
      rw [pair_zero_card hp ho (show squareOrder p ∣ N from dvd_mul_left _ _),ite_eq_left ⟨k,hk⟩]
    _ ≤ (2*L)^2 := Nat.pow_le_pow_left hN' _
    _ = _ := by ring

theorem pairHits_zero_ordinary (hp : p.Prime) (ho : Odd p) (hw : ¬Wieferich p)
    (hd : 2*s ≤ orderOf (2 : ZMod p)) (hr : r ≡ 0 [MOD p^2]) (L : ℕ) :
    (pairHits L p r).card * s^2 ≤ L^2 := by
  have hd' := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (prime_order_dvd hp ho)
  have ht : 4*s^2 ≤ squareOrder p := by
    calc
      _ = 2*s*(2*s) := by ring
      _ ≤ p*orderOf (2:ZMod p) := Nat.mul_le_mul (by omega) hd
      _ ≤ _ := Nat.le_of_dvd (squareOrder_pos hp ho) (ordinary_order_dvd hp ho hw)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [← mul_assoc,mul_comm 4 (pairHits L p r).card,mul_assoc]
  exact (Nat.mul_le_mul_left _ ht).trans (pairHits_zero_window hp ho hr L)

theorem pairHits_cube_ordinary (hp : p.Prime) (ho : Odd p) (hw : ¬Wieferich p)
    (hs : 0 < s) (hL : s ≤ L) (hd : 2*s ≤ orderOf (2 : ZMod p)) (r : ℕ) :
    (pairHits L p r).card^3 * s^4 ≤ 64000*L^6 := by
  by_cases hr : r ≡ 0 [MOD p^2]
  · have ht := pairHits_zero_ordinary hp ho hw hd hr L
    calc
      _ ≤ (pairHits L p r).card^3 * s^6 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hs (by decide))
      _ = ((pairHits L p r).card*s^2)^3 := by ring
      _ ≤ (L^2)^3 := Nat.pow_le_pow_left ht _
      _ = L^6 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  exact pairHits_cube_periodic hp ho hs hL hd hr

end Erdos11
end

noncomputable section
namespace Erdos11
open Finset

variable {p L r : ℕ}

theorem gridPowers_period (ht : 0 < squareOrder p) :
    gridPowers p (2*squareOrder p) = gridPowers p (squareOrder p) := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i % squareOrder p,mem_range.mpr (Nat.mod_lt i ht),pow_mod_orderOf _ _⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le (by omega)),rfl⟩

theorem wieferich_pairHits_cube (hw : Wieferich p) (hr : ¬r ≡ 0 [MOD p^2]) :
    (pairHits (squareOrder p) p r).card^3 ≤ 1000*(squareOrder p)^2 := by
  by_cases hh : (pairHits (squareOrder p) p r).Nonempty
  · obtain ⟨a,ha⟩ := hh
    have hu := (wieferich_hit_isUnit_or_zero hw (mem_filter.mp ha).2).resolve_right hr
    have ht := squareOrder_pos hw.1 hw.2.1
    have hle := (wieferich_prime_order_eq hw).symm.le
    have h₂ : IsUnit (2 : ZMod (p^2)) := by
      simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 (p^2)).mpr
        (hw.2.1.coprime_two_left.pow_right 2)
    have hb (x : ZMod (p^2)) (hx : x ∈ gridPowers p (squareOrder p)) : IsUnit x := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact h₂.pow i
    have hh := pairHits_le_gridIncidences hle r
    rw [gridPowers_period ht] at hh
    have hg := grid_estimate hw.1 _ _ _ (gridPowers_injective hle) (gridPowers_injective hle)
      hb ((h₂.pow (squareOrder p)).mul hu) le_rfl (by omega)
    rw [gridPowers_card hle] at hg
    have h := (Nat.pow_le_pow_left hh 3).trans hg
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 6)
    convert h using 1 <;> ring
  · rw [not_nonempty_iff_eq_empty.mp hh]
    simp

theorem pairValues_period_subset (hp : p.Prime) (ho : Odd p) (L r : ℕ) :
    pairValues L p r ⊆ pairValues (squareOrder p) p r := by
  have ht := squareOrder_pos hp ho
  intro x hx
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨(i % squareOrder p,j % squareOrder p),?_,pow_mod_orderOf _ _⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht),
    mem_range.mpr (Nat.mod_lt _ ht)⟩,?_⟩
  have h := (mem_filter.mp hij).2
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat,squareOrder,pow_mod_orderOf] at h ⊢
  exact h

theorem wieferich_pairHits_periodic_cube (hw : Wieferich p) (hd : squareOrder p ∣ L)
    (hr : ¬r ≡ 0 [MOD p^2]) :
    (pairHits L p r).card^3 * (squareOrder p)^4 ≤ 1000*L^6 := by
  have h₁ := pairHits_bound hw.1 hw.2.1 hd r
  have h₂ : (pairValues L p r).card ≤ (pairHits (squareOrder p) p r).card :=
    (card_le_card (pairValues_period_subset hw.1 hw.2.1 _ _)).trans card_image_le
  have h₃ := wieferich_pairHits_cube hw hr
  have ht := squareOrder_pos hw.1 hw.2.1
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
  calc
    _ = ((pairHits L p r).card * (squareOrder p)^2)^3 := by ring
    _ ≤ ((pairHits (squareOrder p) p r).card * L^2)^3 :=
      Nat.pow_le_pow_left (h₁.trans (Nat.mul_le_mul_right _ h₂)) _
    _ = (pairHits (squareOrder p) p r).card^3 * L^6 := by ring
    _ ≤ (1000*(squareOrder p)^2)*L^6 := Nat.mul_le_mul_right _ h₃
    _ = _ := by ring

end Erdos11
end

#print axioms Erdos11.square_incidence_bound
#print axioms Erdos11.shifted_zero_diagonal
#print axioms Erdos11.shifted_zero_every_constant
#print axioms Erdos11.pairHits_cube_shifted_unit
#print axioms Erdos11.shifted_nonunit_le_one
#print axioms Erdos11.pairHits_cube_shifted
#print axioms Erdos11.pairHits_cube_tiles
#print axioms Erdos11.pairHits_cube_periodic
#print axioms Erdos11.pairHits_cube_periodic_unit
#print axioms Erdos11.pairHits_cube_periodic_of_not_dvd
#print axioms Erdos11.pairHits_zero_window
#print axioms Erdos11.pairHits_zero_ordinary
#print axioms Erdos11.pairHits_cube_ordinary
#print axioms Erdos11.pairHits_cube_augmented_unit
#print axioms Erdos11.pairHits_cube_augmented
#print axioms Erdos11.pairHits_cube_periodic_long

#print axioms Erdos11.gridPowers_card
#print axioms Erdos11.gridPowers_injective
#print axioms Erdos11.gridPowers_period
#print axioms Erdos11.grid_estimate
#print axioms Erdos11.modulus_dvd_square
#print axioms Erdos11.pairHits_cube
#print axioms Erdos11.pairHits_cube_half_order
#print axioms Erdos11.pairHits_cube_of_gridEstimate
#print axioms Erdos11.pairHits_cube_order
#print axioms Erdos11.pairHits_cube_order_unit
#print axioms Erdos11.pairHits_le_gridIncidences
#print axioms Erdos11.pairHits_nonunit_le_two
#print axioms Erdos11.pairValues_period_subset
#print axioms Erdos11.rectangle_estimate
#print axioms Erdos11.square_unit_of_nonzero
#print axioms Erdos11.unit_of_short_hit
#print axioms Erdos11.unit_square_of_projection
#print axioms Erdos11.wieferich_pairHits_cube
#print axioms Erdos11.wieferich_pairHits_periodic_cube
#print axioms Erdos11.PrimePlane.balanced_number
#print axioms Erdos11.PrimePlane.contact_mass
#print axioms Erdos11.PrimePlane.factor_data
#print axioms Erdos11.PrimePlane.general_number
#print axioms Erdos11.PrimePlane.grid_count
#print axioms Erdos11.PrimePlane.liftPoint_res
#print axioms Erdos11.PrimePlane.scale_cost
#print axioms Erdos11.PrimePlane.scale_excess
#print axioms Erdos11.PrimePlane.square_incident
#print axioms Erdos11.PrimePlane.square_lines
#print axioms Erdos11.PrimePlane.square_points
#print axioms Erdos11.PrimePlane.surface_columns
#print axioms Erdos11.gridIncidences.eq_1
#print axioms Erdos11.rectangleGrid.eq_1
#print axioms Erdos11.PrimePlane.Config.balanced_bound
#print axioms Erdos11.PrimePlane.Config.general_bound
#print axioms Erdos11.PrimePlane.Config.incidence_bound
#print axioms Erdos11.PrimePlane.Config.inseparable_bound
#print axioms Erdos11.PrimePlane.Config.jet_contact
#print axioms Erdos11.PrimePlane.Config.per_line
#print axioms Erdos11.PrimePlane.Config.trivial_bound
#print axioms Erdos11.PrimePlane.FactorData.degree
#print axioms Erdos11.PrimePlane.FactorData.deriv
#print axioms Erdos11.PrimePlane.FactorData.envelope_size
#print axioms Erdos11.PrimePlane.FactorData.expand
#print axioms Erdos11.PrimePlane.FactorData.lifted
#print axioms Erdos11.PrimePlane.FactorData.mult
#print axioms Erdos11.PrimePlane.FactorData.pos
#print axioms Erdos11.PrimePlane.FactorData.prime
#print axioms Erdos11.PrimePlane.FactorData.short
#print axioms Erdos11.PrimePlane.FactorData.small
#print axioms Erdos11.PrimePlane.FactorData.weight
#print axioms Erdos11.PrimePlane.FactorData.width
#print axioms Erdos11.PrimePlane.FactorData.witness
#print axioms Erdos11.PrimePlane.liftPoint.eq_1
#print axioms Erdos11.PrimePlane.Config.r.eq_1
