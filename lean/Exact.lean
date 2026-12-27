module

public import Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact count of square-product collisions

All integers above two fixed shifts can be treated by a single finite calculation.
-/

@[expose] public section

namespace Erdos11

open Finset

private theorem scale_spec {d q e : ℕ} (hd : 0 < d) (hq : q = d.gcd 4)
    (he : e = d / q) : 0 < q ∧ 0 < e ∧ q*e = d ∧
    (q = 4 ∨ (q = 1 ∨ q = 2) ∧ e % 2 = 1) := by
  have hp : 0 < q := hq.symm ▸ Nat.gcd_pos_of_pos_right d (by decide : 0 < 4)
  have hq4 : q ∣ 4 := hq.symm ▸ Nat.gcd_dvd_right d 4
  have hdq : q*e = d := by rw [he, hq, Nat.mul_div_cancel' (Nat.gcd_dvd_left d 4)]
  have he' : e ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdq
    omega
  refine ⟨hp, by omega, hdq, ?_⟩
  have hsmall := Nat.le_of_dvd (by decide : 0 < 4) hq4
  have h3 : q ≠ 3 := fun h => (by decide : ¬ (3:ℕ) ∣ 4) (h ▸ hq4)
  by_cases hf : q = 4
  · exact Or.inl hf
  right
  have hor : q = 1 ∨ q = 2 := by omega
  refine ⟨hor, ?_⟩
  by_contra hh
  rcases hor with h|h
  · rw [h] at hdq
    have h2 : 2 ∣ q := by
      rw [hq]
      exact Nat.dvd_gcd (by omega) (by decide)
    omega
  · rw [h] at hdq
    have h4 : 4 ∣ q := by
      rw [hq]
      exact Nat.dvd_gcd (by omega) (by decide)
    omega

private theorem common_scale {d q u w : ℕ} (hs : q = 4 ∨ q = 1 ∨ q = 2)
    (hqd : q ∣ d) (hc : u % 4 = w % 4) (hp : u*w = d^2) :
    q ∣ u ∧ q ∣ w := by
  rcases hs with rfl|rfl|rfl
  · have hh : u*w % 8 = 0 := by
      obtain ⟨k,hk⟩ := hqd
      rw [hp, hk, mul_pow]
      omega
    rw [Nat.mul_mod] at hh
    have test : ∀ i j : Fin 8, i.val % 4 = j.val % 4 →
        i.val * j.val % 8 = 0 → i.val % 4 = 0 := by decide
    have h := test ⟨u%8, by omega⟩ ⟨w%8, by omega⟩ (by dsimp; omega) hh
    dsimp at h
    omega
  · simp
  · have hh : u*w % 2 = 0 := by
      obtain ⟨k,hk⟩ := hqd
      rw [hp, hk, mul_pow]
      omega
    rw [Nat.mul_mod] at hh
    by_cases h : u%2 = 1
    · rw [h, one_mul] at hh
      omega
    omega

private theorem odd_factors {a b e : ℕ} (he : e%2 = 1) (hab : a*b = e^2) :
    a % 4 = b % 4 ∧ (a+b) % 4 = 2 := by
  have ee : e^2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have h : e%4 = 1 ∨ e%4 = 3 := by omega
    rcases h with h|h <;> rw [h]
  rw [← hab, Nat.mul_mod] at ee
  have test : ∀ i j : Fin 4, i.val*j.val % 4 = 1 →
      i.val = j.val ∧ (i.val + j.val) % 4 = 2 := by decide
  have h := test ⟨a%4, by omega⟩ ⟨b%4, by omega⟩ ee
  dsimp at h
  omega

private theorem of_square {z d v q e : ℕ} (hd : 0 < d) (hq : q = d.gcd 4)
    (he : e = d/q) (hz : 0 < z) (hv : z*(z+d) = v^2) :
    ∃ a b, a < b ∧ a*b = e^2 ∧ 4*z+2*d = q*(a+b) := by
  obtain ⟨hp,_,hqe,hs⟩ := scale_spec hd hq he
  have hvp : 0 < v := by
    have h := Nat.mul_pos hz (show 0 < z+d by omega)
    rw [hv] at h
    exact Nat.pos_of_ne_zero (fun hn => by rw [hn] at h; simp at h)
  have hle : 2*v < 2*z+d := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_pos hd (n := 2)]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hle.le
  let w := 2*z+d+2*v
  have huw : u*w = d^2 := by
    dsimp [w]
    have h : u = 2*z+d-2*v := by omega
    rw [h, mul_comm, ← Nat.sq_sub_sq]
    have hh : (2*z+d)^2 = d^2+(2*v)^2 := by nlinarith
    rw [hh, Nat.add_sub_cancel]
  have hcong : u%4 = w%4 := by dsimp [w]; omega
  have hs' : q = 4 ∨ q = 1 ∨ q = 2 := hs.imp_right And.left
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := common_scale hs' (dvd_of_mul_right_eq e hqe) hcong huw
  refine ⟨a,b,Nat.lt_of_mul_lt_mul_left (a := q) ?_, ?_, ?_⟩
  · rw [← ha, ← hb]
    dsimp [w]
    omega
  · apply Nat.mul_left_cancel (Nat.pow_pos (n := 2) hp)
    rw [← mul_pow, hqe, ← huw, ha, hb]
    ring
  · rw [mul_add, ← ha, ← hb]
    dsimp [w]
    omega


private theorem pair_values {a b d q e : ℕ} (hd : 0 < d) (hq : q = d.gcd 4)
    (he : e = d/q) (hlt : a < b) (hab : a*b = e^2) :
    ∃ z v : ℕ, 0 < z ∧ z*(z+d) = v^2 ∧ 4*z+2*d = q*(a+b) ∧
      4*v+q*a = q*b := by
  obtain ⟨hp,_,hqe,hs⟩ := scale_spec hd hq he
  have hsum : 2*e < a+b := by
    by_contra! h
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hlt.le
    have hpos : 0 < r := by omega
    rw [hr] at hab h
    linarith only [Nat.pow_le_pow_left h 2, Nat.pow_pos hpos (n := 2), hab]
  have hgt : 2*d < q*(a+b) := by
    rw [← hqe]
    linarith only [Nat.mul_lt_mul_of_pos_left hsum hp]
  have hgt' : q*a < q*b := Nat.mul_lt_mul_of_pos_left hlt hp
  have hmods : q*(a+b) % 4 = 2*d % 4 ∧ q*b % 4 = q*a % 4 := by
    rcases hs with h|⟨h,hodd⟩
    · rw [h] at hqe ⊢
      omega
    · have ht := odd_factors hodd hab
      rcases h with h|h <;> rw [h] at hqe ⊢ <;> omega
  let z := (q*(a+b)-2*d)/4
  let v := (q*b-q*a)/4
  have hz : 4*z+2*d = q*(a+b) := by dsimp [z]; omega
  have hv : 4*v+q*a = q*b := by dsimp [v]; omega
  refine ⟨z,v,by omega,?_,hz,hv⟩
  have h1 : (4*z+2*d)^2 = 4*d^2 + (4*v)^2 := by
    rw [hz, ← hqe, mul_pow q, mul_pow q, ← hab]
    have hsq : (q*b)^2 = (4*v+q*a)^2 := by rw [hv]
    have hmix : q*b*(q*a) = (4*v+q*a)*(q*a) := by rw [hv]
    linarith only [hsq,hmix]
  linarith only [h1]

/-- A pair of unequal positive factors of a square, listed in increasing order. -/
def smallerPairs (e : ℕ) : Finset (ℕ × ℕ) :=
  (e^2).divisorsAntidiagonal.filter (fun p => p.1 < p.2)

/-- All inputs greater than the larger shift that give a square product. -/
def exactInputs (s t : ℕ) : Finset ℕ :=
  let d := t-s
  let q := d.gcd 4
  (smallerPairs (d/q)).image (fun p => (q*(p.1+p.2)-2*d)/4 + t)

private theorem mem_smaller {e a b : ℕ} (he : 0 < e) :
    (a,b) ∈ smallerPairs e ↔ a < b ∧ a*b = e^2 := by
  simp [smallerPairs, he.ne', and_comm]

theorem mem_exactInputs {N s t : ℕ} (hst : s < t) :
    N ∈ exactInputs s t ↔ t < N ∧ ∃ v : ℕ, (N-s)*(N-t) = v^2 := by
  let d := t-s
  let q := d.gcd 4
  let e := d/q
  have hd : 0 < d := Nat.sub_pos_of_lt hst
  have he : 0 < e := (scale_spec hd (q := q) rfl (e := e) rfl).2.1
  unfold exactInputs
  dsimp only
  rw [mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hp,hN⟩
    change (q*(a+b)-2*d)/4+t = N at hN
    obtain ⟨hlt,hab⟩ := (mem_smaller he).mp hp
    obtain ⟨z,v,hz,hv,hs,_⟩ := pair_values hd (q := q) rfl (e := e) rfl hlt hab
    refine ⟨by omega,v,?_⟩
    rw [show N-s = z+d by omega, show N-t = z by omega, mul_comm, hv]
  · rintro ⟨ht,v,hv⟩
    rw [mul_comm, show N-s = N-t+d by omega] at hv
    obtain ⟨a,b,hlt,hab,hs⟩ := of_square hd (q := q) rfl (e := e) rfl
      (Nat.sub_pos_of_lt ht) hv
    refine ⟨(a,b),(mem_smaller he).mpr ⟨hlt,hab⟩,?_⟩
    change (q*(a+b)-2*d)/4+t = N
    omega


private theorem pair_count {e : ℕ} (he : 0 < e) :
    2*(smallerPairs e).card+1 = (e^2).divisors.card := by
  let S := (e^2).divisorsAntidiagonal
  let A := smallerPairs e
  let B := A.image Prod.swap
  have hcard : S.card = (e^2).divisors.card := by
    have h : Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) := by
      rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (h : a = c)
      subst c
      have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hcd).1
      exact Prod.ext rfl (Nat.mul_left_cancel (Nat.pos_of_ne_zero ha) (h1.trans h2.symm))
    rw [← card_image_of_injOn h, Nat.image_fst_divisorsAntidiagonal]
  have hB : ∀ a b, (a,b) ∈ B ↔ b < a ∧ a*b = e^2 := by
    intro a b
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hp,hxy⟩ := mem_image.mp h
      change (y,x) = (a,b) at hxy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
      exact ⟨((mem_smaller he).mp hp).1, by rw [mul_comm]; exact ((mem_smaller he).mp hp).2⟩
    · rintro ⟨hlt,hp⟩
      exact mem_image.mpr ⟨(b,a),(mem_smaller he).mpr ⟨hlt,(mul_comm _ _).trans hp⟩,rfl⟩
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    exact (not_lt_of_ge ((mem_smaller he).mp ha).1.le) ((hB a b).mp hb).1
  have hee : (e,e) ∉ A ∪ B := by
    simp [A, mem_smaller he, hB]
  have hun : S = insert (e,e) (A ∪ B) := by
    ext ⟨a,b⟩
    simp only [S,Nat.mem_divisorsAntidiagonal, mem_insert, Prod.mk.injEq, mem_union, A,
      mem_smaller he, hB]
    constructor
    · rintro ⟨h,_⟩
      rcases lt_trichotomy a b with hlt|rfl|hlt
      · exact Or.inr (Or.inl ⟨hlt,h⟩)
      · rw [← pow_two] at h
        exact Or.inl ⟨(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h,
          (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h⟩
      · exact Or.inr (Or.inr ⟨hlt,h⟩)
    · intro h
      refine ⟨?_,pow_ne_zero _ he.ne'⟩
      rcases h with ⟨rfl,rfl⟩|⟨_,h⟩|⟨_,h⟩
      · rw [pow_two]
      · exact h
      · exact h
  have hsize : B.card = A.card := card_image_of_injOn
    (fun x _ y _ h => by simpa using congrArg Prod.swap h)
  rw [← hcard, hun, card_insert_of_notMem hee, card_union_of_disjoint hdis,
    hsize, two_mul]


/-- Twice the number of possible inputs, plus the diagonal pair, is exactly
the number of divisors of the square of the reduced gap. -/
theorem card_exactInputs {s t : ℕ} (hst : s < t) :
    2*(exactInputs s t).card+1 = (( (t-s)/(t-s).gcd 4 )^2).divisors.card := by
  let d := t-s
  let q := d.gcd 4
  let e := d/q
  have hd : 0 < d := Nat.sub_pos_of_lt hst
  obtain ⟨hp,he,_,_⟩ := scale_spec hd (q := q) rfl (e := e) rfl
  change _ = (e^2).divisors.card
  rw [← pair_count he]
  unfold exactInputs
  dsimp only
  congr 2
  apply card_image_of_injOn
  rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy h
  change (q*(a+b)-2*d)/4+t = (q*(x+y)-2*d)/4+t at h
  obtain ⟨h₁,h₂⟩ := (mem_smaller he).mp hab
  obtain ⟨h₃,h₄⟩ := (mem_smaller he).mp hxy
  obtain ⟨z,v,_,hv,hz,hv'⟩ := pair_values hd (q := q) rfl (e := e) rfl h₁ h₂
  obtain ⟨w,u,_,hu,hw,hu'⟩ := pair_values hd (q := q) rfl (e := e) rfl h₃ h₄
  have hzw : z = w := by omega
  subst w
  have hvu : v = u := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (hv.symm.trans hu)
  subst u
  rw [mul_add] at hz hw
  exact Prod.ext (Nat.mul_left_cancel hp (show q*a = q*x by omega))
    (Nat.mul_left_cancel hp (show q*b = q*y by omega))

end Erdos11

#print axioms Erdos11.mem_exactInputs
#print axioms Erdos11.card_exactInputs
