module

public import Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd exponent sums and prime powers with exponent zero included

Reduction modulo three fixes the sign of the relatively small representatives
used in comparing two normalized roots at odd gaps.
-/

@[expose] public section

namespace Erdos11

/-- A collision allowing the smaller exponent to be zero. -/
def BinaryPair (N a b v : ℕ) : Prop :=
  a < b ∧ 2^b < N ∧ (N-2^a)*(N-2^b) = v^2

namespace ZeroRoots

private theorem bounds {N a b v : ℕ} (h : BinaryPair N a b v) :
    v < N ∧ N-v < 2^b ∧
      2*N*(N-v)+2^a*2^b = N*(2^a+2^b)+(N-v)^2 ∧
      (N+v)*(N-v)+2^a*2^b = N*(2^a+2^b) := by
  obtain ⟨hab,ht,h⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have hx : (N-2^b)^2 < v^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hy : v^2 < (N-2^a)^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hx' : N-2^b < v := by
    by_contra! he
    exact (not_le_of_gt hx) (Nat.pow_le_pow_left he 2)
  have hy' : v < N-2^a := by
    by_contra! he
    exact (not_le_of_gt hy) (Nat.pow_le_pow_left he 2)
  have hv : v < N := hy'.trans_le (Nat.sub_le _ _)
  have hs : N = N-2^a+2^a := by omega
  have ht' : N = N-2^b+2^b := by omega
  have hv' : N = N-v+v := by omega
  have hmain : N^2+2^a*2^b = N*(2^a+2^b)+v^2 := by
    calc
      _ = (N-2^a+2^a)*(N-2^b+2^b)+2^a*2^b := by rw [← hs, ← ht', pow_two]
      _ = (N-2^b+2^b)*2^a+(N-2^a+2^a)*2^b+v^2 := by linarith only [h]
      _ = _ := by rw [← hs, ← ht', mul_add]
  have hm : 2*N*(N-v)+2^a*2^b = N*(2^a+2^b)+(N-v)^2 := by
    linarith only [hmain, congrArg (fun x : ℕ => x^2) hv',
      congrArg (fun x => 2*x*(N-v)) hv']
  exact ⟨hv,by omega,hm,by linarith only [hm, congrArg (fun x => x*(N-v)) hv']⟩

private theorem mod_three {N a b v : ℕ} (h : BinaryPair N a b v)
    (ho : Odd (a+b)) : ¬3 ∣ N ∧ 3 ∣ v := by
  obtain ⟨hab,hb,h⟩ := h
  have ha := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab).trans hb
  have h2 : (2 : ZMod 3)^2 = 1 := by decide
  have hc : (2 : ZMod 3)^a * 2^b = -1 := by
    obtain ⟨k,hk⟩ := ho
    rw [← pow_add,hk,pow_succ,pow_mul,h2,one_pow,one_mul]
    decide
  have hq : ((2 : ZMod 3)^a)^2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,h2,one_pow]
  have hb' : (2 : ZMod 3)^b = -(2^a : ZMod 3) := by
    calc
      _ = ((2 : ZMod 3)^a)^2 * 2^b := by rw [hq,one_mul]
      _ = _ := by rw [pow_two,mul_assoc,hc,mul_neg_one]
  have hv : (v : ZMod 3)^2 = (N : ZMod 3)^2-1 := by
    rw [← Nat.cast_pow,← h,Nat.cast_mul,Nat.cast_sub ha.le,Nat.cast_sub hb.le,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,hb',sub_neg_eq_add,mul_comm,← sq_sub_sq,hq]
  have test : ∀ x y : ZMod 3, y^2 = x^2-1 → x ≠ 0 ∧ y = 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  exact test _ _ hv

private theorem zero_even {N b v : ℕ} (hN : Odd N) (h : BinaryPair N 0 b v) :
    2 ∣ v ∧ Odd (N-v) := by
  have hv := (bounds h).1
  have hs : 2 ∣ N-2^0 := by rw [Nat.odd_iff] at hN; rw [pow_zero]; omega
  have hd : 2 ∣ v := Nat.prime_two.dvd_of_dvd_pow
    (h.2.2 ▸ dvd_mul_of_dvd_left hs (N-2^b) : 2 ∣ v^2)
  rw [Nat.odd_iff] at hN ⊢
  omega

private theorem lift_sign {N M x v : ℕ} (hv : v < N) (hv3 : 3 ∣ v)
    (hm : M.Coprime N) (hx : x < M*N) (hx3 : ¬3 ∣ x) (hd : M ∣ x)
    (hr : SameSignClass N (M*v) x) : x = M*(N-v) := by
  obtain ⟨u,rfl⟩ := hd
  have hu := Nat.lt_of_mul_lt_mul_left hx
  have hu' := (ZMod.isUnit_iff_coprime _ _).mpr hm
  unfold SameSignClass at hr
  rw [Nat.cast_mul, Nat.cast_mul] at hr
  rcases hr with h|h
  · have he := ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (hu'.mul_right_inj.mp h)).eq_of_lt_of_lt hv hu
    exact False.elim (hx3 (dvd_mul_of_dvd_right (he ▸ hv3) _))
  rw [← mul_neg] at h
  have hsum : N ∣ v+u := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hu'.mul_right_inj.mp h,neg_add_cancel]
  have hp : u ≠ 0 := fun h => hx3 (by rw [h,mul_zero]; exact dvd_zero _)
  have he := Nat.eq_of_dvd_of_lt_two_mul (show v+u ≠ 0 by omega) hsum (by omega)
  rw [show N-v = u by omega]

private theorem cannot_three {N v h : ℕ} (hN : ¬3 ∣ N) (hv : 3 ∣ v) (hl : v < N) :
    ¬ 3 ∣ 2^h*(N-v) := by
  apply Nat.prime_three.not_dvd_mul
  · exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  · rwa [Nat.dvd_sub_iff_left hl.le hv]

private theorem below {N a b c d v y h : ℕ} (h₁ : BinaryPair N a b v)
    (h₂ : BinaryPair N c d y) (ho : Odd (a+b)) (ho' : Odd (c+d))
    (hr : SameSignClass N (2^h*v) y) (hle : h+b ≤ d) : 2^h*(N-v) = N-y := by
  obtain ⟨hv,hv',_⟩ := bounds h₁
  have hy := (bounds h₂).1
  have hlt : 2^h*(N-v) < 1*N := by
    rw [one_mul]
    have hm : (2:ℕ)^h*2^b ≤ 2^d := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hle
    exact (Nat.mul_lt_mul_of_pos_left hv' (Nat.two_pow_pos h)).trans_le
      (hm.trans h₂.2.1.le)
  have hh : SameSignClass N (1*y) (2^h*(N-v)) := by
    unfold SameSignClass at hr ⊢
    rw [one_mul,Nat.cast_mul,Nat.cast_sub hv.le,ZMod.natCast_self,zero_sub,mul_neg]
    rw [Nat.cast_mul] at hr
    rcases hr with hr|hr
    · exact Or.inr (by rw [hr,neg_neg])
    · exact Or.inl (by rw [hr,neg_neg])
  obtain ⟨hn,hv3⟩ := mod_three h₁ ho
  simpa using lift_sign hy (mod_three h₂ ho').2 (Nat.coprime_one_left _) hlt
    (cannot_three hn hv3 hv) (one_dvd _) hh

private theorem positive_odd {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
    2 ∣ N-v ∧ 2 ∣ N+v ∧ Odd v := by
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have hs2 : 2 ∣ (2:ℕ)^a := dvd_pow_self _ ha.ne'
  have ht2 : 2 ∣ (2:ℕ)^b := dvd_pow_self _ (by omega)
  have ho : Odd v := by
    have ho : Odd ((N-2^a)*(N-2^b)) :=
      Odd.mul (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hN; omega))
        (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hN; omega))
    rw [hv,pow_two] at ho
    exact Nat.Odd.of_mul_left ho
  rw [Nat.odd_iff] at hN ho ⊢
  omega

private theorem positive_val {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
    2^a ∣ (N+v)*(N-v) ∧ ¬ 2^a ∣ N-v := by
  have hev := positive_odd hN h
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hid := (bounds (show BinaryPair N a b v from ⟨hab,hb,hv⟩)).2.2.2
  rw [mul_add] at hid
  have hd : 2^(a+1) ∣ N*2^b := dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow _ (by omega : a+1 ≤ b)) _
  have he : 2^(a+1) ∣ (2:ℕ)^a * 2^b := dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow _ (by omega : a+1 ≤ b)) _
  have hf : 2^a ∣ (2:ℕ)^(a+1) := Nat.pow_dvd_pow _ (by omega)
  constructor
  · have hh : 2^a ∣ (N+v)*(N-v)+2^a*2^b := by
      rw [hid]
      exact dvd_add (dvd_mul_left _ _) (dvd_trans hf hd)
    exact (Nat.dvd_add_iff_left (dvd_trans hf he)).mpr hh
  intro hh
  have hh' : 2^(a+1) ∣ (N+v)*(N-v) := by
    rw [pow_succ']
    exact mul_dvd_mul hev.2.1 hh
  have hl := dvd_add hh' he
  rw [hid] at hl
  have hh'' := (Nat.dvd_add_iff_left hd).mpr hl
  rw [pow_succ, mul_comm N, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at hh''
  rw [Nat.odd_iff] at hN
  omega

private theorem positive_split {N v r : ℕ} (hN : Odd N) (hv : Odd v) (hlt : v < N)
    (hd : 2^(r+1) ∣ (N+v)*(N-v)) : 2^r ∣ N+v ∨ 2^r ∣ N-v := by
  rw [pow_succ'] at hd
  rw [Nat.odd_iff] at hN hv
  have h : (∃ u, N+v = 2*u ∧ Odd u) ∨ ∃ u, N-v = 2*u ∧ Odd u := by
    by_cases he : (N+v)/2 % 2 = 1
    · exact Or.inl ⟨(N+v)/2, by omega, Nat.odd_iff.mpr he⟩
    · exact Or.inr ⟨(N-v)/2, by omega, Nat.odd_iff.mpr (by omega)⟩
  rcases h with ⟨u,he,ho⟩|⟨u,he,ho⟩
  · rw [he, mul_assoc] at hd
    exact Or.inr (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))
  · rw [he, mul_comm (N+v), mul_assoc] at hd
    exact Or.inl (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))


private theorem rigidity {N W M B : ℕ} (hN : 0 < N) (hm : 1 < M) (hb : 1 < B)
    (h₀ : 2*N*W+2*B = N*(1+2*B)+W^2)
    (h₁ : 2*N*(M*W)+(2*M)*(M*B) = N*(2*M+M*B)+(M*W)^2) :
    M = B ∧ N = B^2+1 := by
  have he : M*(2*W)+(2+B) = 2*W+M*(1+2*B) := by
    apply Nat.mul_left_cancel (Nat.mul_pos hN (show 0 < M by omega))
    linarith only [h₁,congrArg (fun x => M^2*x) h₀]
  have hlt : 1+2*B ≤ 2*W := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (M-1) h.le
    rw [Nat.sub_mul,Nat.sub_mul] at hh
    have hL := Nat.mul_le_mul_right (2*W) hm.le
    have hR := Nat.mul_le_mul_right (1+2*B) hm.le
    omega
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hlt
  have hB : M*D+1 = B+D := by
    rw [hD,mul_add] at he
    omega
  have hND : N*D+2*B = W^2 := by
    linarith only [h₀,congrArg (fun x => N*x) hD]
  have hd : D = 1 := by
    have hB' : (B : ZMod D) = 1 := by
      have h := congrArg (fun x : ℕ => (x : ZMod D)) hB
      simpa using h.symm
    have hw : (2 : ZMod D)*W = 3 := by
      have h := congrArg (fun x : ℕ => (x : ZMod D)) hD
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self,
        hB',add_zero,mul_one] at h
      rw [h]
      ring
    have hw' : (W : ZMod D)^2 = 2 := by
      have h := congrArg (fun x : ℕ => (x : ZMod D)) hND
      simpa [hB'] using h.symm
    have hz : (1 : ZMod D) = 0 := by
      calc
        _ = (3 : ZMod D)^2 - 4*2 := by ring
        _ = _ := by rw [← hw,mul_pow,hw']; ring
    apply Nat.eq_one_of_dvd_one
    rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_one]
  rw [hd,mul_one] at hB hND
  rw [hd] at hD
  have hw : W = B+1 := by omega
  rw [hw] at hND
  exact ⟨by omega,by linarith⟩

private theorem backward {N a b d v y h : ℕ} (hN : Odd N) (h₁ : BinaryPair N a b v)
    (h₂ : BinaryPair N 0 d y) (ho : Odd (a+b)) (ho' : Odd (0+d))
    (hs : 0+d = a+b+2*h) (hr : SameSignClass N (2^h*v) y) : a = 0 ∧ b = d := by
  have he := below h₁ h₂ ho ho' hr (by omega)
  have ht := (zero_even hN h₂).2
  rw [Nat.odd_iff] at ht
  have hh : h = 0 := by
    by_contra h'
    have hd : 2 ∣ 2^h*(N-v) := dvd_mul_of_dvd_left (dvd_pow_self _ h') _
    omega
  rw [hh,pow_zero,one_mul] at he
  by_cases ha : a = 0
  · omega
  have hd := (positive_odd hN (show PowerPair N a b v from ⟨by omega,h₁⟩)).1
  omega

private theorem mixed {N b c d v y h : ℕ} (hN : Odd N) (h₁ : BinaryPair N 0 b v)
    (h₂ : BinaryPair N c d y) (hc : 0 < c)
    (ho : Odd (0+b)) (ho' : Odd (c+d)) (hs : c+d = 0+b+2*h)
    (hr : SameSignClass N (2^h*v) y) :
    2 ≤ h ∧ N = 2^(2*h)+1 ∧ b = h+1 ∧ c = h+1 ∧ d = 2*h := by
  have hp : PowerPair N c d y := ⟨hc,h₂⟩
  have hm : 0 < h := by
    by_contra! h'
    rw [show h=0 by omega,pow_zero,one_mul] at hr
    have hr' : SameSignClass N (2^0*y) v := by
      rw [pow_zero,one_mul]
      rcases hr with hr|hr
      · exact Or.inl hr.symm
      · exact Or.inr (by rw [hr,neg_neg])
    have ha := (backward hN h₂ h₁ ho' ho (by omega) hr').1
    omega
  have hgt : h < c := by
    by_contra! h'
    have he := below h₁ h₂ ho ho' hr (by omega)
    apply (positive_val hN hp).2
    rw [← he]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ h') _
  have hci : c-1+1 = c := by omega
  obtain ⟨hv,_,hv0,_⟩ := bounds h₁
  obtain ⟨hy,_,hy0,hy1⟩ := bounds h₂
  obtain ⟨hn,hy3⟩ := mod_three h₂ ho'
  have hv3 := (mod_three h₁ ho).2
  have hsplit := positive_split hN (positive_odd hN hp).2.2 hy
    (r := c-1) (by rw [hci]; exact (positive_val hN hp).1)
  have hU : ∃ U, U < 2*N ∧ 2^(c-1) ∣ U ∧ ¬3 ∣ U ∧ SameSignClass N (2^h*v) U ∧
      2*N*U+2^c*2^d = N*(2^c+2^d)+U^2 := by
    rcases hsplit with h|h
    · refine ⟨N+y,by omega,h,?_,?_,?_⟩
      · exact fun ht => hn ((Nat.dvd_add_iff_left hy3).mpr ht)
      · unfold SameSignClass at hr ⊢
        rwa [Nat.cast_add,ZMod.natCast_self,zero_add]
      · have he : (N+y)+(N-y) = 2*N := by omega
        linarith only [hy1,congrArg (fun x => (N+y)*x) he]
    · refine ⟨N-y,by omega,h,?_,?_,hy0⟩
      · rwa [Nat.dvd_sub_iff_left hy.le hy3]
      · unfold SameSignClass at hr ⊢
        rw [Nat.cast_sub hy.le,ZMod.natCast_self,zero_sub,neg_neg]
        exact Or.symm hr
  obtain ⟨U,hU,hdiv,hu3,hur,hu⟩ := hU
  have ht : 1 < 2^h := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hm
  have hlt := hU.trans_le (Nat.mul_le_mul_right N ht)
  have he := lift_sign hv hv3 ((Nat.coprime_two_left.mpr hN).pow_left h) hlt hu3
    (dvd_trans (Nat.pow_dvd_pow _ (by omega : h ≤ c-1)) hdiv) hur
  have hac : c = h+1 := by
    by_contra hn'
    have hd := dvd_trans (Nat.pow_dvd_pow _ (show h+1 ≤ c-1 by omega)) hdiv
    rw [he,pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at hd
    have hOdd := (zero_even hN h₁).2
    rw [Nat.odd_iff] at hOdd
    omega
  have hcd := h₂.1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show h ≤ d by omega)
  have hkb : b = k+1 := by omega
  have hk' : 1 < 2^k := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show 0 < k by omega)
  rw [he,hac,hk,pow_succ',pow_add] at hu
  rw [pow_zero,one_mul,hkb,pow_succ'] at hv0
  obtain ⟨hk2,hn'⟩ := rigidity (show 0 < N by omega) ht hk' hv0 hu
  have hkh := (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp hk2
  rw [← pow_mul, show k*2=2*h by omega] at hn'
  exact ⟨by omega,hn',by omega,hac,by omega⟩

end ZeroRoots

open ZeroRoots

/-- At odd exponent sum, including zero only introduces the specified family. -/
theorem normalized_odd_binary_pairs {N a b c d v y h : ℕ} (hN : Odd N)
    (h₁ : BinaryPair N a b v) (h₂ : BinaryPair N c d y) (ho : Odd (a+b))
    (hs : c+d=a+b+2*h) (hr : SameSignClass N (2^h*v) y) :
    (a = c ∧ b = d) ∨
    (2 ≤ h ∧ N = 2^(2*h)+1 ∧ a=0 ∧ b=h+1 ∧ c=h+1 ∧ d=2*h) := by
  have ho' : Odd (c+d) := by rw [Nat.odd_iff] at ho ⊢; omega
  by_cases hc : c = 0
  · subst c
    exact Or.inl (backward hN h₁ h₂ ho ho' hs hr)
  by_cases ha : a = 0
  · subst a
    obtain ⟨hle,he,hb,hc',hd⟩ := mixed hN h₁ h₂ (by omega) ho ho' hs hr
    exact Or.inr ⟨hle,he,rfl,hb,hc',hd⟩
  obtain ⟨he,hf,_⟩ := normalized_pairs_injective hN
    (show PowerPair N a b v from ⟨by omega,h₁⟩)
    (show PowerPair N c d y from ⟨by omega,h₂⟩) hs hr
  exact Or.inl ⟨he,hf⟩

namespace ZeroRoots

private theorem binary_square_mod {N a b v : ℕ} (h : BinaryPair N a b v) :
    (v : ZMod N)^2 = 2^(a+b) := by
  obtain ⟨hab,hb,he⟩ := h
  have ha := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab).trans hb
  rw [← Nat.cast_pow, ← he, Nat.cast_mul, Nat.cast_sub ha.le, Nat.cast_sub hb.le,
    ZMod.natCast_self, zero_sub, zero_sub, neg_mul_neg, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]

private theorem pp_sign_aux {p m x y : ℕ} (hp : p.Prime) (ho : Odd p) (hxy : y ≤ x)
    (hx : ¬ p ∣ x) (he : (x : ZMod (p^m))^2 = (y : ZMod (p^m))^2) :
    SameSignClass (p^m) x y := by
  have hd : p^m ∣ (x-y)*(x+y) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hxy, Nat.cast_add,
      mul_comm, ← sq_sub_sq, he, sub_self]
  by_cases h : p ∣ x+y
  · have h' : ¬ p ∣ x-y := by
      intro h'
      have h2 := dvd_add h h'
      rw [show x+y+(x-y) = 2*x by omega] at h2
      exact hp.not_dvd_mul (hp.coprime_iff_not_dvd.mp (Nat.coprime_two_right.mpr ho)) hx h2
    have hs := (hp.coprime_pow_of_not_dvd h').symm.dvd_of_dvd_mul_left hd
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add] at hs
    exact Or.inr (eq_neg_of_add_eq_zero_left hs)
  have hs := (hp.coprime_pow_of_not_dvd h).symm.dvd_of_dvd_mul_right hd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hxy] at hs
  exact Or.inl (sub_eq_zero.mp hs)

private theorem pp_sign {p m x y e : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (hx : (x : ZMod (p^m))^2 = 2^e) (hy : (y : ZMod (p^m))^2 = 2^e) :
    SameSignClass (p^m) x y := by
  have aux : ∀ z : ℕ, (z : ZMod (p^m))^2 = 2^e → ¬ p ∣ z := by
    intro z hz hd
    rw [← Nat.cast_ofNat (R := ZMod (p^m)) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow] at hz
    have h := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz).of_dvd (dvd_pow_self p hm.ne')
    have h2 : p ∣ (2:ℕ)^e := by
      rw [Nat.dvd_iff_mod_eq_zero, ← h]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow hd (by decide : 2 ≠ 0))
    exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_two_right.mpr ho).pow_right e) h2
  rcases le_total y x with h|h
  · exact pp_sign_aux hp ho h (aux x hx) (hx.trans hy.symm)
  rcases pp_sign_aux hp ho h (aux y hy) (hy.trans hx.symm) with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

private theorem pp_even {p m a b v : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h : BinaryPair (p^m) a b v) (he : ¬Odd (a+b)) :
    a=0 ∧ p^m = 2^b+1 := by
  have ha : a=0 := by
    by_contra hn
    exact he (prime_power_pair_odd hp ho hm (show PowerPair (p^m) a b v from ⟨by omega,h⟩))
  subst a
  refine ⟨rfl,?_⟩
  rw [Nat.odd_iff] at he
  let k := b/2
  have hb := h.1
  have hk : b=2*k := by dsimp [k]; omega
  have hh : ((↑(2^k : ℕ) : ZMod (p^m)))^2 = 2^(0+b) := by
    rw [zero_add,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,show k*2=b by omega]
  have hr := pp_sign hp ho hm (binary_square_mod h) hh
  have hlt := (bounds h).1
  have hlt' := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
    (show k < b by omega)).trans h.2.1
  have hv : v=2^k := by
    rcases hr with hr|hr
    · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hr).eq_of_lt_of_lt hlt hlt'
    have hsum : p^m ∣ v+2^k := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hr,neg_add_cancel]
    have hpos := Nat.two_pow_pos k
    have hf := Nat.eq_of_dvd_of_lt_two_mul (show v+2^k ≠ 0 by omega) hsum (by omega)
    have hd : 2 ∣ (2:ℕ)^k := dvd_pow_self 2 (by omega)
    have hd' := (zero_even ho.pow h).1
    have hO : Odd (p^m) := ho.pow
    rw [Nat.odd_iff] at hO
    omega
  obtain ⟨_,hn,hv'⟩ := h
  rw [pow_zero,hv,← pow_mul,show k*2=b by omega] at hv'
  have hle := Nat.mul_le_mul_left (p^m-1) (show 1 ≤ p^m-2^b by omega)
  rw [mul_one,hv'] at hle
  omega

private theorem pp_ordered_odd {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) a b v) (h₂ : BinaryPair (p^m) c d y)
    (h₃ : Odd (a+b)) (h₄ : Odd (c+d)) (hle : a+b ≤ c+d) :
    (a=c ∧ b=d) ∨ (0<c ∧ ∃ r, 2 ≤ r ∧ p^m=2^(2*r)+1) := by
  let j := (c+d-(a+b))/2
  have hs : c+d = a+b+2*j := by
    rw [Nat.odd_iff] at h₃ h₄
    dsimp [j]
    omega
  have he : (((2^j*v : ℕ) : ZMod (p^m)))^2 = 2^(c+d) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,binary_square_mod h₁,
      ← pow_mul,← pow_add,show j*2+(a+b)=c+d by omega]
  rcases normalized_odd_binary_pairs ho.pow h₁ h₂ h₃ hs
      (pp_sign hp ho hm he (binary_square_mod h₂)) with h|⟨hj,hn,_,_,hc,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega,j,hj,hn⟩

private theorem five {N a b v : ℕ} (hN : N=5) (h : BinaryPair N a b v) :
    a=0 ∧ b=2 := by
  subst N
  obtain ⟨hab,hb,hv⟩ := h
  have hb3 : b<3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (hb.trans (by decide))
  have H : (a=0 ∧ b=2) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) := by omega
  rcases H with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · have he : v^2=12 := hv.symm
    rcases lt_or_ge v 4 with hl|hl
    · have := Nat.pow_le_pow_left (show v ≤ 3 by omega) 2
      omega
    · have := Nat.pow_le_pow_left hl 2
      omega
  · have he : v^2=3 := hv.symm
    rcases lt_or_ge v 2 with hl|hl
    · have := Nat.pow_le_pow_left (show v ≤ 1 by omega) 2
      omega
    · have := Nat.pow_le_pow_left hl 2
      omega

private theorem even_exception {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) a b v) (h₂ : BinaryPair (p^m) c d y)
    (h₃ : ¬Odd (a+b)) (hne : ¬(a=c ∧ b=d)) :
    ∃ r, 2 ≤ r ∧ p^m=2^(2*r)+1 := by
  obtain ⟨rfl,hn⟩ := pp_even hp ho hm h₁ h₃
  have hab := h₁.1
  rw [Nat.odd_iff] at h₃
  have hb : b ≠ 2 := by
    intro he
    rw [he] at hn
    have hc := five hn h₂
    omega
  exact ⟨b/2,by omega,by rw [← show b=2*(b/2) by omega]; exact hn⟩

end ZeroRoots

/-- At an odd prime power two distinct binary pairs force the exceptional family,
even when the exponent zero is allowed. -/
theorem prime_power_binary_pairs {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) a b v) (h₂ : BinaryPair (p^m) c d y) :
    (a=c ∧ b=d) ∨ ∃ r, 2 ≤ r ∧ p^m=2^(2*r)+1 := by
  by_cases he : a=c ∧ b=d
  · exact Or.inl he
  right
  by_cases h₃ : Odd (a+b)
  · by_cases h₄ : Odd (c+d)
    · rcases le_total (a+b) (c+d) with hl|hl
      · exact ((pp_ordered_odd hp ho hm h₁ h₂ h₃ h₄ hl).resolve_left he).2
      · exact ((pp_ordered_odd hp ho hm h₂ h₁ h₄ h₃ hl).resolve_left (by omega)).2
    · exact even_exception hp ho hm h₂ h₁ h₄ (by omega)
  · exact even_exception hp ho hm h₁ h₂ h₃ he

namespace ZeroRoots

private theorem squares_pair {N a b u w : ℕ} (hab : a < b) (hw : 0 < w)
    (ha : N=u^2+2^a) (hb : N=w^2+2^b) : BinaryPair N a b (u*w) := by
  have hp := Nat.pow_pos (n := 2) hw
  exact ⟨hab,by omega,by rw [show N-2^a = u^2 by omega,show N-2^b = w^2 by omega,mul_pow]⟩

private theorem odd_zero_unique {p m b d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) 0 b v) (h₂ : BinaryPair (p^m) 0 d y)
    (h₃ : Odd (0+b)) (h₄ : Odd (0+d)) : b=d := by
  rcases le_total (0+b) (0+d) with hl|hl
  · exact ((pp_ordered_odd hp ho hm h₁ h₂ h₃ h₄ hl).resolve_right
      (fun h => Nat.lt_irrefl _ h.1)).2
  · exact ((pp_ordered_odd hp ho hm h₂ h₁ h₄ h₃ hl).resolve_right
      (fun h => Nat.lt_irrefl _ h.1)).2.symm

end ZeroRoots

/-- The complete list of binary pairs at every exceptional odd prime power. -/
theorem prime_power_binary_family {p m r a b : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (hr : 2 ≤ r) (hn : p^m=2^(2*r)+1) :
    (∃ v, BinaryPair (p^m) a b v) ↔
      (a=0 ∧ b=r+1) ∨ (a=0 ∧ b=2*r) ∨ (a=r+1 ∧ b=2*r) := by
  obtain ⟨_,h₁,h₂,ha,hb,hc⟩ := equal_multiplier_family r hr
  have hpow := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show 0 < r by omega)
  have hpos : 0 < 2^r-1 := by omega
  have hX := squares_pair h₁ hpos (hn.trans ha) (hn.trans hb)
  have hY := squares_pair (h₁.trans h₂) (by decide : 0 < 1) (hn.trans ha) (hn.trans hc)
  have hZ := squares_pair h₂ (by decide : 0 < 1) (hn.trans hb) (hn.trans hc)
  have hP : PowerPair (p^m) (r+1) (2*r) ((2^r-1)*1) := ⟨h₁,hZ⟩
  constructor
  · rintro ⟨v,h⟩
    by_cases hzero : a=0
    · subst a
      by_cases hodd : Odd (0+b)
      · have hodd' := prime_power_pair_odd hp ho hm hP
        have hodd'' : Odd (0+(r+1)) := by rw [Nat.odd_iff] at hodd' ⊢; omega
        exact Or.inl ⟨rfl,odd_zero_unique hp ho hm h hX hodd hodd''⟩
      · have he := (pp_even hp ho hm h hodd).2
        have ht : (2:ℕ)^b=2^(2*r) := by omega
        exact Or.inr (Or.inl ⟨rfl,(Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp ht⟩)
    exact Or.inr (Or.inr (prime_power_pair_unique hp ho hm
      (show PowerPair (p^m) a b v from ⟨by omega,h⟩) hP))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨_,hX⟩
    · exact ⟨_,hY⟩
    · exact ⟨_,hZ⟩

end Erdos11

#print axioms Erdos11.normalized_odd_binary_pairs
#print axioms Erdos11.prime_power_binary_pairs
#print axioms Erdos11.prime_power_binary_family
