module

public import Exact
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized square roots separate pairs of positive binary shifts

The map to roots modulo N, up to sign, is injective when the parity of the
sum of exponents is fixed. The statement clears the powers of two.
-/

@[expose] public section

namespace Erdos11

/-- The square product criterion for a repeated squarefree part at two positive exponents. -/
def PowerPair (N a b v : ℕ) : Prop :=
  0 < a ∧ a < b ∧ 2^b < N ∧ (N-2^a)*(N-2^b) = v^2

/-- Equality of residues up to sign. -/
def SameSignClass (N x y : ℕ) : Prop :=
  (x : ZMod N) = y ∨ (x : ZMod N) = -(y : ZMod N)

private theorem odd_even_unique {N x y : ℕ} (hN : Odd N) (hx : x < N) (hy : y < N)
    (ex : 2 ∣ x) (ey : 2 ∣ y) (h : SameSignClass N x y) : x = y := by
  rcases h with h|h
  · exact ((ZMod.natCast_eq_natCast_iff x y N).mp h).eq_of_lt_of_lt hx hy
  have hd : N ∣ x+y := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]
  rw [Nat.odd_iff] at hN
  by_cases hz : x+y = 0
  · omega
  have := Nat.eq_of_dvd_of_lt_two_mul hz hd (by omega)
  omega

private theorem geom {N s t v : ℕ} (hst : s < t) (ht : t < N)
    (h : (N-s)*(N-t) = v^2) :
    v < N ∧ N-v < t ∧ (N-v)^2 > s*t ∧
      2*N*(N-v)+s*t = N*(s+t)+(N-v)^2 ∧
      (N+v)*(N-v)+s*t = N*(s+t) := by
  have hx : (N-t)^2 < v^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hy : v^2 < (N-s)^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hx' : N-t < v := by
    by_contra! he
    exact (not_le_of_gt hx) (Nat.pow_le_pow_left he 2)
  have hy' : v < N-s := by
    by_contra! he
    exact (not_le_of_gt hy) (Nat.pow_le_pow_left he 2)
  have hv : v < N := by omega
  have hs : N = N-s+s := by omega
  have ht' : N = N-t+t := by omega
  have hv' : N = N-v+v := by omega
  have hmid : 2*v < (N-s)+(N-t) := by
    by_contra! hz
    have hsq := Nat.pow_le_pow_left hz 2
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show N-t ≤ N-s by omega)
    have hup : 0 < u := by omega
    rw [hu] at h hsq
    linarith only [h, hsq, Nat.pow_pos hup (n := 2)]
  have hmain : N^2+s*t = N*(s+t)+v^2 := by
    calc
      _ = (N-s+s)*(N-t+t)+s*t := by rw [← hs, ← ht', pow_two]
      _ = (N-t+t)*s+(N-s+s)*t+v^2 := by linarith only [h]
      _ = _ := by rw [← hs, ← ht', mul_add]
  have hm : 2*N*(N-v)+s*t = N*(s+t)+(N-v)^2 := by
    linarith only [hmain, congrArg (fun x : ℕ => x^2) hv',
      congrArg (fun x => 2*x*(N-v)) hv']
  refine ⟨hv,by omega,?_,hm,?_⟩
  · linarith only [hm, Nat.mul_lt_mul_of_pos_left
      (show s+t < 2*(N-v) by omega) (show 0 < N by omega)]
  · linarith only [hm, congrArg (fun x => x*(N-v)) hv']

private theorem pair_even {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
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

private theorem dyadic {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
    2^a ∣ (N+v)*(N-v) ∧ ¬ 2^a ∣ N-v := by
  have hev := pair_even hN h
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have hid := (geom hst hb hv).2.2.2.2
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

private theorem dyadic_split {N v r : ℕ} (hN : Odd N) (hv : Odd v) (hlt : v < N)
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


private theorem wide_sum {s t u w z : ℕ} (hz : 0 < z) (hst : s < t)
    (hp : u*w = z^2*(s*t)) (hw : z*t ≤ w) :
    z*(s+t) ≤ u+w ∧ (z*(s+t) = u+w → z*t = w) := by
  have hs : z*s < w := (Nat.mul_lt_mul_of_pos_left hst hz).trans_le hw
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs.le
  obtain ⟨p,hp'⟩ := Nat.exists_eq_add_of_le hw
  have hprod : w*(u+w) = w*(z*(s+t)) + r*p := by
    linarith only [hp, congrArg (fun x => x*p) hr, congrArg (fun x => w*x) hp',
      congrArg (fun x => z*s*x) hp']
  constructor
  · by_contra! h
    linarith only [hprod, Nat.mul_lt_mul_of_pos_left h (show 0 < w by omega),
      Nat.zero_le (r*p)]
  intro h
  rw [h] at hprod
  have : r*p = 0 := by omega
  rcases Nat.mul_eq_zero.mp this with h|h <;> omega

private theorem real_case {N s t u w v y z : ℕ} (hz : 0 < z)
    (hst : s < t) (ht : t < N) (hsq : (N-s)*(N-t) = v^2)
    (huw : u < w) (hw : w < N) (hsq' : (N-u)*(N-w) = y^2)
    (hp : u*w = z^2*(s*t)) (hle : z*t ≤ w) (he : z*(N-v) = N-y) :
    t = w := by
  obtain ⟨_,_,hpos,hid,_⟩ := geom hst ht hsq
  have hid' := (geom huw hw hsq').2.2.2.1
  rw [← he, hp] at hid'
  obtain ⟨hsum,hiff⟩ := wide_sum hz hst hp hle
  have h1 : z = 1 := by
    by_contra hn
    have hpz : z < z^2 := by
      rw [pow_two]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < z by omega) hz
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hpz.le
    have hrp : 0 < r := by omega
    linarith only [hid', congrArg (fun x => z*x) hid, Nat.mul_le_mul_left N hsum,
      congrArg (fun x => x*((N-v)^2)) hr, congrArg (fun x => x*(s*t)) hr,
      Nat.mul_lt_mul_of_pos_left hpos hrp]
  have hEq : z*(s+t) = u+w := by
    apply Nat.mul_left_cancel (show 0 < N by omega)
    rw [h1] at hid' ⊢
    linarith only [hid', hid]
  simpa [h1] using hiff hEq

private theorem change_reps {N v y z : ℕ} (hv : v < N) (hy : y < N)
    (h : SameSignClass N (z*v) y) : SameSignClass N (z*(N-v)) (N-y) := by
  unfold SameSignClass at h ⊢
  rw [Nat.cast_mul] at h
  rw [Nat.cast_mul, Nat.cast_sub hv.le, Nat.cast_sub hy.le, ZMod.natCast_self,
    zero_sub, zero_sub, mul_neg]
  rcases h with h|h <;> simp [h]

private theorem divide_down {N v y a z : ℕ} (hN : Odd N) (hv : v < N) (hy : y < N)
    (hz : 2 ≤ z) (ha : 0 < a) (hev : 2 ∣ N-v) (hcop : z.Coprime N)
    (hd : z*2^a ∣ N+y ∨ z*2^a ∣ N-y)
    (h : SameSignClass N (z*v) y) : 2^a ∣ N-v := by
  have hu : ∃ x, x < 2*N ∧ z*2^a ∣ x ∧ SameSignClass N (z*(N-v)) x := by
    rcases hd with hd|hd
    · refine ⟨N+y,by omega,hd,?_⟩
      unfold SameSignClass at h ⊢
      rw [Nat.cast_mul] at h
      rw [Nat.cast_mul, Nat.cast_sub hv.le, Nat.cast_add, ZMod.natCast_self, zero_add,
        zero_sub, mul_neg]
      rcases h with h|h <;> simp [h]
    exact ⟨N-y,by omega,hd,change_reps hv hy h⟩
  obtain ⟨x,hx,⟨r,hr⟩,hx'⟩ := hu
  rw [mul_assoc] at hr
  have hxr : 2^a*r < N := by
    have h2 := Nat.mul_le_mul_right (2^a*r) hz
    omega
  have hcl : SameSignClass N (N-v) (2^a*r) := by
    have hunit := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    unfold SameSignClass at hx' ⊢
    rw [hr,Nat.cast_mul,Nat.cast_mul] at hx'
    rcases hx' with hp|hp
    · exact Or.inl (hunit.mul_right_inj.mp hp)
    · rw [← mul_neg] at hp
      exact Or.inr (hunit.mul_right_inj.mp hp)
  have hve : 0 < v := by
    rw [Nat.odd_iff] at hN
    omega
  have he := odd_even_unique hN (show N-v < N by omega) hxr hev
    (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _) hcl
  exact ⟨r,he⟩


/-- Two pairs with the same normalized root up to sign are identical.
Here h is half the difference of the two exponent sums. -/
theorem normalized_pairs_injective {N a b c d v y h : ℕ} (hN : Odd N)
    (h₁ : PowerPair N a b v) (h₂ : PowerPair N c d y)
    (hs : c+d = a+b+2*h) (hr : SameSignClass N (2^h*v) y) :
    a = c ∧ b = d ∧ h = 0 := by
  obtain ⟨hav,_,hov⟩ := pair_even hN h₁
  obtain ⟨hcy,_,hoy⟩ := pair_even hN h₂
  have hneg := (dyadic hN h₁).2
  have hdv := (dyadic hN h₂).1
  obtain ⟨ha,hab,hb,hv⟩ := h₁
  obtain ⟨hc,hcd,hd,hy⟩ := h₂
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have huw := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hcd
  obtain ⟨hvN,ht,_,_,_⟩ := geom hst hb hv
  obtain ⟨hyN,hw,_,_,_⟩ := geom huw hd hy
  have hp : (2:ℕ)^c*2^d = (2^h)^2*(2^a*2^b) := by
    rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add, show c+d = h*2+(a+b) by omega]
  have hr' := change_reps hvN hyN hr
  by_cases hle : h+b ≤ d
  · have hcomp : (2:ℕ)^h*2^b ≤ 2^d := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hle
    have hlt : (2:ℕ)^h*(N-v) < N := by
      exact (Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos h)).trans_le
        (hcomp.trans hd.le)
    have he := odd_even_unique hN hlt (hw.trans hd)
      (dvd_mul_of_dvd_right hav _) hcy hr'
    have ht' := real_case (Nat.two_pow_pos h) hst hb hv huw hd hy hp hcomp he
    have hbd := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective ht'
    omega
  by_cases hzero : h = 0
  · subst h
    rw [pow_zero,one_mul] at hr'
    have he := odd_even_unique hN (ht.trans hb) (hw.trans hd) hav hcy hr'
    have hp' : (2:ℕ)^a*2^b = 1^2*(2^c*2^d) := by simpa using hp.symm
    have hle' : 1*(2:ℕ)^d ≤ 2^b := by
      rw [one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ht' := real_case (by decide : 0 < 1) huw hd hy hst hb hv hp' hle'
      (by rw [one_mul,he])
    have hbd := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective ht'
    omega
  have h2 : 2 ≤ (2:ℕ)^h := by
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ h by omega)
  have hhi : 2^(h+a+1) ∣ (N+y)*(N-y) :=
    dvd_trans (Nat.pow_dvd_pow _ (show h+a+1 ≤ c by omega)) hdv
  have hd' := dyadic_split hN hoy hyN hhi
  rw [pow_add] at hd'
  exact False.elim (hneg (divide_down hN hvN hyN h2 ha hav
    ((Nat.coprime_two_left.mpr hN).pow_left h) hd' hr))

/-- In even parity the trivial sign class is excluded. -/
theorem normalized_pair_nontrivial {N a b v k : ℕ} (hN : Odd N)
    (h : PowerPair N a b v) (hk : a+b = 2*k) : ¬ SameSignClass N v (2^k) := by
  have hev := (pair_even hN h).1
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  obtain ⟨hvN,ht,hpos,_,_⟩ := geom hst hb hv
  have hkN := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show k < b by omega)).trans hb
  intro hr
  have hs : SameSignClass N (N-v) (2^k) := by
    unfold SameSignClass at hr ⊢
    rw [Nat.cast_sub hvN.le, ZMod.natCast_self, zero_sub]
    rcases hr with hr|hr <;> simp [hr]
  have he := odd_even_unique hN (ht.trans hb) hkN hev (dvd_pow_self _ (by omega)) hs
  rw [he, ← pow_add, ← pow_mul, show k*2 = a+b by omega] at hpos
  exact lt_irrefl _ hpos


private theorem square_mod {N a b v : ℕ} (h : PowerPair N a b v) :
    (v : ZMod N)^2 = 2^(a+b) := by
  obtain ⟨_,hab,hb,he⟩ := h
  have ha := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab).trans hb
  rw [← Nat.cast_pow, ← he, Nat.cast_mul, Nat.cast_sub ha.le, Nat.cast_sub hb.le,
    ZMod.natCast_self, zero_sub, zero_sub, neg_mul_neg, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]

private theorem sign_pp_aux {p m x y : ℕ} (hp : p.Prime) (ho : Odd p) (hxy : y ≤ x)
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

private theorem sign_pp {p m x y e : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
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
  · exact sign_pp_aux hp ho h (aux x hx) (hx.trans hy.symm)
  rcases sign_pp_aux hp ho h (aux y hy) (hy.trans hx.symm) with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

theorem prime_power_pair_odd {p m a b v : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h : PowerPair (p^m) a b v) : Odd (a+b) := by
  by_contra hn
  rw [Nat.odd_iff] at hn
  have hk : a+b = 2*((a+b)/2) := by omega
  apply normalized_pair_nontrivial ho.pow h hk
  apply sign_pp hp ho hm (square_mod h)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show (a+b)/2*2 = a+b by omega]

private theorem pp_ordered {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h₁ : PowerPair (p^m) a b v) (h₂ : PowerPair (p^m) c d y) (hle : a+b ≤ c+d) :
    a = c ∧ b = d := by
  have hs₁ := prime_power_pair_odd hp ho hm h₁
  have hs₂ := prime_power_pair_odd hp ho hm h₂
  rw [Nat.odd_iff] at hs₁ hs₂
  let j := (c+d-(a+b))/2
  have hs : c+d = a+b+2*j := by dsimp [j]; omega
  have he : (((2^j*v : ℕ) : ZMod (p^m)))^2 = 2^(c+d) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, square_mod h₁,
      ← pow_mul, ← pow_add, show j*2+(a+b) = c+d by omega]
  obtain ⟨ha,hb,_⟩ := normalized_pairs_injective ho.pow h₁ h₂ hs
    (sign_pp hp ho hm he (square_mod h₂))
  exact ⟨ha,hb⟩

/-- At an odd prime power at most one pair of positive shifts has square product. -/
theorem prime_power_pair_unique {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : PowerPair (p^m) a b v) (h₂ : PowerPair (p^m) c d y) :
    a = c ∧ b = d := by
  rcases le_total (a+b) (c+d) with h|h
  · exact pp_ordered hp ho hm h₁ h₂ h
  obtain ⟨ha,hb⟩ := pp_ordered hp ho hm h₂ h₁ h
  exact ⟨ha.symm,hb.symm⟩

end Erdos11

#print axioms Erdos11.normalized_pairs_injective
#print axioms Erdos11.normalized_pair_nontrivial
#print axioms Erdos11.prime_power_pair_odd
#print axioms Erdos11.prime_power_pair_unique
