module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Orders
public import SquareWindows

@[expose] public section

open Finset
namespace Erdos11

private theorem lifted_coefficient {d : ℕ} {T U v : ℤ} {M : ℕ → ℕ → ℤ}
    (hu : U ∣ T)
    (h0 : ∀ s < d, M 0 s = 0)
    (ht : ∀ r s, T^r ∣ M r s)
    (he : ∀ r s, T^d*U ∣ M (r+1) s - T*M r (s+1) - v*M (r+2) s)
    (n r s : ℕ) (hrs : r+s ≤ d) (hn : r+2*s+n = 2*d) :
    ∃ c : ℕ, c ≤ 2^n ∧ (0 < r ∨ s = d → 0 < c) ∧
      T^(d-s)*U ∣ M r s - (c:ℤ)*v^(d-(r+s))*T^(d-s)*M 0 d := by
  induction n generalizing r s with
  | zero =>
    have hr : r = 0 := by omega
    have hs : s = d := by omega
    subst r s
    exact ⟨1,by decide,fun _ => by decide,by simp⟩
  | succ n ih =>
    cases r with
    | zero =>
      have hs : s < d := by omega
      exact ⟨0,Nat.zero_le _,fun h => by omega,by simp [h0 s hs]⟩
    | succ r =>
      obtain ⟨c,hc,hc',hc''⟩ := ih r (s+1) (by omega) (by omega)
      have h1 := mul_dvd_mul_left T hc''
      rw [← mul_assoc,← pow_succ',show d-(s+1)+1 = d-s by omega] at h1
      have h2 := (mul_dvd_mul_right (pow_dvd_pow T (Nat.sub_le d s)) U).trans (he r s)
      have h3 := dvd_add h1 h2
      have hsub : d-(r+(s+1)) = d-(r+1+s) := by omega
      rw [hsub] at h3
      by_cases h : r+1+s = d
      · have hdv : T^(d-s)*U ∣ M (r+2) s := by
          rw [show d-s = r+1 by omega]
          exact (mul_dvd_mul_left _ hu).trans ((pow_succ T (r+1)) ▸ ht (r+2) s)
        refine ⟨c,hc.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),
          fun _ => hc' (by omega),?_⟩
        convert dvd_add h3 (dvd_mul_of_dvd_right hdv v) using 1
        rw [show d-s = d-(s+1)+1 by omega,pow_succ T]
        ring
      obtain ⟨e,he1,he2,he3⟩ := ih (r+2) s (by omega) (by omega)
      refine ⟨c+e,by rw [pow_succ]; omega,fun _ => by have := he2 (by omega); omega,?_⟩
      convert dvd_add h3 (dvd_mul_of_dvd_right he3 v) using 1
      rw [show d-s = d-(s+1)+1 by omega,pow_succ T,
        show d-(r+1+s) = d-(r+2+s)+1 by omega,pow_succ v]
      push_cast
      ring

private theorem moment_step {ι : Type*} {S : Finset ι} {d : ℕ}
    {w y u : ι → ℤ} {v T U : ℤ}
    (hy : ∀ i ∈ S, T^d*U ∣ y i - T*u i - v*(y i)^2)
    (r s : ℕ) :
    T^d*U ∣ (∑ i ∈ S, w i * (y i)^(r+1) * (u i)^s) -
      T*(∑ i ∈ S, w i * (y i)^r * (u i)^(s+1)) -
      v*(∑ i ∈ S, w i * (y i)^(r+2) * (u i)^s) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine dvd_sum fun i hi => ?_
  convert dvd_mul_of_dvd_left (hy i hi) (w i*(y i)^r*(u i)^s) using 1
  ring

theorem weighted_lift {ι : Type*} {S : Finset ι} {d : ℕ}
    {w y u : ι → ℤ} {v T U : ℤ} (hd : 0 < d) (hT : 0 < T) (hu : U ∣ T)
    (hv : IsCoprime U v)
    (ht : ∀ i ∈ S, T ∣ y i)
    (hy : ∀ i ∈ S, T^d*U ∣ y i - T*u i - v*(y i)^2)
    (h0 : ∀ s < d, ∑ i ∈ S, w i*(u i)^s = 0)
    (h1 : ∑ i ∈ S, w i*(u i)^d ≠ 0)
    (h2 : (2:ℤ)^(2*d)*|(∑ i ∈ S, w i*(u i)^d)| < U) :
    T^d ∣ ∑ i ∈ S, w i*y i ∧ ∑ i ∈ S, w i*y i ≠ 0 := by
  let M := fun r s : ℕ => ∑ i ∈ S, w i*(y i)^r*(u i)^s
  have hM (s : ℕ) : M 0 s = ∑ i ∈ S, w i*(u i)^s := by simp [M]
  have hM0 (s : ℕ) (hs : s < d) : M 0 s = 0 := (hM _).trans (h0 s hs)
  have hMt (r s : ℕ) : T^r ∣ M r s := by
    refine dvd_sum fun i hi => ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (ht i hi) r) _) _
  obtain ⟨c,hc,hc',hc''⟩ := lifted_coefficient hu hM0 hMt (moment_step hy)
    (2*d-1) 1 0 (by omega) (by omega)
  have hp := hc' (Or.inl (by decide))
  rw [show M 1 0 = ∑ i ∈ S, w i*y i by simp [M],hM,Nat.sub_zero] at hc''
  refine ⟨?_,?_⟩
  · exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mp
      ((dvd_mul_right _ _).trans hc'')
  intro hz
  rw [hz,zero_sub,dvd_neg,show (c:ℤ)*v^(d-(1+0))*T^d*(∑ i ∈ S, w i*(u i)^d) =
    T^d*((c:ℤ)*(∑ i ∈ S, w i*(u i)^d)*v^(d-(1+0))) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero d hT.ne')] at hc''
  have hh := hv.pow_right.dvd_of_dvd_mul_right hc''
  have hpos := abs_pos.mpr (mul_ne_zero (show (c:ℤ) ≠ 0 by omega) h1)
  have hl : U ≤ _ := Int.le_of_dvd hpos (by rw [← Int.natCast_natAbs,Int.dvd_natAbs]; exact hh)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (c:ℤ) by omega)] at hl
  have hc2 : (c:ℤ) ≤ (2:ℤ)^(2*d) := by
    exact_mod_cast hc.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  exact h2.not_ge (hl.trans (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)))

private theorem weights_next {w d : ℕ} :
    2 * (2^w)^(d+1) * (2:ℕ)^((w+1)*d^2) ≤ 2^((w+1)*(d+1)^2) := by
  rw [← pow_mul,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

private theorem moment_weights {ι : Type*} {S : Finset ι} {d w : ℕ}
    {u : ι → ℤ} (hcard : S.card = d+1) (hu : Set.InjOn u (S : Set ι))
    (hw : ∀ i ∈ S, ∀ j ∈ S, (u i-u j).natAbs ≤ 2^w) :
    ∃ f : ι → ℤ, (∑ i ∈ S, (f i).natAbs) ≤ 2^((w+1)*d^2) ∧
      (∀ s < d, ∑ i ∈ S, f i*(u i)^s = 0) ∧
      (∑ i ∈ S, f i*(u i)^d) ≠ 0 ∧ (∑ i ∈ S, f i*(u i)^d).natAbs ≤ 2^((w+1)*d^2) := by
  classical
  induction d generalizing S with
  | zero =>
    obtain ⟨p,rfl⟩ := card_eq_one.mp hcard
    exact ⟨fun _ => 1,by simp⟩
  | succ d ih =>
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
    let A := S.erase p
    have hA : A ⊆ S := erase_subset ..
    have ha : A.card = d+1 := by rw [show A = S.erase p from rfl,card_erase_of_mem hp,hcard]; omega
    obtain ⟨f,hf,h0,h1,h2⟩ := ih ha (hu.mono (coe_subset.mpr hA))
      (fun i hi j hj => hw i (hA hi) j (hA hj))
    let D := fun B : Finset ι => ∏ j ∈ B, (u j-u p)
    let g := fun i : ι => f i * D (A.erase i)
    let F := fun i : ι => if i=p then -(∑ j ∈ A, g j) else g i
    have hn : D A ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr (fun h => (mem_erase.mp hi).1 (hu (hA hi) hp h))
    have hD (B : Finset ι) (hb : B ⊆ A) : (D B).natAbs ≤ (2^w)^(d+1) := by
      dsimp [D]
      rw [Int.natAbs_prod,← ha]
      refine le_trans ?_ (Nat.pow_le_pow_right (Nat.two_pow_pos _) (card_le_card hb))
      rw [← prod_const]
      exact prod_le_prod (fun i hi => hw i (hA (hb hi)) p hp)
    have hg (i : ι) (hi : i ∈ A) : F i = g i := ite_eq_right (mem_erase.mp hi).1
    have hFp : F p = -(∑ i ∈ A, g i) := ite_eq_left rfl
    have hnorm : (∑ i ∈ S, (F i).natAbs) ≤ 2^((w+1)*(d+1)^2) := by
      have hsum : (∑ i ∈ A, (g i).natAbs) ≤ (2^w)^(d+1)* 2^((w+1)*d^2) := by
        refine le_trans ?_ (Nat.mul_le_mul_left _ hf)
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        dsimp [g]
        rw [Int.natAbs_mul,mul_comm]
        exact Nat.mul_le_mul_right _ (hD _ (erase_subset ..))
      rw [← add_sum_erase S _ hp,hFp,Int.natAbs_neg,
        show (∑ i ∈ S.erase p, (F i).natAbs) = ∑ i ∈ A, (g i).natAbs from
          sum_congr rfl (fun i hi => congrArg Int.natAbs (hg i hi))]
      refine le_trans ?_ (weights_next (w:=w) (d:=d))
      rw [mul_assoc,two_mul]
      exact Nat.add_le_add ((Int.natAbs_sum_le _ _).trans hsum) hsum
    let Z := fun s : ℕ => ∑ i ∈ S, F i*(u i)^s
    have hz0 : Z 0 = 0 := by
      simp only [Z,pow_zero,mul_one]
      rw [← add_sum_erase S _ hp,hFp,show ∑ i ∈ S.erase p, F i = ∑ i ∈ A, g i from
        sum_congr rfl hg,neg_add_cancel]
    have hz (s : ℕ) : Z (s+1) - u p * Z s = D A * ∑ i ∈ A, f i*(u i)^s := by
      dsimp only [Z]
      rw [mul_sum,← sum_sub_distrib,← add_sum_erase S _ hp,show F p*(u p)^(s+1) -
        u p*(F p*(u p)^s) = 0 by ring,zero_add,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have he : D A = (u i-u p)*D (A.erase i) := (mul_prod_erase A _ hi).symm
      rw [hg i hi,he]
      dsimp [g]
      ring
    have hz' (s : ℕ) (hs : s ≤ d) : Z s = 0 := by
      induction s with
      | zero => exact hz0
      | succ s hh =>
        have hh' := hz s
        rw [hh (by omega),h0 s (by omega),mul_zero,sub_zero,mul_zero] at hh'
        exact hh'
    have hlast := hz d
    rw [hz' d le_rfl,mul_zero,sub_zero] at hlast
    refine ⟨F,hnorm,fun s h => hz' s (by omega),?_,?_⟩
    · change Z (d+1) ≠ 0
      rw [hlast]
      exact mul_ne_zero hn h1
    change (Z (d+1)).natAbs ≤ _
    rw [hlast,Int.natAbs_mul]
    refine (Nat.mul_le_mul (hD A (Subset.refl _)) h2).trans ?_
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans weights_next

theorem quadratic_net_bound {ι : Type*} {S : Finset ι} {d w L Z T U : ℕ}
    {m x : ℤ} {z u : ι → ℤ} (hd : 0 < d) (hT : 0 < T) (hu : U ∣ T)
    (hm : IsCoprime ((T:ℤ)^d*U) m) (hx : IsCoprime ((T:ℤ)^d*U) x)
    (hc : ∀ i ∈ S, IsCoprime (T:ℤ) (x-z i))
    (he : ∀ i ∈ S, (T:ℤ)^d*U ∣ m * z i * (x-z i) - T*u i)
    (hi : Set.InjOn u (S : Set ι))
    (hw : ∀ i ∈ S, ∀ j ∈ S, (u i-u j).natAbs ≤ 2^w)
    (hz : ∀ i ∈ S, (z i).natAbs * L ≤ Z)
    (hsmall : 2^(2*d+(w+1)*d^2) < U)
    (hlarge : 2^((w+1)*d^2)*Z < T^d*L) : S.card ≤ d := by
  classical
  by_contra! h
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq h
  obtain ⟨f,hf,h0,h1,h2⟩ := moment_weights ha (hi.mono (coe_subset.mpr hA))
    (fun i h j h' => hw i (hA h) j (hA h'))
  obtain ⟨r,v,hv⟩ := hm.mul_right (hx.pow_right (n:=2))
  have hv' : IsCoprime (U:ℤ) v := ⟨r*T^d,m*x^2,by linear_combination hv⟩
  let y := fun i => m*x*z i
  have hdiv : (T:ℤ) ∣ (T:ℤ)^d*U := dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _
  have ht (i : ι) (h : i ∈ A) : (T:ℤ) ∣ y i := by
    have h' := hA h
    have he' := hdiv.trans (he i h')
    have hmz := (dvd_sub_left (dvd_mul_right _ _)).mp he'
    have hmz' := (hc i h').dvd_of_dvd_mul_right hmz
    exact dvd_mul_of_dvd_right ((hm.of_isCoprime_of_dvd_left hdiv).dvd_of_dvd_mul_left hmz') _
  have hy (i : ι) (h : i ∈ A) : (T:ℤ)^d*U ∣ y i - T*u i - v*(y i)^2 := by
    have h' : (T:ℤ)^d*U ∣ 1-v*(m*x^2) := ⟨r,by linear_combination -hv⟩
    convert dvd_add (dvd_mul_of_dvd_left h' (y i-T*u i))
      (dvd_mul_of_dvd_right (he i (hA h)) (v*(m*x^2))) using 1
    dsimp only [y]
    ring
  have hh : (2:ℤ)^(2*d)*|∑ i ∈ A, f i*(u i)^d| < U := by
    rw [← Int.natCast_natAbs]
    rw [pow_add] at hsmall
    exact_mod_cast (Nat.mul_le_mul_left (2^(2*d)) h2).trans_lt hsmall
  obtain ⟨hpow,hne⟩ := weighted_lift hd (by exact_mod_cast hT) (by exact_mod_cast hu)
    hv' ht hy h0 h1 hh
  have heq : ∑ i ∈ A, f i*y i = m*x*(∑ i ∈ A, f i*z i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by dsimp [y]; ring
  rw [heq] at hpow hne
  have hdv := ((hm.mul_right hx).of_isCoprime_of_dvd_left (dvd_mul_right _ _)).dvd_of_dvd_mul_left hpow
  have hdv' : T^d ∣ (∑ i ∈ A, f i*z i).natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdv
  have hpos := Int.natAbs_pos.mpr (right_ne_zero_of_mul hne)
  have hbound : T^d*L ≤ 2^((w+1)*d^2)*Z := by
    refine (Nat.mul_le_mul_right _ ((Nat.le_of_dvd hpos hdv').trans
      (Int.natAbs_sum_le _ _))).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ hf)
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [Int.natAbs_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ (hz i (hA hi))
  exact hlarge.not_ge hbound

def dyadicSum (z : ℕ × ℕ) : ℕ := 2^z.1+2^z.2

private theorem dyadicSum_unique {z w : ℕ × ℕ} (hz : z.1 ≤ z.2) (hw : w.1 ≤ w.2)
    (he : dyadicSum z = dyadicSum w) : z = w := by
  have ht (a b : ℕ × ℕ) (ha : a.1 ≤ a.2) (h : a.2 < b.2) : dyadicSum a < dyadicSum b := by
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
    have h₃ := Nat.two_pow_pos b.1
    rw [pow_succ] at h₂
    dsimp [dyadicSum]
    omega
  rcases lt_trichotomy z.2 w.2 with h | h | h
  · exact False.elim ((ht z w hz h).ne he)
  · dsimp [dyadicSum] at he
    rw [h] at he
    exact Prod.ext ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
      (Nat.add_right_cancel he)) h
  exact False.elim ((ht w z hw h).ne he.symm)

private theorem dyadicSum_le {z : ℕ × ℕ} {b : ℕ} (hz : z.1 ≤ z.2) (hb : z.2 ≤ b) :
    dyadicSum z ≤ 2^(b+1) := by
  dsimp [dyadicSum]
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (hz.trans hb))
    (Nat.pow_le_pow_right (by decide) hb)

private def step (x y : ℕ) : ℤ := ((x:ℤ)-y)/2

private theorem odd_coprime {x : ℕ} (h : Odd x) : IsCoprime (2:ℤ) (x:ℤ) := by
  rw [Nat.odd_iff] at h
  exact ⟨-((x:ℤ)/2),1,by omega⟩

private theorem step_formula {n m x y s t l b : ℕ} (hx : Odd x)
    (hxy : x%4 = y%4)
    (he : m*x^2 + s = n) (he' : m*y^2 + t = n)
    (hn : 2^(2*l) + 2^(b+1) ≤ n) (hs : s ≤ 2^(b+1)) (ht : t ≤ 2^(b+1)) :
    IsCoprime (2:ℤ) ((x:ℤ)-step x y) ∧
    4*((m:ℤ) * step x y * (x-step x y)) = (t:ℤ)-s ∧
    (step x y).natAbs * 2^l ≤ 2^b := by
  have h2 : (x:ℤ)-y = 2*step x y := by dsimp [step]; omega
  have hc : IsCoprime (2:ℤ) ((x:ℤ)-step x y) := by
    rw [Nat.odd_iff] at hx
    refine ⟨-(((x:ℤ)-step x y)/2),1,?_⟩
    dsimp [step]
    omega
  have h₁ : (m:ℤ)*x^2+s=n := by exact_mod_cast he
  have h₂ : (m:ℤ)*y^2+t=n := by exact_mod_cast he'
  have hq : (m:ℤ) * (2*step x y) * ((x:ℤ)+y) = (t:ℤ)-s := by
    rw [← h2]
    linear_combination h₁-h₂
  refine ⟨hc,?_,?_⟩
  · rw [show (y:ℤ) = x-2*step x y by omega] at hq
    linear_combination hq
  have hl : 2^l ≤ m*x := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    have hm' : m ≤ m^2 := Nat.le_self_pow (by decide) _
    rw [mul_comm 2 l,pow_mul] at hn
    exact (show (2^l)^2 ≤ m*x^2 by omega).trans (Nat.mul_le_mul_right _ hm')
  have hl' : 2^l ≤ m*(x+y) := hl.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have hz := congrArg Int.natAbs hq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    ← Nat.cast_add,Int.natAbs_natCast,Int.natAbs_natCast] at hz
  change m * (2*(step x y).natAbs) * (x+y) = _ at hz
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2*((step x y).natAbs * (m*(x+y))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl')
    _ = m * (2*(step x y).natAbs) * (x+y) := by ring
    _ ≤ _ := by rw [hz]; rw [pow_succ] at hs ht; omega

private theorem step_zero {n m x y s t l b a : ℕ} (hm : Odd m) (hx : Odd x)
    (hxy : x%4 = y%4) (he : m*x^2+s = n) (he' : m*y^2+t = n)
    (hn : 2^(2*l) + 2^(b+1) ≤ n) (hs : s ≤ 2^(b+1)) (ht : t ≤ 2^(b+1))
    (hd : 4*(2:ℤ)^a ∣ (t:ℤ)-s) (hb : b < a+l) : s = t := by
  obtain ⟨hc,heq,hl⟩ := step_formula hx hxy he he' hn hs ht
  rw [← heq,mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)] at hd
  have hdiv : (2:ℤ)^a ∣ step x y :=
    (odd_coprime hm).pow_left.dvd_of_dvd_mul_left (hc.pow_left.dvd_of_dvd_mul_right hd)
  have hz : step x y = 0 := by
    by_contra h
    have hd' : 2^a ∣ (step x y).natAbs := by
      simpa only [Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl] using Int.natAbs_dvd_natAbs.mpr hdiv
    have hh := (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd')).trans hl
    rw [← pow_add] at hh
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hb).not_ge hh
  rw [hz,mul_zero,zero_mul,mul_zero] at heq
  omega

private theorem four_pow_dvd {a j : ℕ} (h : a+2 ≤ j) : 4*(2:ℤ)^a ∣ (2:ℤ)^j := by
  rw [mul_comm,show (4:ℤ)=2^2 by decide,← pow_add]
  exact pow_dvd_pow _ h

theorem pair_box_count {S : Finset (ℕ × ℕ)} {n m l b a h d w q : ℕ} {x : ℕ × ℕ → ℕ}
    (hm : Odd m) (hd : 0 < d) (hh : h ≤ a) (hsmall : 2*d+(w+1)*d^2 < h)
    (hlarge : (w+1)*d^2+b < a*d+l) (hn : 2^(2*l)+2^(b+1) ≤ n)
    (hf : ∀ z ∈ S, a+2 ≤ z.1 ∧ z.1 ≤ a+2+w ∧ z.1 ≤ z.2 ∧
      a*d+h+2 ≤ z.2 ∧ z.2 ≤ b ∧ Odd (x z) ∧ x z%4 = q ∧
      m*(x z)^2+dyadicSum z = n) : S.card ≤ d := by
  classical
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]; exact Nat.zero_le _
  obtain ⟨p,hp⟩ := hS
  obtain ⟨hp1,hp2,hp3,hp4,hp5,hxp,hqp,hep⟩ := hf p hp
  let f := fun z : ℕ × ℕ => (2:ℕ)^(z.1-(a+2))
  let u := fun z => (f z:ℤ)-f p
  let g := fun z => step (x p) (x z)
  have hstep (z : ℕ × ℕ) (hz : z ∈ S) :
      IsCoprime (2:ℤ) ((x p:ℤ)-g z) ∧
      4*((m:ℤ)*g z*((x p:ℤ)-g z)) = (dyadicSum z:ℤ)-dyadicSum p ∧
      (g z).natAbs * 2^l ≤ 2^b := by
    obtain ⟨_,_,hz3,_,hz5,_,hq,he⟩ := hf z hz
    exact step_formula hxp (hqp.trans hq.symm) hep he hn (dyadicSum_le hp3 hp5)
      (dyadicSum_le hz3 hz5)
  have hpow : ((2^a:ℕ):ℤ)^d*(2^h:ℕ) = (2:ℤ)^(a*d+h) := by
    push_cast
    rw [pow_add,pow_mul]
  refine quadratic_net_bound (d:=d) (w:=w) (L:=2^l) (Z:=2^b) (T:=2^a) (U:=2^h)
    (m:=m) (x:=x p) (z:=g) (u:=u) hd (Nat.two_pow_pos _) (pow_dvd_pow _ hh)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun i h => (hstep i h).2.2) (Nat.pow_lt_pow_right (by decide) hsmall) ?_
  · rw [hpow]; exact (odd_coprime hm).pow_left
  · rw [hpow]; exact (odd_coprime hxp).pow_left
  · intro z hz
    push_cast
    exact (hstep z hz).1.pow_left
  · intro z hz
    obtain ⟨hz1,_,_,hz4,_⟩ := hf z hz
    have hu (z : ℕ × ℕ) (hz1 : a+2 ≤ z.1) :
        (dyadicSum z:ℤ) = 4*(2:ℤ)^a*f z+2^z.2 := by
      dsimp [dyadicSum,f]
      rw [mul_comm (4:ℤ),show (4:ℤ)=2^2 by decide,← pow_add,← pow_add,Nat.add_sub_cancel' hz1]
    rw [hpow]
    apply (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp
    rw [mul_sub,(hstep z hz).2.1,hu z hz1,hu p hp1]
    convert dvd_sub (four_pow_dvd hz4) (four_pow_dvd hp4) using 1
    dsimp [u]
    ring
  · intro z hz y hy he
    obtain ⟨hz1,_,hz3,hz4,hz5,hxz,hqz,hez⟩ := hf z hz
    obtain ⟨hy1,_,hy3,hy4,hy5,_,hqy,hey⟩ := hf y hy
    have he' : z.1=y.1 := by
      have hfe : f z = f y := Int.ofNat_inj.mp (sub_left_inj.mp he)
      have hp := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
        (show (2:ℕ)^(z.1-(a+2))=2^(y.1-(a+2)) from hfe)
      omega
    have hdz := four_pow_dvd (a:=a*d) (j:=z.2) (by omega)
    have hdy := four_pow_dvd (a:=a*d) (j:=y.2) (by omega)
    apply dyadicSum_unique hz3 hy3
    apply step_zero (a:=a*d) hm hxz (hqz.trans hqy.symm) hez hey hn
      (dyadicSum_le hz3 hz5) (dyadicSum_le hy3 hy5) _ (by omega)
    dsimp [dyadicSum]
    rw [he']
    rw [add_sub_add_left_eq_sub]
    exact dvd_sub hdy hdz
  · have hf' (z : ℕ × ℕ) (hz : z ∈ S) : f z ≤ 2^w := by
      have := (hf z hz).2.1
      exact Nat.pow_le_pow_right (by decide) (by omega)
    intro z hz y hy
    have h1 := hf' z hz
    have h2 := hf' y hy
    dsimp [u]
    omega
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) hlarge

private theorem short_pair_box_count {S : Finset (ℕ × ℕ)} {n m l b a q : ℕ} {x : ℕ × ℕ → ℕ}
    (hm : Odd m) (hb : b < a+l) (hn : 2^(2*l)+2^(b+1) ≤ n)
    (hf : ∀ z ∈ S, a+2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ b ∧
      Odd (x z) ∧ x z%4 = q ∧ m*(x z)^2+dyadicSum z = n) : S.card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz y hy
  obtain ⟨hz1,hz2,hz3,hxz,hqz,hez⟩ := hf z hz
  obtain ⟨hy1,hy2,hy3,_,hqy,hey⟩ := hf y hy
  apply dyadicSum_unique hz2 hy2
  apply step_zero hm hxz (hqz.trans hqy.symm) hez hey hn
    (dyadicSum_le hz2 hz3) (dyadicSum_le hy2 hy3) _ hb
  dsimp [dyadicSum]
  exact dvd_sub (dvd_add (four_pow_dvd hy1) (four_pow_dvd (hy1.trans hy2)))
    (dvd_add (four_pow_dvd hz1) (four_pow_dvd (hz1.trans hz2)))

def pairCore (l h : ℕ) (z : ℕ × ℕ) : Prop :=
  h+2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 2*l-4*h

def pairNetCost (l w D : ℕ) : ℕ := (2*l/w+1)*4*(D+1)

private theorem fibre_budget {ι κ : Type*} {S : Finset ι} {R : Finset κ} (f : ι → κ) {B : ℕ}
    (hf : ∀ i ∈ S, f i ∈ R)
    (hb : ∀ j ∈ R, ∀ A ⊆ S, (∀ i ∈ A, f i = j) → A.card ≤ B) :
    S.card ≤ R.card * B := by
  classical
  have h := sum_card_fiberwise_eq_card_filter S R f
  rw [filter_true_of_mem hf] at h
  rw [← h,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => hb j hj _ (filter_subset ..) fun _ h => (mem_filter.mp h).2

private theorem block_degree {l a h D w : ℕ}
    (hmin : 2*h ≤ l) (hmax : l ≤ D*h)
    (hs : 2*D+(w+1)*D^2 < h) (ha : h ≤ a) :
    ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ 2*d+(w+1)*d^2 < h ∧
      (w+1)*d^2 + (2*l-4*h) < a*d + l ∧ a*d+h+2 ≤ a+l := by
  let d := (l-2*h)/a + 1
  have ha' : 0 < a := by omega
  have hd : d ≤ D := by
    have h1 : l-2*h < D*a := (show l-2*h < D*h by omega).trans_le (Nat.mul_le_mul_left _ ha)
    exact (Nat.div_lt_iff_lt_mul ha').mpr h1
  have hs' : 2*d + (w+1)*d^2 < h :=
    (Nat.add_le_add (Nat.mul_le_mul_left _ hd)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2))).trans_lt hs
  have hlow : l-2*h < a*d := by
    dsimp only [d]
    exact Nat.lt_mul_div_succ _ ha'
  have hhigh : a*d ≤ l-2*h+a := by
    dsimp only [d]
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hd1 : 1 ≤ d := Nat.succ_pos _
  refine ⟨d,Nat.succ_pos _,hd,hs',?_,?_⟩ <;> omega

private theorem block_count {S : Finset (ℕ × ℕ)} {n m l h D w a q : ℕ} {x : ℕ × ℕ → ℕ}
    (hm : Odd m) (hn : 2^(2*l)+2^(2*l-4*h+1) ≤ n)
    (hmin : 2*h ≤ l) (hmax : l ≤ D*h) (hs : 2*D+(w+1)*D^2 < h) (ha : h ≤ a)
    (hf : ∀ z ∈ S, a+2 ≤ z.1 ∧ z.1 ≤ a+2+w ∧ z.1 ≤ z.2 ∧
      z.2 ≤ 2*l-4*h ∧ Odd (x z) ∧ x z%4 = q ∧ m*(x z)^2+dyadicSum z = n) :
    S.card ≤ D+1 := by
  let P := fun z : ℕ × ℕ => a+l ≤ z.2
  obtain ⟨d,hd,hD,hsmall,hlarge,hbottom⟩ := block_degree hmin hmax hs ha
  have htop : (S.filter P).card ≤ d := by
    apply pair_box_count (q:=q) (x:=x) hm hd ha hsmall hlarge hn
    intro z hz
    obtain ⟨hz1,hz2,hz3,hz4,hz5⟩ := hf z (mem_filter.mp hz).1
    exact ⟨hz1,hz2,hz3,hbottom.trans (mem_filter.mp hz).2,hz4,hz5⟩
  let b := min (2*l-4*h) (a+l-1)
  have hbl : b < a+l := by dsimp [b]; omega
  have hbn : 2^(2*l)+2^(b+1) ≤ n := by
    refine le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) ?_) _) hn
    dsimp [b]
    omega
  have hbot : (S.filter fun z => ¬ P z).card ≤ 1 := by
    apply short_pair_box_count (q:=q) (x:=x) hm hbl hbn
    intro z hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    obtain ⟨hz1,_,hz3,hz4,hz5⟩ := hf z hz
    dsimp [P] at hj
    exact ⟨hz1,hz3,by dsimp [b]; omega,hz5⟩
  have := card_filter_add_card_filter_not (s:=S) P
  omega

theorem pair_core_multiplicity {S : Finset (ℕ × ℕ)} {n m l h D w : ℕ} {x : ℕ × ℕ → ℕ}
    (ho : Odd n) (hn : 2^(2*l+1) ≤ n)
    (hmin : 2*h ≤ l) (hmax : l ≤ D*h) (hs : 2*D+(w+1)*D^2 < h) (hw : 0 < w)
    (hf : ∀ z ∈ S, pairCore l h z ∧ m*(x z)^2+dyadicSum z = n) :
    S.card ≤ pairNetCost l w D := by
  have hsize : 2^(2*l)+2^(2*l-4*h+1) ≤ n := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2*l-4*h+1 ≤ 2*l by omega)
    rw [pow_succ] at hn
    omega
  have hodd (z : ℕ × ℕ) (hz : z ∈ S) : Odd m ∧ Odd (x z) := by
    obtain ⟨⟨hz1,hz2,_⟩,he⟩ := hf z hz
    have hs' : 2 ∣ dyadicSum z := dvd_add (dvd_pow_self 2 (by omega : z.1 ≠ 0))
      (dvd_pow_self 2 (by omega : z.2 ≠ 0))
    have hmx : Odd (m*(x z)^2) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
    exact ⟨Odd.of_dvd_nat hmx (dvd_mul_right ..),Odd.of_dvd_nat hmx
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)⟩
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]; exact Nat.zero_le _
  obtain ⟨p,hp⟩ := hS
  let R := range (2*l/w+1) ×ˢ range 4
  let f := fun z : ℕ × ℕ => ((z.1-(h+2))/w, x z%4)
  have hc : pairNetCost l w D = R.card*(D+1) := by
    change (2*l/w+1)*4*(D+1) = ((range (2*l/w+1) ×ˢ range 4).card)*(D+1)
    rw [card_product,card_range,card_range]
  rw [hc]
  apply fibre_budget f
  · intro z hz
    obtain ⟨⟨_,h1,h2⟩,_⟩ := hf z hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show z.1-(h+2) ≤ 2*l by omega))),mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  rintro ⟨j,q⟩ _ A hA hq
  let a := h+w*j
  apply block_count (a:=a) (q:=q) (x:=x) (hodd p hp).1 hsize hmin hmax hs (Nat.le_add_right ..)
  intro z hz
  obtain ⟨⟨hz1,hz2,hz3⟩,he⟩ := hf z (hA hz)
  obtain ⟨hj,hx⟩ := Prod.mk.inj (hq z hz)
  have hmod := Nat.mod_add_div (z.1-(h+2)) w
  have hl := Nat.mod_lt (z.1-(h+2)) hw
  rw [hj] at hmod
  exact ⟨by dsimp [a]; omega,by dsimp [a]; omega,hz2,hz3,(hodd z (hA hz)).2,hx,he⟩

private def signBlock (q D r : ℕ) (P : Finset ℕ) : Prop :=
  P.card = r ∧ ∀ p ∈ P, p.Prime ∧ Odd p ∧ q ∣ squareOrder p ∧ 2^D ≡ 1 [MOD p]

private theorem congruence_along_primes {P : Finset ℕ} {x y : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ p ∈ P, x ≡ y [MOD p]) : x ≡ y [MOD ∏ p ∈ P, p] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p T hn ih =>
    have ht (q : ℕ) (hq : q ∈ T) := hp q (mem_insert_of_mem hq)
    have hpr := hp p (mem_insert_self ..)
    have hc : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpr (ht q hq)).mpr fun he => hn (he ▸ hq)
    rw [prod_insert hn, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h p (mem_insert_self ..), ih ht fun q hq => h q (mem_insert_of_mem hq)⟩

private theorem square_signs {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) :
    ∃ R : Finset ℕ, R.card = 2 ^ P.card ∧
      ∀ r ∈ R, r < (∏ p ∈ P, p) ∧ r ^ 2 ≡ 1 [MOD ∏ p ∈ P, p] := by
  let a := fun (T : Finset ℕ) (p : ℕ) => if p ∈ T then 1 else p - 1
  have hn (p : ℕ) (h : p ∈ P) : p ≠ 0 := (hp p h).1.ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (fun p q : ℕ => p.Coprime q) :=
    fun p h q h' e => (Nat.coprime_primes (hp p h).1 (hp q h').1).mpr e
  let x := fun T => (Nat.chineseRemainderOfFinset (a T) id P hn hcop).val
  have hx (T : Finset ℕ) (p : ℕ) (h : p ∈ P) : x T ≡ a T p [MOD p] :=
    (Nat.chineseRemainderOfFinset (a T) id P hn hcop).prop p h
  have hlt (T : Finset ℕ) (p : ℕ) (h : p ∈ P) : a T p < p := by
    have := (hp p h).2
    unfold a
    split <;> omega
  have hi : Set.InjOn x ↑P.powerset := by
    intro T hT U hU he
    have hT' := mem_powerset.mp hT
    have hU' := mem_powerset.mp hU
    ext p
    by_cases h : p ∈ P
    · have e := hx T p h
      rw [he] at e
      have e' := (e.symm.trans (hx U p h)).eq_of_lt_of_lt (hlt T p h) (hlt U p h)
      have := (hp p h).2
      unfold a at e'
      split_ifs at e' <;> first | omega | tauto
    · exact iff_of_false (fun ht => h (hT' ht)) (fun hu => h (hU' hu))
  refine ⟨P.powerset.image x, (card_image_of_injOn hi).trans (card_powerset _), ?_⟩
  intro r h
  obtain ⟨T, _, rfl⟩ := mem_image.mp h
  refine ⟨Nat.chineseRemainderOfFinset_lt_prod (a T) id hn hcop,
    congruence_along_primes (fun p hp' => (hp p hp').1) ?_⟩
  intro p h
  apply ((hx T p h).pow 2).trans
  unfold a
  split
  · rw [one_pow]
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_sub (hp p h).1.one_lt.le,
      ZMod.natCast_self, Nat.cast_one, zero_sub, neg_sq, one_pow]

private theorem many_small_primes (m : ℕ) (hm : 4 ≤ 2^m) :
    ∃ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ≤ 2^(m+1)) ∧ 2^m < (m+1)*Q.card := by
  let n := (2:ℕ)^m
  let Q := n.centralBinom.primeFactors
  have he : 2*n = 2^(m+1) := by simp [n,pow_succ,mul_comm]
  have hh : (2:ℕ)^n < n.centralBinom := by
    have hu := Nat.four_pow_lt_mul_centralBinom n hm
    rw [show (4:ℕ) = 2*2 by decide,mul_pow] at hu
    have hl := Nat.mul_le_mul_right n.centralBinom (show n ≤ 2^n from Nat.lt_two_pow_self.le)
    exact Nat.lt_of_mul_lt_mul_left (hu.trans_le hl)
  refine ⟨Q,fun p h => ⟨Nat.prime_of_mem_primeFactors h,?_⟩,?_⟩
  · rw [← he]
    exact Nat.le_two_mul_of_factorization_centralBinom_pos
      ((Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) (Nat.mem_primeFactors.mp h).2.1)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  refine hh.trans_le ?_
  rw [pow_mul, ← he, ← prod_const, Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero n)]
  apply Finset.prod_le_prod
  intro p _
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.pow_factorization_choose_le (by dsimp [n]; positivity)

private theorem sign_channels {e r : ℕ} (he : 4 ≤ 2^e) (hr : 3*r*(e+1) ≤ 2^e) :
    ∃ Q : Finset ℕ, Q.card = r ∧ ∀ q ∈ Q, q.Prime ∧ 2*r < q ∧ q ≤ 2^(e+1) := by
  obtain ⟨P,hp,hc⟩ := many_small_primes e he
  have h1 : 3*r < P.card := Nat.lt_of_mul_lt_mul_right (by rw [mul_comm P.card]; exact hr.trans_lt hc)
  let B := P.filter (fun q => q ≤ 2*r)
  have hB : B ⊆ Icc 1 (2*r) := by
    intro q h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(hp q h).1.pos,h'⟩
  have hb := card_le_card hB
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
  have hcard : r ≤ (P \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ P from filter_subset ..)]
    omega
  obtain ⟨Q,hq,hq'⟩ := exists_subset_card_eq hcard
  refine ⟨Q,hq',?_⟩
  intro q h
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hq h)
  exact ⟨(hp q h₁).1,lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)),(hp q h₁).2⟩

private theorem sign_block_exists {q T r : ℕ} (hq : 0 < q) (hr : r ≤ T.divisors.card) :
    ∃ P : Finset ℕ, signBlock q (8*q*T) r P := by
  classical
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hr
  have hex (i : ℕ) (hi : i ∈ A) :
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ orderOf (2:ZMod p) = 8*q*i := by
    have hi' : 0 < i := Nat.pos_of_mem_divisors (hA hi)
    have h8 : 8 ≤ 8*q*i := (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ hi')
    exact primitive_two (by omega) (by omega)
  choose! f hf using hex
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro i hi j hj he
    have h : 8*q*i = 8*q*j := by
      rw [← (hf _ hi).2.2,← (hf _ hj).2.2,he]
    exact Nat.mul_left_cancel (by positivity) h
  refine ⟨A.image f,(card_image_of_injOn hinj).trans ha,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨hp,ho,hord⟩ := hf i hi
  have hd : orderOf (2:ZMod (f i)) ∣ squareOrder (f i) := by
    apply (order_dvd_mersenne _ _).mpr
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
      ((order_dvd_mersenne ((f i)^2) _).mp (dvd_refl (squareOrder _)))
  refine ⟨hp,ho,?_,?_⟩
  · rw [hord] at hd
    exact (dvd_mul_of_dvd_left (dvd_mul_left q 8) i).trans hd
  symm
  apply (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr
  apply (order_dvd_mersenne _ _).mp
  rw [hord]
  exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hA hi)).1

private theorem signBlock.roots {P : Finset ℕ} {q D r : ℕ} (hp : signBlock q D r P) (hd : 0 < D) :
    let M := ∏ p ∈ P, p
    0 < M ∧ M < 2^D ∧ 2^D ≡ 1 [MOD M] ∧
      ∃ R : Finset ℕ, R.card = 2^r ∧ ∀ t ∈ R, t < M ∧ t^2 ≡ 1 [MOD M] := by
  intro M
  have hpos : 0 < M := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p h => (hp.2 p h).1.ne_zero)
  have hper : 2^D ≡ 1 [MOD M] :=
    congruence_along_primes (fun p h => (hp.2 p h).1) (fun p h => (hp.2 p h).2.2.2)
  have hlt : M < 2^D := by
    have h : 1 < 2^D := Nat.one_lt_two_pow hd.ne'
    have hm := Nat.le_of_dvd (show 0 < 2^D-1 by omega) ((Nat.modEq_iff_dvd' h.le).mp hper.symm)
    omega
  obtain ⟨R,hR,hr⟩ := square_signs (P:=P) fun p h => by
    obtain ⟨hpr,ho,_⟩ := hp.2 p h
    rw [Nat.odd_iff] at ho
    exact ⟨hpr,by have := hpr.two_le; omega⟩
  exact ⟨hpos,hlt,hper,R,hR.trans (congrArg (fun n : ℕ => 2^n) hp.1),hr⟩

private theorem reduce_pow {D M : ℕ} (hp : 2 ^ D ≡ 1 [MOD M]) (a : ℕ) :
    2 ^ a ≡ 2 ^ (a % D) [MOD M] := by
  calc
    2 ^ a = 2 ^ (a % D) * (2 ^ D) ^ (a / D) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (a % D) [MOD M] := by simpa using (hp.pow (a / D)).mul_left (2 ^ (a % D))

theorem signed_kernel_sieve {n K D M : ℕ} {S R : Finset ℕ}
    (hd : 0 < D) (hm : 0 < M) (hp : 2^D ≡ 1 [MOD M])
    (hr : ∀ r ∈ R, r < M ∧ r^2 ≡ 1 [MOD M])
    (hs : ∀ s ∈ S, ∃ i j x : ℕ, s ≤ K ∧ M.Coprime x ∧ n = 2^i+2^j + s*x^2) :
    S.card*R.card ≤ D^2*(K+M) := by
  classical
  choose! i j x hv hc hx using hs
  let T := (range D ×ˢ range D) ×ˢ (range (K / M + 1) ×ˢ range M)
  let f := fun a : ℕ × ℕ =>
    ((i a.1 % D, j a.1 % D), (a.1 / M, x a.1 * a.2 % M))
  have hmap : Set.MapsTo f ↑(S ×ˢ R) ↑T := by
    rintro ⟨s, r⟩ h
    obtain ⟨hs', _⟩ := mem_product.mp h
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
      mem_range.mpr (Nat.mod_lt _ hd)⟩,
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hv s hs'))),
        mem_range.mpr (Nat.mod_lt _ hm)⟩⟩
  have hinj : Set.InjOn f ↑(S ×ˢ R) := by
    rintro ⟨s, r⟩ h₁ ⟨t, u⟩ h₂ heq
    obtain ⟨hs', hr'⟩ := mem_product.mp h₁
    obtain ⟨ht', hu'⟩ := mem_product.mp h₂
    simp only [f, Prod.mk.injEq] at heq
    obtain ⟨⟨hi, hj⟩, hq, hy⟩ := heq
    have ht : 2^(i s)+2^(j s) ≡ 2^(i t)+2^(j t) [MOD M] := by
      have hz := (reduce_pow hp (i s)).add (reduce_pow hp (j s))
      rw [hi, hj] at hz
      exact hz.trans ((reduce_pow hp (i t)).add (reduce_pow hp (j t))).symm
    have hy' : x s * r ≡ x t * u [MOD M] := hy
    have hz : x s ^ 2 ≡ x t ^ 2 [MOD M] := by
      have h := hy'.pow 2
      rw [mul_pow, mul_pow] at h
      simpa using (((hr r hr').2.mul_left (x s ^ 2)).symm.trans h).trans
        ((hr u hu').2.mul_left (x t ^ 2))
    have hw : s * x s ^ 2 ≡ t * x t ^ 2 [MOD M] := ht.add_left_cancel (by
      rw [← hx s hs', ← hx t ht'])
    have hmod : s % M = t % M :=
      Nat.ModEq.cancel_right_of_coprime ((hc s hs').pow_right 2)
        (hw.trans (hz.mul_left t).symm)
    have eqv : s = t := by
      have h := Nat.mod_add_div s M
      rw [hmod, hq, Nat.mod_add_div] at h
      exact h.symm
    subst t
    have hu := Nat.ModEq.cancel_left_of_coprime (hc s hs') hy'
    exact Prod.ext rfl (hu.eq_of_lt_of_lt (hr r hr').1 (hr u hu').1)
  have hcard := card_le_card_of_injOn f hmap hinj
  simp only [T, card_product, card_range] at hcard
  rw [pow_two]
  refine hcard.trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.add_mul, one_mul, mul_comm (K / M)]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

private theorem core_signed_bound {S : Finset (ℕ × ℕ)} {n C K q b r B : ℕ}
    {m x : ℕ × ℕ → ℕ} {P : Finset ℕ}
    (hmult : ∀ A ⊆ S, ∀ k : ℕ, (∀ z ∈ A, k*(x z)^2+dyadicSum z = n) → A.card ≤ C)
    (hp : signBlock q b r P) (hb : 0 < b) (hb' : b ≤ B)
    (hf : ∀ z ∈ S, m z ≤ K ∧ m z*(x z)^2+dyadicSum z = n)
    (hgood : ∀ z ∈ S, ∀ p ∈ P, ¬ p ∣ x z) :
    S.card*2^r ≤ C * B^2*(K+2^B) := by
  classical
  let M := ∏ p ∈ P, p
  obtain ⟨hm,hm',hper,R,hR,hr⟩ := hp.roots hb
  have hcard : S.card ≤ (S.image m).card * C := by
    apply fibre_budget m (fun i hi => mem_image_of_mem _ hi)
    intro a _ A hA ha
    apply hmult A hA a
    intro z hz
    rw [← ha z hz]
    exact (hf z (hA hz)).2
  have hbound : (S.image m).card*R.card ≤ b^2*(K+M) := by
    apply signed_kernel_sieve (n:=n) hb hm hper hr
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2⟩ := hf z hz
    refine ⟨z.1,z.2,x z,h1,?_,?_⟩
    · exact Nat.coprime_prod_left_iff.mpr fun p h =>
        (hp.2 p h).1.coprime_iff_not_dvd.mpr (hgood z hz p h)
    exact h2.symm.trans (add_comm ..)
  rw [← hR]
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [mul_comm (S.image m).card,mul_assoc, mul_assoc C]
  refine Nat.mul_le_mul_left _ (hbound.trans ?_)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hb' _) (Nat.add_le_add_left
    (hm'.le.trans (Nat.pow_le_pow_right (by decide) hb')) _)

private theorem all_channels_bad {S : Finset (ℕ × ℕ)} {Q : Finset ℕ} {n r W L : ℕ}
    {P : ℕ → Finset ℕ}
    (hq : Q.card = r) (hp : ∀ q ∈ Q, q.Prime ∧ 2*r < q)
    (hc : ∀ q ∈ Q, (P q).card = r ∧ ∀ p ∈ P q, p.Prime ∧ Odd p ∧ q ∣ squareOrder p)
    (hsize : (∏ q ∈ Q, q) ≤ L)
    (hs : ∀ z ∈ S, z.1 ≤ W ∧ z.2 ≤ L)
    (hbad : ∀ z ∈ S, ∀ q : Q, ∃ p ∈ P q, dyadicSum z ≡ n [MOD p^2]) :
    S.card*2^r ≤ 2*(W+1)*(L+1) := by
  classical
  choose! c hcp hcn using hbad
  let F := ∏ q ∈ Q, q
  let C := Fintype.piFinset (fun q : Q => P q)
  let R := (range (W+1) ×ˢ range (L/F+1)) ×ˢ C
  let f := fun z : ℕ × ℕ => ((z.1,z.2/F),c z)
  have hmap : Set.MapsTo f ↑S ↑R := by
    intro z hz
    obtain ⟨hz1,hz2⟩ := hs z hz
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz1),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hz2))⟩,
      Fintype.mem_piFinset.mpr (hcp z hz)⟩
  have hinj : Set.InjOn f ↑S := by
    intro z hz y hy he
    obtain ⟨h,hc'⟩ := Prod.mk.inj he
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have hmod : z.2 % F = y.2 % F := by
      apply congruence_along_primes (fun q h => (hp q h).1)
      intro q hq
      let b : Q := ⟨q,hq⟩
      have he' := hcn z hz b
      rw [hc'] at he'
      obtain ⟨hpr,ho,hd⟩ := (hc q hq).2 _ (hcp y hy b)
      apply Nat.ModEq.of_dvd hd
      apply (pow_two_modEq_iff hpr ho _ _).mp
      have hsum := he'.trans (hcn y hy b).symm
      dsimp only [dyadicSum] at hsum
      rw [h1] at hsum
      exact Nat.ModEq.add_left_cancel' _ hsum
    have hv := Nat.mod_add_div z.2 F
    rw [hmod,h2,Nat.mod_add_div] at hv
    exact Prod.ext h1 hv.symm
  have hcard := card_le_card_of_injOn f hmap hinj
  have hC : C.card = r^r := by
    dsimp only [C]
    rw [Fintype.card_piFinset,prod_congr rfl (g:=fun _ : Q => r)
      (fun q _ => (hc q q.prop).1),prod_const,card_univ,Fintype.card_coe,hq]
  simp only [R,card_product,card_range,hC] at hcard
  have hF : r^r*2^r ≤ F := by
    rw [← mul_pow,mul_comm]
    have hh : (2*r)^Q.card ≤ ∏ q ∈ Q, q := by
      rw [← prod_const]
      exact prod_le_prod fun q h => (hp q h).2.le
    rwa [hq] at hh
  have hL : (L/F+1)*F ≤ 2*(L+1) := by
    rw [add_mul,one_mul]
    have h1 := Nat.div_mul_le_self L F
    change F ≤ L at hsize
    omega
  calc
    _ ≤ (W+1)*(L/F+1)*r^r*2^r := Nat.mul_le_mul_right _ hcard
    _ = (W+1)*((L/F+1)*(r^r*2^r)) := by ring
    _ ≤ (W+1)*(2*(L+1)) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hF).trans hL)
    _ = _ := by ring

def signHeight (T e : ℕ) := 8*2^(e+1)*T

theorem rectangular_kernel_sieve {S : Finset (ℕ × ℕ)} {n K W L C T e r : ℕ}
    (ht : 0 < T) (hr : r ≤ T.divisors.card)
    (he : 4 ≤ 2^e) (hcap : 3*r*(e+1) ≤ 2^e) (hsize : (2^(e+1))^r ≤ L)
    (hmult : ∀ A ⊆ S, ∀ (k : ℕ) (x : ℕ × ℕ → ℕ), (∀ z ∈ A, k*(x z)^2+dyadicSum z = n) →
      A.card ≤ C)
    (hf : ∀ z ∈ S, (z.1 ≤ W ∧ z.2 ≤ L) ∧ ∃ m x : ℕ, m ≤ K ∧ m*x^2+dyadicSum z = n) :
    S.card*2^r ≤ r*(C * (signHeight T e)^2*(K+2^(signHeight T e))) +
      2*(W+1)*(L+1) := by
  classical
  have hrep (z : ℕ × ℕ) (hz : z ∈ S) := (hf z hz).2
  choose! m x hm hx using hrep
  obtain ⟨Q,hQ,hq⟩ := sign_channels he hcap
  have H (q : ℕ) (hq' : q ∈ Q) := sign_block_exists (hq q hq').1.pos hr
  choose! P hp using H
  let A := fun q => S.filter (fun z => ∀ p ∈ P q, ¬p ∣ x z)
  let G := Q.biUnion A
  have hg : G ⊆ S := by
    intro z hz
    obtain ⟨q,_,ha⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ha).1
  have hgood : G.card*2^r ≤ r*(C * (signHeight T e)^2*(K+2^(signHeight T e))) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul,← hQ,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro q h
    rw [hQ]
    have hh := (hq q h).1.pos
    have hb : 8*q*T ≤ signHeight T e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hq q h).2.2)
    refine core_signed_bound (m:=m) (x:=x) (fun R hR k => hmult R
      (hR.trans (filter_subset ..)) k x) (hp q h)
      (by positivity) hb ?_ ?_
    · intro z hz
      have hh' := (mem_filter.mp hz).1
      exact ⟨hm z hh',hx z hh'⟩
    exact fun _ hz => (mem_filter.mp hz).2
  have hprod : (∏ q ∈ Q, q) ≤ L := by
    apply le_trans _ hsize
    rw [← hQ,← prod_const]
    exact prod_le_prod fun q h => (hq q h).2.2
  have hbad : (S \ G).card*2^r ≤ 2*(W+1)*(L+1) := by
    refine all_channels_bad (P:=P) (n:=n) hQ
      (fun q h => ⟨(hq q h).1,(hq q h).2.1⟩) ?_ hprod ?_ ?_
    · intro q h
      refine ⟨(hp q h).1,?_⟩
      intro p ph
      obtain ⟨h1,h2,h3,_⟩ := (hp q h).2 p ph
      exact ⟨h1,h2,h3⟩
    · exact fun z hz => (hf z (mem_sdiff.mp hz).1).1
    intro z hz q
    obtain ⟨hz,nh⟩ := mem_sdiff.mp hz
    have hd : ∃ p ∈ P q, p ∣ x z := by
      by_contra! h
      exact nh (mem_biUnion.mpr ⟨q,q.prop,mem_filter.mpr ⟨hz,h⟩⟩)
    obtain ⟨p,ph,hd⟩ := hd
    refine ⟨p,ph,?_⟩
    rw [← hx z hz,add_comm,Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
  have hsum := Nat.add_le_add hgood hbad
  rw [← add_mul,add_comm G.card,card_sdiff_add_card_eq_card hg] at hsum
  exact hsum

private theorem edge_count {S : Finset (ℕ × ℕ)} {L l h : ℕ} (hL : L ≤ 2*l+2)
    (hf : ∀ z ∈ S, z.1 ≤ z.2 ∧ z.2 ≤ L ∧ ¬pairCore l h z) :
    S.card ≤ (5*h+4)*(L+1) := by
  let A := range (h+2) ×ˢ range (L+1)
  let B := range (L+1) ×ˢ Icc (2*l-4*h+1) L
  have hsub : S ⊆ A ∪ B := by
    intro z hz
    obtain ⟨h1,h2,h3⟩ := hf z hz
    dsimp [pairCore] at h3
    simp only [A,B,mem_union,mem_product,mem_range,mem_Icc]
    omega
  have hc := (card_le_card hsub).trans (card_union_le ..)
  simp only [A,B,card_product,card_range,Nat.card_Icc] at hc
  apply hc.trans
  calc
    _ ≤ (h+2)*(L+1)+(L+1)*(4*h+2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = _ := by ring

theorem global_pair_net {S : Finset (ℕ × ℕ)} {n K L l h D w T e r : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n) (hl : 2*l+1 ≤ L) (hL : L ≤ 2*l+2)
    (hmin : 2*h ≤ l) (hmax : l ≤ D*h) (hs : 2*D+(w+1)*D^2 < h) (hw : 0 < w)
    (ht : 0 < T) (hr : r ≤ T.divisors.card)
    (he : 4 ≤ 2^e) (hcap : 3*r*(e+1) ≤ 2^e) (hsize : (2^(e+1))^r ≤ 2*l)
    (hf : ∀ z ∈ S, z.1 ≤ z.2 ∧ z.2 ≤ L ∧
      ∃ d : ℕ, d^2 ∣ n-dyadicSum z ∧ n-dyadicSum z ≤ K*d^2) :
    S.card*2^r ≤ (5*h+4)*(L+1)*2^r +
      r*(pairNetCost l w D * (signHeight T e)^2*(K+2^(signHeight T e))) + 2*L^2 := by
  classical
  let A := S.filter (pairCore l h)
  have hedge : (S \ A).card ≤ (5*h+4)*(L+1) := by
    apply edge_count (l:=l) hL
    intro z hz
    obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
    obtain ⟨h1,h2,_⟩ := hf z hz
    exact ⟨h1,h2,fun h => ha (mem_filter.mpr ⟨hz,h⟩)⟩
  have h₀ := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hl).trans hn
  have hcore : A.card*2^r ≤ r*(pairNetCost l w D * (signHeight T e)^2*
      (K+2^(signHeight T e))) + 2*(2*l+1)^2 := by
    rw [pow_two (2*l+1),← mul_assoc 2 (2*l+1)]
    apply rectangular_kernel_sieve (n:=n) ht hr he hcap hsize
    · intro R hR k x heq
      apply pair_core_multiplicity (m:=k) (x:=x) ho h₀ hmin hmax hs hw
      exact fun z hz => ⟨(mem_filter.mp (hR hz)).2,heq z hz⟩
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨h1,_,d,⟨m,hm⟩,hb⟩ := hf z hz
    have htop : z.2 ≤ 2*l := hz'.2.2.trans (Nat.sub_le ..)
    refine ⟨⟨h1.trans htop,htop⟩,m,d,?_,?_⟩
    all_goals
      have h2 := hz'.2.2
      have h3 : z.2 < 2*l := by omega
      have he : dyadicSum z < n := by
        have hu := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h1
        have hv := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h3
        rw [pow_succ] at h₀ hv
        have hh := Nat.two_pow_pos (2*l)
        dsimp [dyadicSum]
        omega
    · rw [hm,mul_comm] at hb
      have hpos : 0 < d^2 := Nat.pos_of_mul_pos_right (show 0 < d^2*m by omega)
      exact Nat.le_of_mul_le_mul_right hb hpos
    rw [mul_comm,← hm,Nat.sub_add_cancel he.le]
  have hs' := card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset ..)
  rw [← hs',add_mul,add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hedge)
    (hcore.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)) _))

private theorem net_parameters {b L l : ℕ} (hl : 2*l+1 ≤ L) (hscale : 8*(2^(b+4))^3 ≤ l) :
    let D := (2:ℕ)^(b+4)
    ∃ h w : ℕ, 2*h ≤ l ∧ l ≤ D*h ∧ 2*D+(w+1)*D^2 < h ∧ 0 < w ∧
      pairNetCost l w D ≤ 2^(4*b+23) ∧ (5*h+4)*(L+1)*2^b*2 ≤ L^2 := by
  intro D
  have hD : D = 2^b*16 := pow_add ..
  have hD1 : 16 ≤ D := by have := Nat.two_pow_pos b; omega
  have hD0 : 0 < D := Nat.two_pow_pos _
  have hD2 : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hD3 : D ≤ D^3 := Nat.le_self_pow (by decide) _
  change 8*D^3 ≤ l at hscale
  let h := l/D+1
  let w := h/(2*D^2)
  have hh : 8*D^2 < h := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hD0,mul_assoc,← pow_succ]
    exact hscale
  have hmax : l ≤ D*h := (Nat.lt_mul_div_succ _ hD0).le
  have hh' : D*h ≤ 2*l := by
    dsimp [h]
    rw [mul_add,mul_one]
    have := Nat.mul_div_le l D
    omega
  have hmin : 2*h ≤ l := by
    have := Nat.mul_le_mul_right h hD1
    omega
  have hw : 0 < w := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*D^2)).mpr (by omega)
  have hs : 2*D+(w+1)*D^2 < h := by
    have hdiv : 2*D^2*w ≤ h := Nat.mul_div_le _ _
    rw [mul_assoc,mul_comm (D^2)] at hdiv
    rw [add_mul,one_mul]
    omega
  have hw' : h ≤ 4*D^2*w := by
    have hdiv : h < 2*D^2*(w+1) := Nat.lt_mul_div_succ _ (by positivity)
    have hh2 := Nat.mul_le_mul_left (2*D^2) (show w+1 ≤ 2*w by omega)
    exact (hdiv.le.trans hh2).trans_eq (by ring)
  have hquot : 2*l/w ≤ 8*D^3 := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ 2*(D*h) := Nat.mul_le_mul_left _ hmax
      _ ≤ 2*(D*(4*D^2*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw')
      _ = _ := by ring
  refine ⟨h,w,hmin,hmax,hs,hw,?_,?_⟩
  · calc
      _ ≤ (16*D^3)*4*(2*D) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = 2^(4*b+23) := by
        rw [hD,pow_add _ (4*b),mul_comm 4 b,pow_mul]
        ring
  have hcoeff : (5*h+4)*2^b*2 ≤ 2*l := by
    calc
      _ ≤ (8*h)*2^b*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = D*h := by rw [hD]; ring
      _ ≤ _ := hh'
  calc
    _ = ((5*h+4)*2^b*2)*(L+1) := by ring
    _ ≤ 2*l*(L+1) := Nat.mul_le_mul_right _ hcoeff
    _ ≤ L^2 := by nlinarith [Nat.mul_le_mul_right L hl]

private theorem net_budget {L B C r b : ℕ} (hr : 0 < r) (hb : 0 < B)
    (hC : C ≤ 2^(4*b+23)) (hB : 2^B ≤ L) (hcost : r*B^2*2^(6*b+26) ≤ 2^r) :
    (r*(C*B^2*(L*2^b+2^B)) + 2*L)*2^b*2 ≤ L*2^r := by
  have hsum : L*2^b+2^B ≤ 2*(L*2^b) := by
    have := Nat.le_mul_of_pos_right L (Nat.two_pow_pos b)
    omega
  have hpos : 0 < r*B^2 := by positivity
  have hminor : 2^(b+3) ≤ 2^r :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : b+3 ≤ 6*b+26)).trans
      ((Nat.le_mul_of_pos_left _ hpos).trans hcost)
  have hmain : r*(C*B^2*(L*2^b+2^B))*2^b*4 ≤ L*2^r := by
    calc
      _ ≤ r*(2^(4*b+23)*B^2*(2*(L*2^b)))*2^b*4 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) hsum)))
      _ = L*(r*B^2*2^(6*b+26)) := by
        rw [show 6*b+26 = 4*b+23+b+b+3 by omega,pow_add _ (4*b+23+b+b),
          pow_add _ (4*b+23+b),pow_add _ (4*b+23)]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcost
  have herr : 2*L*2^b*4 ≤ L*2^r := by
    apply le_trans _ (Nat.mul_le_mul_left _ hminor)
    rw [pow_add]
    exact le_of_eq (by ring)
  rw [add_mul]
  omega

private theorem saving_scales {b L T e r : ℕ} (ht : 0 < T) (hr : 0 < r)
    (hcap : 3*r*(e+1) ≤ 2^e) (hscale : 2^signHeight T e ≤ L)
    (hbudget : r*(signHeight T e)^2*2^(6*b+26) ≤ 2^r) :
    let l := (L-1)/2
    4 ≤ 2^e ∧ 2*l+1 ≤ L ∧ L ≤ 2*l+2 ∧
      (2^(e+1))^r ≤ 2*l ∧ 8*(2^(b+4))^3 ≤ l := by
  intro l
  have hpos : 0 < signHeight T e := by unfold signHeight; positivity
  have hb : 6*b+26 ≤ r := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact (Nat.le_mul_of_pos_left _ (show 0 < r*(signHeight T e)^2 by positivity)).trans hbudget
  have hc : (e+1)*r ≤ 2^e := by
    rw [mul_assoc] at hcap
    rw [mul_comm (e+1)]
    nlinarith
  have hb1 : r ≤ (e+1)*r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hh : 8*2^(e+1) ≤ signHeight T e := Nat.le_mul_of_pos_right _ ht
  rw [pow_succ] at hh
  have hL1 : 1 ≤ L := (Nat.two_pow_pos _).trans_le hscale
  have hL2 : L ≤ 2*l+2 := by dsimp [l]; omega
  refine ⟨by omega,by dsimp [l]; omega,hL2,?_,?_⟩
  · have h : 2^((e+1)*r+2) ≤ L :=
      (Nat.pow_le_pow_right (by decide) (by omega : (e+1)*r+2 ≤ signHeight T e)).trans hscale
    rw [pow_add _ ((e+1)*r),pow_mul] at h
    omega
  have h : 2^((b+4)*3+5) ≤ L :=
    (Nat.pow_le_pow_right (by decide) (by omega : (b+4)*3+5 ≤ signHeight T e)).trans hscale
  rw [pow_add _ ((b+4)*3),pow_mul] at h
  omega

theorem full_pair_square_saving {S : Finset (ℕ × ℕ)} {n L b T e r : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n)
    (ht : 0 < T) (hr : 0 < r) (hdiv : r ≤ T.divisors.card)
    (hcap : 3*r*(e+1) ≤ 2^e) (hscale : 2^signHeight T e ≤ L)
    (hbudget : r*(signHeight T e)^2*2^(6*b+26) ≤ 2^r)
    (hf : ∀ z ∈ S, z.1 ≤ z.2 ∧ z.2 ≤ L ∧
      ∃ d : ℕ, d^2 ∣ n-dyadicSum z ∧ n-dyadicSum z ≤ L^2*2^b*d^2) :
    S.card*2^b ≤ L^2 := by
  let l := (L-1)/2
  let D := (2:ℕ)^(b+4)
  obtain ⟨he,hl,hL,hsize,hlarge⟩ := saving_scales ht hr hcap hscale hbudget
  obtain ⟨h,w,hmin,hmax,hs,hw,hcost,hedge⟩ := net_parameters hl hlarge
  have hmain := global_pair_net ho hn hl hL hmin hmax hs hw ht hdiv he hcap hsize hf
  have hpos : 0 < signHeight T e := by unfold signHeight; positivity
  have hsum := net_budget hr hpos hcost (hscale.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    hbudget
  have hedge' : (5*h+4)*(L+1)*2^r*(2^b*2) ≤ L^2*2^r := by
    convert Nat.mul_le_mul_right (2^r) hedge using 1
    ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (r+1))
  calc
    _ = S.card*2^r*(2^b*2) := by rw [pow_succ]; ring
    _ ≤ (5*h+4)*(L+1)*2^r*(2^b*2) +
        (r*(pairNetCost l w D * (signHeight T e)^2*(L^2*2^b+2^(signHeight T e))) +
          2*L^2)*(2^b*2) := by
      rw [← add_mul,← add_assoc]
      exact Nat.mul_le_mul_right _ hmain
    _ ≤ L^2*2^r+L^2*2^r := Nat.add_le_add hedge' (by rw [← mul_assoc]; exact hsum)
    _ = _ := by rw [pow_succ]; ring

private theorem rich_period {m s : ℕ} (hm : 6 ≤ m) (hs : 3*m*(s+1) ≤ 2^s) :
    ∃ T : ℕ, 0 < T ∧ 2^m ≤ T.divisors.card ∧ T ≤ 2^((s+1)*m) := by
  have h4 : 4 ≤ 2^s := by
    have h := (Nat.le_mul_of_pos_right (3*m) (Nat.succ_pos s)).trans hs
    omega
  obtain ⟨P,hP,hp⟩ := sign_channels h4 hs
  let T := ∏ p ∈ P, p
  have ht : 0 < T := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero)
  refine ⟨T,ht,?_,?_⟩
  · rw [← hP,← card_powerset]
    let f := fun S : Finset ℕ => ∏ p ∈ S, p
    refine card_le_card_of_injOn f ?_ ?_
    · intro A ha
      exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ha),ht.ne'⟩
    intro A ha B hb he
    have hA : (f A).primeFactors = A := Nat.primeFactors_prod fun p h => (hp p (mem_powerset.mp ha h)).1
    have hB : (f B).primeFactors = B := Nat.primeFactors_prod fun p h => (hp p (mem_powerset.mp hb h)).1
    exact hA.symm.trans ((congrArg Nat.primeFactors he).trans hB)
  rw [← hP,pow_mul,← prod_const]
  exact prod_le_prod fun p h => (hp p h).2.2

private theorem enough_channels {m : ℕ} (hm : 6 ≤ m) :
    3*2^m*(2*m+1) ≤ 2^(2*m) := by
  have h : 3*(2*m+1) ≤ 2^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  rw [two_mul m,pow_add]
  convert Nat.mul_le_mul_left (2^m) h using 1
  ring

private theorem rich_budget {L b m s : ℕ}
    (hm : 6 ≤ m) (hs : 3*m*(s+1) ≤ 2^s)
    (hscale : 2^(2^((s+3)*m+4)) ≤ L) (hb : 6*b+(2*s+7)*m+34 ≤ 2^m) :
    ∃ T : ℕ, 0 < T ∧ 2^m ≤ T.divisors.card ∧ 2^signHeight T (2*m) ≤ L ∧
      2^m*(signHeight T (2*m))^2*2^(6*b+26) ≤ 2^(2^m) := by
  obtain ⟨T,ht,hdiv,hT⟩ := rich_period hm hs
  have hheight : signHeight T (2*m) ≤ 2^((s+3)*m+4) := by
    calc
      _ ≤ 8*2^(2*m+1)*2^((s+1)*m) := Nat.mul_le_mul_left _ hT
      _ = _ := by
        rw [show (8:ℕ) = 2^3 by decide,← pow_add,← pow_add]
        congr 1
        ring
  refine ⟨T,ht,hdiv,(Nat.pow_le_pow_right (by decide) hheight).trans hscale,?_⟩
  calc
    _ ≤ 2^m*(2^((s+3)*m+4))^2*2^(6*b+26) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hheight _))
    _ = 2^(6*b+(2*s+7)*m+34) := by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hb

theorem amplified_pair_square_saving {S : Finset (ℕ × ℕ)} {n L b m s : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n)
    (hm : 6 ≤ m) (hs : 3*m*(s+1) ≤ 2^s)
    (hscale : 2^(2^((s+3)*m+4)) ≤ L) (hb : 6*b+(2*s+7)*m+34 ≤ 2^m)
    (hf : ∀ z ∈ S, z.1 ≤ z.2 ∧ z.2 ≤ L ∧
      ∃ d : ℕ, d^2 ∣ n-dyadicSum z ∧ n-dyadicSum z ≤ L^2*2^b*d^2) :
    S.card*2^b ≤ L^2 := by
  obtain ⟨T,ht,hdiv,hT,hbudget⟩ := rich_budget hm hs hscale hb
  exact full_pair_square_saving ho hn ht (Nat.two_pow_pos m) hdiv
    (enough_channels hm) hT hbudget hf

theorem pair_indices_square_saving {S : Finset (ℕ × ℕ)} {n L b m s : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n)
    (hm : 6 ≤ m) (hs : 3*m*(s+1) ≤ 2^s)
    (hscale : 2^(2^((s+3)*m+4)) ≤ L) (hb : 6*b+(2*s+7)*m+34 ≤ 2^m)
    (hi : S ⊆ pairIndices L)
    (hf : ∀ z ∈ S, ∃ d : ℕ, d^2 ∣ n-pairShift z ∧ n-pairShift z ≤ L^2*2^b*d^2) :
    S.card*2^b ≤ L^2 := by
  let f := fun z : ℕ × ℕ => (z.1+1,z.2+1)
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro z _ y _ he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact Prod.ext (Nat.succ.inj h1) (Nat.succ.inj h2)
  rw [← card_image_of_injOn hinj]
  apply amplified_pair_square_saving ho hn hm hs hscale hb
  intro z hz
  obtain ⟨i,h,rfl⟩ := mem_image.mp hz
  obtain ⟨hr,hl⟩ := mem_filter.mp (hi h)
  exact ⟨Nat.succ_le_succ hl.le,mem_range.mp (mem_product.mp hr).2,hf i h⟩

theorem two_global_failure_cutoff {n L b m s : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n)
    (hm : 6 ≤ m) (hs : 3*m*(s+1) ≤ 2^s)
    (hscale : 2^(2^((s+3)*m+4)) ≤ L) (hb : 6*b+(2*s+7)*m+34 ≤ 2^m)
    (hno : ¬Two n) :
    ∃ G ⊆ pairIndices L, L*(L-1)/2 * 2^b ≤ G.card*2^b + L^2 ∧
      ∀ z ∈ G, (∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-pairShift z) ∧
        ∀ d : ℕ, d^2 ∣ n-pairShift z → L^2*2^b*d^2 < n-pairShift z := by
  classical
  let A := (pairIndices L).filter fun z =>
    ∃ d : ℕ, d^2 ∣ n-pairShift z ∧ n-pairShift z ≤ L^2*2^b*d^2
  have hA : A ⊆ pairIndices L := filter_subset ..
  have hcard := pair_indices_square_saving ho hn hm hs hscale hb hA (fun _ h => (mem_filter.mp h).2)
  refine ⟨pairIndices L \ A,sdiff_subset,?_,?_⟩
  · have hsum := card_sdiff_add_card_eq_card hA
    rw [pairIndices_card] at hsum
    rw [← hsum,add_mul]
    exact Nat.add_le_add_left hcard _
  intro z hz
  obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
  have hcut (d : ℕ) (hd : d^2 ∣ n-pairShift z) : L^2*2^b*d^2 < n-pairShift z :=
    lt_of_not_ge fun h => ha (mem_filter.mpr ⟨hz,d,hd,h⟩)
  have hpos := hcut 1 (by simp)
  refine ⟨?_,hcut⟩
  have hfail : ¬ Squarefree (n-pairShift z) := by
    intro h
    refine hno ⟨_,z.1+1,z.2+1,h,?_⟩
    rw [add_assoc]
    exact (Nat.sub_add_cancel (show pairShift z ≤ n by omega)).symm
  rw [Nat.squarefree_iff_prime_squarefree] at hfail
  push Not at hfail
  obtain ⟨p,hp,hp'⟩ := hfail
  refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa only [pow_two]⟩
  rintro rfl
  have hev : 2 ∣ pairShift z := dvd_add (dvd_pow_self _ (Nat.succ_ne_zero _))
    (dvd_pow_self _ (Nat.succ_ne_zero _))
  rw [Nat.odd_iff] at ho
  omega

private theorem single_multiplicity {S : Finset (ℕ × ℕ)} {n l m : ℕ} {x : ℕ × ℕ → ℕ}
    (ho : Odd n) (hl : 3 ≤ l) (hn : 2^(2*l+1) ≤ n)
    (hf : ∀ z ∈ S, z.1 = 0 ∧ 2 ≤ z.2 ∧ z.2 ≤ 2*l-2 ∧
      m*(x z)^2 + dyadicSum z = n+1) : S.card ≤ 8 := by
  have hrep (z : ℕ × ℕ) (hz : z ∈ S) : Odd m ∧ Odd (x z) ∧ m*(x z)^2 + 2^z.2 = n := by
    obtain ⟨hz0,hz1,_,he⟩ := hf z hz
    dsimp [dyadicSum] at he
    rw [hz0,pow_zero] at he
    have hev : 2 ∣ (2:ℕ)^z.2 := dvd_pow_self _ (by omega)
    have hmx : Odd (m*(x z)^2) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
    exact ⟨Odd.of_dvd_nat hmx (dvd_mul_right ..),Odd.of_dvd_nat hmx
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _),by omega⟩
  let f := fun z : ℕ × ℕ => (if z.2 ≤ l then (0:ℕ) else 1,x z%4)
  rw [show 8 = (range 2 ×ˢ range 4).card*1 by rw [card_product,card_range,card_range]]
  apply fibre_budget f
  · intro z _
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    dsimp [f]
    split <;> decide
  intro _ _ A hA hc
  apply card_le_one.mpr
  intro z hz y hy
  obtain ⟨hz0,hz1,hz2,_⟩ := hf z (hA hz)
  obtain ⟨hy0,hy1,hy2,_⟩ := hf y (hA hy)
  obtain ⟨hm,hxz,hez⟩ := hrep z (hA hz)
  obtain ⟨_,_,hey⟩ := hrep y (hA hy)
  obtain ⟨hj,hq⟩ := Prod.mk.inj ((hc z hz).trans (hc y hy).symm)
  have hu (a b : ℕ) (hb : b < a+l) (hb' : b+1 ≤ 2*l)
      (h1 : a+2 ≤ z.2) (h2 : a+2 ≤ y.2) (h3 : z.2 ≤ b+1) (h4 : y.2 ≤ b+1) :
      2^z.2 = (2:ℕ)^y.2 := by
    have hsize : 2^(2*l)+2^(b+1) ≤ n := by
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb'
      rw [pow_succ] at hn
      omega
    apply step_zero hm hxz hq hez hey hsize (Nat.pow_le_pow_right (by decide) h3)
      (Nat.pow_le_pow_right (by decide) h4) _ hb
    push_cast
    exact dvd_sub (four_pow_dvd h2) (four_pow_dvd h1)
  apply Prod.ext (hz0.trans hy0.symm)
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  by_cases h : z.2 ≤ l
  · have hy' : y.2 ≤ l := by split_ifs at hj; omega
    apply hu 0 (l-1) <;> omega
  have hy' : l < y.2 := by split_ifs at hj; omega
  apply hu (l-1) (2*l-3) <;> omega

theorem full_single_square_saving {S : Finset ℕ} {n L b T e r : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n)
    (ht : 0 < T) (hr : 0 < r) (hdiv : r ≤ T.divisors.card)
    (hcap : 3*r*(e+1) ≤ 2^e) (hscale : 2^signHeight T e ≤ L)
    (hbudget : r*(signHeight T e)^2*2^(6*b+26) ≤ 2^r)
    (hi : S ⊆ Icc 1 L)
    (hf : ∀ i ∈ S, ∃ d : ℕ, d^2 ∣ n-2^i ∧ n-2^i ≤ L*2^b*d^2) :
    S.card*2^b ≤ L := by
  classical
  let l := (L-1)/2
  obtain ⟨he,hl,hL,hsize,hlarge⟩ := saving_scales ht hr hcap hscale hbudget
  change 2*l+1 ≤ L at hl
  change L ≤ 2*l+2 at hL
  change 8*(2^(b+4))^3 ≤ l at hlarge
  have hlb : 2^b ≤ (2^(b+4))^3 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show b ≤ b+4 by omega)).trans
      (Nat.le_self_pow (by decide) _)
  have hbp := Nat.two_pow_pos b
  have h₀ := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hl).trans hn
  let A := S.filter fun i => 2 ≤ i ∧ i ≤ 2*l-2
  have ha : A ⊆ S := filter_subset ..
  have hed : (S \ A).card ≤ 5 := by
    have hsub : S \ A ⊆ Icc 1 1 ∪ Icc (2*l-1) L := by
      intro i hii
      obtain ⟨h,hh⟩ := mem_sdiff.mp hii
      have h1 := mem_Icc.mp (hi h)
      simp only [A,mem_filter,h,true_and] at hh
      simp only [mem_union,mem_Icc]
      omega
    refine (card_le_card hsub).trans ((card_union_le ..).trans ?_)
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  let f := fun i : ℕ => ((0:ℕ),i)
  have hinj : Set.InjOn f (A : Set ℕ) := fun _ _ _ _ h => congrArg Prod.snd h
  have hcore : A.card*2^r ≤ r*(8*(signHeight T e)^2*(L*2^b+2^(signHeight T e))) + 2*L := by
    rw [← card_image_of_injOn hinj]
    apply le_trans (rectangular_kernel_sieve (W:=0) (L:=2*l) (n:=n+1) (K:=L*2^b) (C:=8)
      ht hdiv he hcap hsize ?_ ?_)
    · rw [zero_add,mul_one]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _
    · intro R hR k x hx
      apply single_multiplicity (m:=k) (x:=x) ho (by omega) h₀
      intro z hz
      obtain ⟨i,hi',rfl⟩ := mem_image.mp (hR hz)
      exact ⟨rfl,(mem_filter.mp hi').2.1,(mem_filter.mp hi').2.2,hx _ hz⟩
    intro z hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    obtain ⟨d,⟨k,hk⟩,hb⟩ := hf i (ha hi')
    have h1 := (mem_filter.mp hi').2.2
    have h2 : 2^i < n := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      (show i < L by omega)).trans_le hn
    refine ⟨⟨le_rfl,show i ≤ 2*l by omega⟩,k,d,?_,?_⟩
    · rw [hk,mul_comm] at hb
      have hp : 0 < d^2 := Nat.pos_of_mul_pos_right (show 0 < d^2*k by omega)
      exact Nat.le_of_mul_le_mul_right hb hp
    dsimp [f,dyadicSum]
    rw [mul_comm k,← hk]
    omega
  have hpos : 0 < signHeight T e := by unfold signHeight; positivity
  have hcost : 8 ≤ (2:ℕ)^(4*b+23) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ 4*b+23)
  have hsum := net_budget hr hpos hcost hscale hbudget
  have ha' : A.card*2^b*2 ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos r)
    rw [show A.card*2^b*2*2^r = A.card*2^r*2^b*2 by ring]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcore)).trans hsum
  have hed' : (S \ A).card*2^b*2 ≤ L := by
    have := Nat.mul_le_mul_right (2^b) hed
    omega
  have hsum' := card_sdiff_add_card_eq_card ha
  rw [← hsum',add_mul]
  omega

theorem amplified_single_square_saving {S : Finset ℕ} {n L b m s : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n)
    (hm : 6 ≤ m) (hs : 3*m*(s+1) ≤ 2^s)
    (hscale : 2^(2^((s+3)*m+4)) ≤ L) (hb : 6*b+(2*s+7)*m+34 ≤ 2^m)
    (hi : S ⊆ Icc 1 L)
    (hf : ∀ i ∈ S, ∃ d : ℕ, d^2 ∣ n-2^i ∧ n-2^i ≤ L*2^b*d^2) :
    S.card*2^b ≤ L := by
  obtain ⟨T,ht,hdiv,hT,hbudget⟩ := rich_budget hm hs hscale hb
  exact full_single_square_saving ho hn ht (Nat.two_pow_pos m) hdiv
    (enough_channels hm) hT hbudget hi hf

theorem amplified_one_failure_cutoff {n L b m s : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n)
    (hm : 6 ≤ m) (hs : 3*m*(s+1) ≤ 2^s)
    (hscale : 2^(2^((s+3)*m+4)) ≤ L) (hb : 6*b+(2*s+7)*m+34 ≤ 2^m)
    (hno : ¬One n) :
    ∃ G ⊆ Icc 1 L, L*2^b ≤ G.card*2^b + L ∧
      ∀ i ∈ G, (∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-2^i) ∧
        ∀ d : ℕ, d^2 ∣ n-2^i → L*2^b*d^2 < n-2^i := by
  classical
  let A := (Icc 1 L).filter fun i =>
    ∃ d : ℕ, d^2 ∣ n-2^i ∧ n-2^i ≤ L*2^b*d^2
  have hA : A ⊆ Icc 1 L := filter_subset ..
  have hcard := amplified_single_square_saving ho hn hm hs hscale hb hA
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨Icc 1 L \ A,sdiff_subset,?_,?_⟩
  · have hsum := card_sdiff_add_card_eq_card hA
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hsum
    have hh := Nat.add_le_add_left hcard ((Icc 1 L \ A).card*2^b)
    rwa [← add_mul,hsum] at hh
  intro i hi
  obtain ⟨hi,ha⟩ := mem_sdiff.mp hi
  have hcut (d : ℕ) (hd : d^2 ∣ n-2^i) : L*2^b*d^2 < n-2^i :=
    lt_of_not_ge fun h => ha (mem_filter.mpr ⟨hi,d,hd,h⟩)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hle := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h2).trans hn
  refine ⟨?_,hcut⟩
  have hfail : ¬ Squarefree (n-2^i) := fun h => hno ⟨_,i,h,(Nat.sub_add_cancel hle).symm⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hfail
  push Not at hfail
  obtain ⟨p,hp,hp'⟩ := hfail
  refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa only [pow_two]⟩
  rintro rfl
  have hev : 2 ∣ (2:ℕ)^i := dvd_pow_self _ (by omega)
  rw [Nat.odd_iff] at ho
  omega

private theorem rate_budget {m s : ℕ} (hm : 12 ≤ m) (hs : s ≤ m) :
    6*2^(m-3)+(2*s+7)*m+34 ≤ 2^m := by
  have h : (2*m+7)*m+34 ≤ 2^(m-2) := by
    clear hs
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k+1-2 = k-2+1 by omega,pow_succ]
      nlinarith
  have hh : 2^(m-2) = 2^(m-3)*2 := by rw [← pow_succ]; congr 1; omega
  have hh' : 2^m = 2^(m-3)*8 := by
    rw [show (8:ℕ)=2^3 by decide,← pow_add,Nat.sub_add_cancel (by omega : 3 ≤ m)]
  rw [hh] at h
  rw [hh']
  have := Nat.mul_le_mul_right m (show 2*s+7 ≤ 2*m+7 by omega)
  omega

theorem simultaneous_square_saving {S : Finset ℕ} {P : Finset (ℕ × ℕ)} {n L k : ℕ}
    (ho : Odd n) (hn : 2^L ≤ n) (hk : 6 ≤ k)
    (hscale : 2^(2^((2*k+3)*2^k+4)) ≤ L) (hi : S ⊆ Icc 1 L)
    (hf : ∀ i ∈ S, ∃ d : ℕ, d^2 ∣ n-2^i ∧ n-2^i ≤ L*2^(2^(2^k-3))*d^2)
    (hg : ∀ z ∈ P, z.1 ≤ z.2 ∧ z.2 ≤ L ∧ ∃ d : ℕ, d^2 ∣ n-dyadicSum z ∧
      n-dyadicSum z ≤ L^2*2^(2^(2^k-3))*d^2) :
    S.card*2^(2^(2^k-3)) ≤ L ∧ P.card*2^(2^(2^k-3)) ≤ L^2 := by
  have hm : 12 ≤ 2^k := (show 12 ≤ 2^6 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  have hs : 2*k ≤ 2^k := by
    clear hm hscale hf hg
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hm' : 6 ≤ 2^k := by omega
  exact ⟨amplified_single_square_saving ho hn hm' (enough_channels hk) hscale
    (rate_budget hm hs) hi hf,amplified_pair_square_saving ho hn hm' (enough_channels hk)
    hscale (rate_budget hm hs) hg⟩

private theorem bounded_single_row {S : Finset (ℕ × ℕ)} {n m p : ℕ} {j x : ℕ × ℕ → ℕ}
    (ho : Odd n) (hp : 0 < p) (hj : Set.InjOn j (S : Set (ℕ × ℕ)))
    (hf : ∀ z ∈ S, 1 ≤ j z ∧ m*(x z)^2+2^p+2^(j z) = n) : S.card ≤ 13 := by
  classical
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]; decide
  obtain ⟨u,hu,hmax⟩ := exists_max_image S j hS
  let L := j u
  let l := (L-1)/2
  let N := n-2^p
  have hN : 2^L ≤ N := by
    have := (hf u hu).2
    dsimp [L,N]
    omega
  have hodd : Odd N := by
    have hv : 2 ∣ (2:ℕ)^p := dvd_pow_self _ hp.ne'
    have hnp : 2^p ≤ n := by
      rw [← (hf u hu).2]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    dsimp [N]
    rw [Nat.odd_iff] at ho ⊢
    omega
  have hL : L ≤ 2*l+2 := by dsimp [l]; omega
  have hmap (z : ℕ × ℕ) (hz : z ∈ S) : j z ∈ Icc 1 L := mem_Icc.mpr ⟨(hf z hz).1,hmax z hz⟩
  by_cases hl : 3 ≤ l
  swap
  · have h := card_le_card_of_injOn j hmap hj
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    omega
  let A := S.filter fun z => 2 ≤ j z ∧ j z ≤ 2*l-2
  have ha : A ⊆ S := filter_subset ..
  have hed : (S \ A).card ≤ 5 := by
    let B := Icc 1 1 ∪ Icc (2*l-1) L
    have h : Set.MapsTo j ↑(S \ A) ↑B := by
      intro z hz
      obtain ⟨h,hh⟩ := mem_sdiff.mp hz
      have h1 := mem_Icc.mp (hmap z h)
      simp only [A,mem_filter,h,true_and] at hh
      change j z ∈ B
      simp only [B,mem_union,mem_Icc]
      omega
    refine (card_le_card_of_injOn j h (hj.mono (coe_subset.mpr sdiff_subset))).trans
      ((card_union_le ..).trans ?_)
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  let f := fun z => ((0:ℕ),j z)
  have hi : Set.InjOn f (A : Set (ℕ × ℕ)) :=
    fun _ hz _ hy h => hj (ha hz) (ha hy) (congrArg Prod.snd h)
  have hmid : A.card ≤ 8 := by
    rw [← card_image_of_injOn hi]
    have hr (z : ℕ × ℕ) (hz : z ∈ A.image f) :
        ∃ t : ℕ, z.1 = 0 ∧ 2 ≤ z.2 ∧ z.2 ≤ 2*l-2 ∧ m*t^2+dyadicSum z = N+1 := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hy',h1,h2⟩ := mem_filter.mp hy
      refine ⟨x y,rfl,h1,h2,?_⟩
      dsimp [N,f,dyadicSum]
      rw [← (hf y hy').2,add_right_comm (m*(x y)^2) (2^p),Nat.add_sub_cancel]
      ring
    choose! t ht using hr
    have h₀ : 2*l+1 ≤ L := by dsimp [l] at *; omega
    exact single_multiplicity (x:=t) (m:=m) hodd hl
      ((Nat.pow_le_pow_right (by decide) h₀).trans hN) ht
  have := card_sdiff_add_card_eq_card ha
  omega

theorem fixed_kernel_pair_count {S : Finset (ℕ × ℕ)} {n m L l h D w : ℕ} {x : ℕ × ℕ → ℕ}
    (ho : Odd n) (hn : 2^L ≤ n) (hl : 2*l+1 ≤ L) (hL : L ≤ 2*l+2)
    (hmin : 2*h ≤ l) (hmax : l ≤ D*h) (hs : 2*D+(w+1)*D^2 < h) (hw : 0 < w)
    (hf : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ L ∧ m*(x z)^2+dyadicSum z = n) :
    S.card ≤ pairNetCost l w D + (5*h+4)*13 := by
  classical
  let A := S.filter (pairCore l h)
  let B := S.filter fun z => z.1 < h+2
  let C := S.filter fun z => 2*l-4*h < z.2
  have hcov : S ⊆ A ∪ B ∪ C := by
    intro z hz
    have := (hf z hz).2.1
    simp only [A,B,C,mem_union,mem_filter,hz,true_and]
    dsimp [pairCore]
    omega
  have hA : A.card ≤ pairNetCost l w D := by
    apply pair_core_multiplicity (m:=m) (x:=x) ho
      ((Nat.pow_le_pow_right (by decide) hl).trans hn) hmin hmax hs hw
    intro z hz
    exact ⟨(mem_filter.mp hz).2,(hf z (mem_filter.mp hz).1).2.2.2⟩
  have hB : B.card ≤ (h+1)*13 := by
    rw [show h+1 = (Icc 1 (h+1)).card by rw [Nat.card_Icc,Nat.add_sub_cancel]]
    apply fibre_budget Prod.fst
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_Icc.mpr ⟨(hf z h1).1,by omega⟩
    intro i hi R hR hr
    apply bounded_single_row (m:=m) (x:=x) (j:=Prod.snd) ho (mem_Icc.mp hi).1
    · exact fun z hz y hy he => Prod.ext ((hr z hz).trans (hr y hy).symm) he
    intro z hz
    obtain ⟨h1,h2,_,he⟩ := hf z (mem_filter.mp (hR hz)).1
    exact ⟨h1.trans h2,by rw [← hr z hz,add_assoc]; exact he⟩
  let T := Icc (2*l-4*h+1) L
  have hC : C.card ≤ T.card*13 := by
    apply fibre_budget Prod.snd
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_Icc.mpr ⟨h2,(hf z h1).2.2.1⟩
    intro i hi R hR hr
    apply bounded_single_row (m:=m) (x:=x) (j:=Prod.fst) (p:=i) ho (by
      have := (mem_Icc.mp hi).1
      omega)
    · exact fun z hz y hy he => Prod.ext he ((hr z hz).trans (hr y hy).symm)
    intro z hz
    obtain ⟨h1,_,_,he⟩ := hf z (mem_filter.mp (hR hz)).1
    exact ⟨h1,by rw [← hr z hz,add_assoc,add_comm (2^z.2)]; exact he⟩
  have ht : T.card ≤ 4*h+2 := by dsimp [T]; rw [Nat.card_Icc]; omega
  have hmain := (card_le_card hcov).trans (card_union_le ..)
  have := card_union_le A B
  omega

private theorem floor_fifth {L : ℕ} (hL : 8^5 ≤ L) :
    ∃ D : ℕ, 8 ≤ D ∧ D^5 ≤ L ∧ L ≤ 2*D^5 := by
  let P := fun k : ℕ => k^5 ≤ L
  let D := Nat.findGreatest P L
  have h8 : 8 ≤ L := by omega
  have hd : 8 ≤ D := Nat.le_findGreatest h8 hL
  have hd' : D^5 ≤ L := Nat.findGreatest_spec (P:=P) h8 hL
  have hnext : L < (D+1)^5 := by
    by_contra! h
    have h' : D+1 ≤ L := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans h
    exact (Nat.lt_irrefl D) (Nat.le_findGreatest h' h)
  have h := Nat.pow_le_pow_left (show 8*(D+1) ≤ 9*D by omega) 5
  rw [mul_pow,mul_pow] at h
  exact ⟨D,hd,hd',by omega⟩

private theorem fifth_parameters {L D l : ℕ} (hD : 8 ≤ D)
    (h1 : D^5 ≤ L) (h2 : L ≤ 2*D^5) (hl : 2*l+1 ≤ L) (hL : L ≤ 2*l+2) :
    ∃ h w : ℕ, 2*h ≤ l ∧ l ≤ D*h ∧ 2*D+(w+1)*D^2 < h ∧ 0 < w ∧
      pairNetCost l w D + (5*h+4)*13 ≤ 128*D^4 := by
  let h := D^4+2*D+1
  let w := D^2-1
  have hD2 : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hD4 : 8*D ≤ D^4 := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) D
    rw [show D^4 = D^3*D by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hD5 : 8*D^4 ≤ D^5 := by
    rw [show D^5 = D*D^4 by ring]
    exact Nat.mul_le_mul_right _ hD
  have hmin : 2*h ≤ l := by dsimp [h]; omega
  have hmax : l ≤ D*h := by
    exact (show l ≤ D^5 by omega).trans (by
      rw [show D^5 = D*D^4 by ring]
      exact Nat.mul_le_mul_left _ (by dsimp [h]; omega))
  have hw : 0 < w := by dsimp [w]; omega
  have hs : 2*D+(w+1)*D^2 < h := by
    have he : w+1 = D^2 := Nat.sub_add_cancel (by omega)
    rw [he,← pow_add]
    change 2*D+D^4 < D^4+2*D+1
    omega
  have hquot : 2*l/w ≤ 4*D^3 := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ 2*D^5 := by omega
      _ = (D^2)*(2*D^3) := by ring
      _ ≤ (2*w)*(2*D^3) := Nat.mul_le_mul_right _ (by dsimp [w]; omega)
      _ = _ := by ring
  have hc : pairNetCost l w D ≤ 24*D^4 := by
    have h3 : D ≤ D^3 := Nat.le_self_pow (by decide) _
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    change 8*((2*l/w+1)*4*(D+1)) ≤ _
    calc
      _ = (2*l/w+1)*4*(8*(D+1)) := by ring
      _ ≤ (5*D^3)*4*(9*D) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = 180*D^4 := by ring
      _ ≤ _ := by omega
  refine ⟨h,w,hmin,hmax,hs,hw,?_⟩
  dsimp [h]
  omega

theorem fixed_kernel_pair_sublinear {S : Finset (ℕ × ℕ)} {n m L : ℕ}
    (ho : Odd n)
    (hf : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ L ∧
      ∃ x : ℕ, m*x^2+dyadicSum z = n) :
    S.card^5 ≤ 128^5*L^4 := by
  classical
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
    exact Nat.zero_le _
  have he (z : ℕ × ℕ) (hz : z ∈ S) := (hf z hz).2.2.2
  choose! x hx using he
  obtain ⟨u,hu,hmax⟩ := exists_max_image S Prod.snd hS
  let J := u.2
  have hJL : J ≤ L := (hf u hu).2.2.1
  have hn : 2^J ≤ n := by
    rw [← hx u hu]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  by_cases hJ : 8^5 ≤ J
  · obtain ⟨D,hD,h1,h2⟩ := floor_fifth hJ
    let l := (J-1)/2
    have hl : 2*l+1 ≤ J := by dsimp [l]; omega
    have hJ' : J ≤ 2*l+2 := by dsimp [l]; omega
    obtain ⟨h,w,hmin,hmax',hs,hw,hcost⟩ := fifth_parameters hD h1 h2 hl hJ'
    have hc := fixed_kernel_pair_count (m:=m) (x:=x) ho hn hl hJ' hmin hmax' hs hw
      (fun z h => ⟨(hf z h).1,(hf z h).2.1,hmax z h,hx z h⟩)
    calc
      _ ≤ (128*D^4)^5 := Nat.pow_le_pow_left (hc.trans hcost) _
      _ = 128^5*(D^5)^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h1.trans hJL) _)
  have hrow : S.card ≤ J*13 := by
    rw [← Nat.add_sub_cancel J 1,← Nat.card_Icc]
    apply fibre_budget Prod.fst
    · intro z hz
      obtain ⟨h1,h2,_⟩ := hf z hz
      exact mem_Icc.mpr ⟨h1,h2.trans (hmax z hz)⟩
    intro i hi R hR hr
    apply bounded_single_row (m:=m) (x:=x) (j:=Prod.snd) ho (mem_Icc.mp hi).1
    · exact fun z hz y hy he => Prod.ext ((hr z hz).trans (hr y hy).symm) he
    intro z hz
    obtain ⟨h1,h2,_⟩ := hf z (hR hz)
    exact ⟨h1.trans h2,by rw [← hr z hz,add_assoc]; exact hx z (hR hz)⟩
  calc
    _ ≤ (J*13)^5 := Nat.pow_le_pow_left hrow _
    _ = (J*13^5)*J^4 := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hJL _)

open Filter

theorem square_saving_scale (b : ℕ) : ∀ᶠ L : ℕ in atTop, ∃ m : ℕ,
    6 ≤ m ∧ 3*m*(m+1) ≤ 2^m ∧ 2^(2^((m+3)*m+4)) ≤ L ∧ 6*b+(2*m+7)*m+34 ≤ 2^m := by
  have h (m : ℕ) (hm : 9 ≤ m) : 4*(m+2)^2 ≤ 2^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ 2 k]; nlinarith
  let m := max 9 b
  have h9 : 9 ≤ m := le_max_left _ _
  have h6 : 6 ≤ m := by omega
  have hbm : b ≤ m := le_max_right _ _
  have hs : 3*m*(m+1) ≤ 2^m := by nlinarith [h m h9]
  have hb : 6*b+(2*m+7)*m+34 ≤ 2^m := by nlinarith [h m h9]
  exact eventually_atTop.mpr ⟨_,fun _ hL => ⟨m,h6,hs,hL,hb⟩⟩

theorem uniform_square_saving (b : ℕ) : ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n →
    (∀ S : Finset ℕ, S ⊆ Icc 1 L →
      (∀ i ∈ S, ∃ d : ℕ, d^2 ∣ n-2^i ∧ n-2^i ≤ L*2^b*d^2) → S.card*2^b ≤ L) ∧
    (∀ P : Finset (ℕ × ℕ), (∀ z ∈ P, z.1 ≤ z.2 ∧ z.2 ≤ L ∧ ∃ d : ℕ,
      d^2 ∣ n-dyadicSum z ∧ n-dyadicSum z ≤ L^2*2^b*d^2) → P.card*2^b ≤ L^2) := by
  filter_upwards [square_saving_scale b] with L h
  obtain ⟨m,h6,hs,hL,hb⟩ := h
  intro n ho hn
  exact ⟨fun _ => amplified_single_square_saving ho hn h6 hs hL hb,
    fun _ => amplified_pair_square_saving ho hn h6 hs hL hb⟩

end Erdos11

#print axioms Erdos11.weighted_lift
#print axioms Erdos11.quadratic_net_bound
#print axioms Erdos11.pair_box_count
#print axioms Erdos11.pair_core_multiplicity
#print axioms Erdos11.signed_kernel_sieve
#print axioms Erdos11.rectangular_kernel_sieve
#print axioms Erdos11.global_pair_net
#print axioms Erdos11.full_pair_square_saving
#print axioms Erdos11.amplified_pair_square_saving
#print axioms Erdos11.pair_indices_square_saving
#print axioms Erdos11.two_global_failure_cutoff
#print axioms Erdos11.full_single_square_saving
#print axioms Erdos11.amplified_single_square_saving
#print axioms Erdos11.amplified_one_failure_cutoff
#print axioms Erdos11.simultaneous_square_saving
#print axioms Erdos11.fixed_kernel_pair_count
#print axioms Erdos11.fixed_kernel_pair_sublinear
#print axioms Erdos11.square_saving_scale
#print axioms Erdos11.uniform_square_saving
