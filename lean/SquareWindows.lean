module

public import Erdos11
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
namespace Erdos11

private theorem small_root_gap {a d H : ℕ} (ha : H^3 ≤ a) (had : a < d)
    (hd : d ≤ a+H) :
    4*(H:ℝ)*(Real.sqrt d-Real.sqrt a)^2 ≤ 1 := by
  have hH : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have h₁ : (H:ℝ)^3 ≤ a := by exact_mod_cast ha
  have h₂ : (d:ℝ) ≤ a+H := by exact_mod_cast hd
  have h₃ : (a:ℝ) < d := by exact_mod_cast had
  have h₄ := Real.sqrt_lt_sqrt (by positivity) h₃
  have h₅ := Real.sq_sqrt (show 0 ≤ (a:ℝ) by positivity)
  have h₆ := Real.sq_sqrt (show 0 ≤ (d:ℝ) by positivity)
  have hu : 4*(H:ℝ)^3 ≤ (Real.sqrt d + Real.sqrt a)^2 := by
    nlinarith [Real.sqrt_nonneg (a:ℝ)]
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)^2 by positivity)
  calc
    _ = (4*(H:ℝ)^3) * (Real.sqrt d-Real.sqrt a)^2 := by ring
    _ ≤ (Real.sqrt d + Real.sqrt a)^2 * (Real.sqrt d-Real.sqrt a)^2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ = ((d:ℝ)-a)^2 := by rw [← mul_pow, ← sq_sub_sq, h₆,h₅]
    _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) _

private theorem int_zero_of_small {u : ℤ} (h₁ : -1 < (u:ℝ)) (h₂ : (u:ℝ) < 1) : u = 0 := by
  have h₃ : -1 < u := by exact_mod_cast h₁
  have h₄ : u < 1 := by exact_mod_cast h₂
  omega

private theorem no_close_square {u H : ℝ} {v w : ℤ} (hu : u^2 = (w:ℝ))
    (hH : 1 ≤ H) (hv₁ : -H ≤ (v:ℝ)) (hv₂ : (v:ℝ) ≤ H)
    (huv : u < (v:ℝ)) (hg : 4*H*((v:ℝ)-u) ≤ 1) : False := by
  let z := (v:ℝ)-u
  have hz : 0 < z := sub_pos.mpr huv
  change 4*H*z ≤ 1 at hg
  have hz' : z ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right hH hz.le]
  have he : ((w-v^2:ℤ):ℝ) = z^2 - 2*v*z := by
    push_cast
    rw [← hu]
    unfold z
    ring
  have heq : w-v^2 = 0 := by
    apply int_zero_of_small <;> rw [he]
    · nlinarith [mul_le_mul_of_nonneg_right hv₂ hz.le]
    · nlinarith [mul_le_mul_of_nonneg_right hv₁ hz.le]
  have hh : u^2 = (v:ℝ)^2 := by rw [hu,sub_eq_zero.mp heq,Int.cast_pow]
  have hh' : u = -(v:ℝ) := (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left huv.ne
  dsimp [z] at hz hz'
  have hv : v = 0 := int_zero_of_small (by linarith) (by linarith)
  rw [hv,Int.cast_zero] at hz hh'
  linarith

theorem near_two_nonsquare {a b H : ℕ} (ha : H^3 ≤ a) (hab : a < b)
    (hb : b ≤ a+H) {x : ℕ} : a*b ≠ x^2 := by
  intro he
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have h := small_root_gap ha hab hb
  have hp : (a:ℝ)*b = (x:ℝ)^2 := by exact_mod_cast he
  have hx : Real.sqrt a * Real.sqrt b = x := by
    rw [← Real.sqrt_mul (by positivity),hp,Real.sqrt_sq (by positivity)]
  have hr := Real.sqrt_lt_sqrt (by positivity) (show (a:ℝ) < b by exact_mod_cast hab)
  have hpos := sq_pos_of_pos (sub_pos.mpr hr)
  have heq : (((a:ℤ)+b-2*x:ℤ):ℝ) = (Real.sqrt b-Real.sqrt a)^2 := by
    push_cast
    nlinarith [Real.sq_sqrt (show 0 ≤ (a:ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity)]
  have hh : ((a:ℤ)+b-2*x:ℤ) = 0 := by
    apply int_zero_of_small <;> rw [heq] <;> nlinarith
  rw [hh,Int.cast_zero] at heq
  linarith

theorem near_four_nonsquare {a b c d H : ℕ} (ha : H^3 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ a+H)
    {x : ℕ} : a*b*c*d ≠ x^2 := by
  intro he
  let A := Real.sqrt (a:ℝ)
  let B := Real.sqrt (b:ℝ)
  let C := Real.sqrt (c:ℝ)
  let D := Real.sqrt (d:ℝ)
  let u := 2*(A*D-B*C)
  let v := (a:ℤ)+d-b-c
  let w := 4*((a:ℤ)*d+(b:ℤ)*c-2*x)
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have h : 4*(H:ℝ)*(D-A)^2 ≤ 1 := small_root_gap ha (by omega) hd
  have hp : (a:ℝ)*b*c*d = (x:ℝ)^2 := by exact_mod_cast he
  have hx : A*B*C*D = x := by
    dsimp only [A,B,C,D]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity),hp,Real.sqrt_sq (by positivity)]
  have hA : A^2 = a := Real.sq_sqrt (by positivity)
  have hB : B^2 = b := Real.sq_sqrt (by positivity)
  have hC : C^2 = c := Real.sq_sqrt (by positivity)
  have hD : D^2 = d := Real.sq_sqrt (by positivity)
  have huv : (v:ℝ)-u = (D-A)^2 - (C-B)^2 := by
    dsimp only [v,u]
    push_cast
    linarith only [hA,hB,hC,hD]
  have h₁ : A < B := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hab)
  have h₂ : B < C := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hbc)
  have h₃ : C < D := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hcd)
  have hsmall : u < (v:ℝ) := by nlinarith
  have hlarge : 4*(H:ℝ)*((v:ℝ)-u) ≤ 1 := by
    rw [huv]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)).trans h
  have hu : u^2 = (w:ℝ) := by
    calc
      _ = 4*(A^2*D^2+B^2*C^2-2*(A*B*C*D)) := by dsimp only [u]; ring
      _ = _ := by rw [hA,hD,hB,hC,hx]; dsimp only [w]; push_cast; rfl
  apply no_close_square hu hH _ _ hsmall hlarge
  · exact_mod_cast (show -(H:ℤ) ≤ v by dsimp only [v]; omega)
  · exact_mod_cast (show v ≤ (H:ℤ) by dsimp only [v]; omega)

private theorem four_sorted_pairs {N H a b c d x : ℕ} (hs : H^3 ≤ N)
    (ha : N ≤ a) (hb : b ≤ N+H) (hd : d ≤ N+H) (hab : a < b) (hcd : c < d)
    (hac : a < c) (hbc : b ≠ c) (hbd : b ≠ d) :
    a*b*c*d ≠ x^2 := by
  intro he
  rcases hbc.lt_or_gt with h|h
  · exact near_four_nonsquare (hs.trans ha) hab h hcd (by omega) he
  rcases hbd.lt_or_gt with h'|h'
  · apply near_four_nonsquare (hs.trans ha) hac h h' (show d ≤ a+H by omega) (x:=x)
    rw [← he]; ring
  apply near_four_nonsquare (hs.trans ha) hac hcd h' (show b ≤ a+H by omega) (x:=x)
  rw [← he]; ring

private theorem four_two_pairs {N H a b c d x : ℕ} (hs : H^3 ≤ N)
    (ha : N ≤ a) (hb : b ≤ N+H) (hc : N ≤ c) (hd : d ≤ N+H)
    (hab : a < b) (hcd : c < d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    a*b*c*d ≠ x^2 := by
  intro he
  rcases hac.lt_or_gt with h|h
  · exact four_sorted_pairs hs ha hb hd hab hcd h hbc hbd he
  apply four_sorted_pairs hs hc hd hb hcd hab h had.symm hbd.symm (x:=x)
  rw [← he]; ring

theorem short_four_nonsquare {N H a b c d x : ℕ} (hs : H^3 ≤ N)
    (ha : a ∈ Icc N (N+H)) (hb : b ∈ Icc N (N+H))
    (hc : c ∈ Icc N (N+H)) (hd : d ∈ Icc N (N+H))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a*b*c*d ≠ x^2 := by
  intro he
  obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
  obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
  obtain ⟨hc1,hc2⟩ := mem_Icc.mp hc
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  rcases hab.lt_or_gt with h|h <;> rcases hcd.lt_or_gt with h'|h'
  · exact four_two_pairs hs ha1 hb2 hc1 hd2 h h' hac had hbc hbd he
  · apply four_two_pairs hs ha1 hb2 hd1 hc2 h h' had hac hbd hbc (x:=x)
    rw [← he]; ring
  · apply four_two_pairs hs hb1 ha2 hc1 hd2 h h' hbc hbd hac had (x:=x)
    rw [← he]; ring
  apply four_two_pairs hs hb1 ha2 hd1 hc2 h h' hbd hbc had hac (x:=x)
  rw [← he]; ring

private theorem unique_cell {S : Finset ℕ} {N H : ℕ} (hs : H^3 ≤ N)
    (hi : S ⊆ Icc N (N+H)) (u v r : ℕ → ℕ)
    (hf : ∀ a ∈ S, a = u a * v a * (r a)^2)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hu : u a = u b) (hv : v a = v b) : a = b := by
  have he : a*b = (u b*v b*r a*r b)^2 := by
    calc
      _ = (u a * v a * (r a)^2) * (u b * v b * (r b)^2) := congrArg₂ (· * ·) (hf a ha) (hf b hb)
      _ = _ := by rw [hu,hv]; ring
  obtain ⟨ha1,ha2⟩ := mem_Icc.mp (hi ha)
  obtain ⟨hb1,hb2⟩ := mem_Icc.mp (hi hb)
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (near_two_nonsquare (hs.trans ha1) h (by omega) he)
  · exact h
  rw [mul_comm a b] at he
  exact False.elim (near_two_nonsquare (hs.trans hb1) h (by omega) he)

private theorem unique_pair {S : Finset ℕ} {N H : ℕ} (hs : H^3 ≤ N)
    (hi : S ⊆ Icc N (N+H)) (u v r : ℕ → ℕ)
    (hf : ∀ a ∈ S, a = u a * v a * (r a)^2)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d) (hv : v a = v b) (hw : v c = v d)
    (hu : u a = u c) (ht : u b = u d) : a = c ∧ b = d := by
  by_cases h : v a = v c
  · exact ⟨unique_cell hs hi u v r hf ha hc hu h,
      unique_cell hs hi u v r hf hb hd ht (by rw [← hv,h,hw])⟩
  have he : a*b*c*d = (u c*u d*v b*v d*r a*r b*r c*r d)^2 := by
    calc
      _ = (u a*v a*(r a)^2)*(u b*v b*(r b)^2)*(u c*v c*(r c)^2)*(u d*v d*(r d)^2) :=
        congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hf a ha) (hf b hb))
          (hf c hc)) (hf d hd)
      _ = _ := by rw [hu,ht,hv,hw]; ring
  have hh (x y : ℕ) (hx : v x = v a) (hy : v y = v c) : x ≠ y :=
    fun hxy => h (by rw [← hx,hxy,hy])
  exact False.elim (short_four_nonsquare hs (hi ha) (hi hb) (hi hc) (hi hd) hab
    (hh a c rfl rfl) (hh a d rfl hw.symm) (hh b c hv.symm rfl) (hh b d hv.symm hw.symm) hcd he)

private def fibreSize (S : Finset ℕ) (v : ℕ → ℕ) (j : ℕ) :=
  (S.filter (fun x => v x = j)).card

def kernelGridUnique (S : Finset ℕ) (u v : ℕ → ℕ) : Prop :=
  ∀ ⦃a b c d : ℕ⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a ≠ b → c ≠ d →
    v a = v b → v c = v d → u a = u c → u b = u d → a = c ∧ b = d

private theorem column_second (S T : Finset ℕ) {U : ℕ}
    (u v : ℕ → ℕ) (huv : kernelGridUnique S u v)
    (hu : ∀ a ∈ S, v a ∈ T → u a ∈ Icc 1 U) :
    (∑ j ∈ T, (fibreSize S v j)^2) ≤ (∑ j ∈ T, fibreSize S v j) + U^2 := by
  let A := fun j => S.filter (fun x => v x = j)
  let E := fun j => (A j).offDiag
  have he (j : ℕ) (z : ℕ × ℕ) (h : z ∈ E j) :
      z.1 ∈ S ∧ z.2 ∈ S ∧ z.1 ≠ z.2 ∧ v z.1 = j ∧ v z.2 = j := by
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1,hne,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  have hd : (T:Set ℕ).PairwiseDisjoint E := by
    intro i _ j _ h
    exact disjoint_left.mpr fun z hz hw => h ((he i z hz).2.2.2.1.symm.trans (he j z hw).2.2.2.1)
  have hcard : (T.biUnion E).card ≤ (Icc 1 U ×ˢ Icc 1 U).card := by
    refine card_le_card_of_injOn (fun z => (u z.1,u z.2)) ?_ ?_
    · intro z hz
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hz
      obtain ⟨h1,h2,_,he1,he2⟩ := he _ _ h
      exact mem_product.mpr ⟨hu _ h1 (he1.symm ▸ hj),hu _ h2 (he2.symm ▸ hj)⟩
    intro z hz w hw hzw
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨k,_,h'⟩ := mem_biUnion.mp hw
    obtain ⟨ha,hb,hab,ha',hb'⟩ := he _ _ h
    obtain ⟨hc,hd,hcd,hc',hd'⟩ := he _ _ h'
    obtain ⟨ha'',hb''⟩ := huv ha hb hc hd hab hcd
      (ha'.trans hb'.symm) (hc'.trans hd'.symm) (congrArg Prod.fst hzw) (congrArg Prod.snd hzw)
    exact Prod.ext ha'' hb''
  rw [card_biUnion hd,card_product,Nat.card_Icc,Nat.add_sub_cancel,← pow_two] at hcard
  refine le_trans ?_ (Nat.add_le_add_left hcard _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  change (A j).card^2 ≤ (A j).card + (A j).offDiag.card
  rw [offDiag_card,pow_two]
  omega

private theorem column_bound (S T : Finset ℕ) {U : ℕ} (v : ℕ → ℕ)
    (hc : (∑ j ∈ T, (fibreSize S v j)^2) ≤ (∑ j ∈ T, fibreSize S v j) + U^2) :
    (∑ j ∈ T, fibreSize S v j) ≤ T.card + U^2 := by
  have hh : 2*(∑ j ∈ T, fibreSize S v j) ≤ (∑ j ∈ T, (fibreSize S v j)^2) + T.card := by
    have hone : ∑ _j ∈ T, (1:ℕ) = T.card := by simp
    rw [mul_sum, ← hone,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    nlinarith
  omega

private theorem small_columns (S : Finset ℕ) (v : ℕ → ℕ) (t : ℕ)
    (hc : (∑ j ∈ Icc 1 (t^4), (fibreSize S v j)^2) ≤
      (∑ j ∈ Icc 1 (t^4), fibreSize S v j) + (t^3)^2) :
    (∑ j ∈ Icc 1 (t^4), fibreSize S v j) ≤ t^4+t^5 := by
  let n := ∑ j ∈ Icc 1 (t^4), fibreSize S v j
  have hh := sum_mul_sq_le_sq_mul_sq (Icc 1 (t^4)) (fun _ => (1:ℕ)) (fibreSize S v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hnn : n^2 ≤ t^4 * (n+(t^3)^2) := hh.trans (Nat.mul_le_mul_left _ hc)
  change n ≤ _
  by_contra! h
  have hmul := Nat.mul_lt_mul_of_lt_of_lt (show t^5 < n by omega) (show t^5 < n-t^4 by omega)
  have he := Nat.sub_add_cancel (show t^4 ≤ n by omega)
  nlinarith [congrArg (fun z => n*z) he]

private theorem split_kernel {m t : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hb : m ≤ t^6) :
    ∃ u v : ℕ, m = u*v ∧ 1 ≤ u ∧ 1 ≤ v ∧
      (u ≤ t^3 ∧ v ≤ t^4 ∨ u ≤ t^2 ∧ t^4 < v ∧ v ≤ t^6 ∧ v.Prime) := by
  by_cases hsmall : m ≤ t^2
  · exact ⟨m,1,by simp,hm,le_rfl,Or.inl
      ⟨hsmall.trans (Nat.pow_le_pow_right ht (by decide)),Nat.one_le_pow _ _ ht⟩⟩
  have hex : ∃ d : ℕ, t^2 ≤ d ∧ d ∣ m := ⟨m,by omega,dvd_refl _⟩
  let d := Nat.find hex
  obtain ⟨hd,hdm⟩ : t^2 ≤ d ∧ d ∣ m := Nat.find_spec hex
  obtain ⟨a,ha⟩ := hdm
  have hd1 : 1 ≤ d := (Nat.one_le_pow _ _ ht).trans hd
  have ha1 : 1 ≤ a := by
    by_contra! hh
    rw [show a=0 by omega,mul_zero] at ha
    omega
  have hd6 : d ≤ t^6 := (Nat.le_of_dvd hm (show d ∣ m from ⟨_,ha⟩)).trans hb
  have ha4 : a ≤ t^4 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    rw [← pow_add]
    exact (Nat.mul_le_mul_right a hd).trans (ha.ge.trans hb)
  by_cases h : d ≤ t^4
  · by_cases h' : d ≤ t^3
    · exact ⟨d,a,ha,hd1,ha1,Or.inl ⟨h',ha4⟩⟩
    have ha3 : a ≤ t^3 := by
      by_contra! hh
      have hlt := Nat.mul_lt_mul_of_lt_of_lt (show t^3 < d by omega) hh
      rw [← pow_add,← ha] at hlt
      exact hb.not_gt hlt
    exact ⟨a,d,ha.trans (mul_comm ..),ha1,hd1,Or.inl ⟨ha3,h⟩⟩
  have hd4 : t^4 < d := lt_of_not_ge h
  have ha2 : a ≤ t^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^4 by positivity)
    rw [← pow_add]
    exact (Nat.mul_le_mul_right a hd4.le).trans (ha.ge.trans hb)
  refine ⟨a,d,ha.trans (mul_comm ..),ha1,hd1,Or.inr ⟨ha2,hd4,hd6,?_⟩⟩
  by_contra hn
  have hd2 : 2 ≤ d := (Nat.one_le_pow 4 t ht).trans_lt hd4
  obtain ⟨x,y,hx,hy,hxy⟩ := (Nat.not_prime_iff_exists_mul_eq hd2).mp hn
  have hmin (b : ℕ) (hbd : b ∣ d) (hbl : b < d) : b < t^2 := by
    by_contra! hh
    exact Nat.find_min hex hbl ⟨hh,hbd.trans ⟨_,ha⟩⟩
  have hx2 := hmin x ⟨y,hxy.symm⟩ hx
  have hy2 := hmin y ⟨x,hxy.symm.trans (mul_comm ..)⟩ hy
  have hlt := Nat.mul_lt_mul_of_lt_of_lt hx2 hy2
  rw [hxy, ← pow_add] at hlt
  exact hd4.not_ge hlt.le

theorem bounded_kernel_grid {S : Finset ℕ} {t : ℕ} (ht : 1 ≤ t) (R : ℕ → Prop)
    (hrep : ∀ x ∈ S, ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ x = m*r^2 ∧ R r)
    (huniq : ∀ u v r : ℕ → ℕ, (∀ a ∈ S, a = u a * v a * (r a)^2 ∧ R (r a)) →
      kernelGridUnique S u v) :
    S.card ≤ ((Icc (t^4+1) (t^6)).filter Nat.Prime).card + t^5 + 2*t^4 := by
  classical
  have h (a : ℕ) (hh : a ∈ S) : ∃ u v r : ℕ, (a = u*v*r^2 ∧ R r) ∧ 1 ≤ u ∧ 1 ≤ v ∧
      (u ≤ t^3 ∧ v ≤ t^4 ∨ u ≤ t^2 ∧ t^4 < v ∧ v ≤ t^6 ∧ v.Prime) := by
    obtain ⟨m,r,hm,hb,he,hr⟩ := hrep a hh
    obtain ⟨u,v,hf,h1,h2,h3⟩ := split_kernel ht hm hb
    exact ⟨u,v,r,by rw [← hf]; exact ⟨he,hr⟩,h1,h2,h3⟩
  let u := fun a => if h' : a ∈ S then (h a h').choose else 0
  let v := fun a => if h' : a ∈ S then (h a h').choose_spec.choose else 0
  let r := fun a => if h' : a ∈ S then (h a h').choose_spec.choose_spec.choose else 0
  have hh (a : ℕ) (ha : a ∈ S) : (a = u a*v a*(r a)^2 ∧ R (r a)) ∧ 1 ≤ u a ∧ 1 ≤ v a ∧
      (u a ≤ t^3 ∧ v a ≤ t^4 ∨ u a ≤ t^2 ∧ t^4 < v a ∧ v a ≤ t^6 ∧ (v a).Prime) := by
    dsimp [u,v,r]
    rw [dite_eq_left ha,dite_eq_left ha,dite_eq_left ha]
    exact (h a ha).choose_spec.choose_spec.choose_spec
  let P := (Icc (t^4+1) (t^6)).filter Nat.Prime
  let T := Icc 1 (t^4)
  have hp : ∀ a ∈ S, v a ∈ T ∪ P := by
    intro a ha
    obtain ⟨_,_,hv,⟨_,h'⟩|⟨_,h',h2,h3⟩⟩ := hh a ha
    · exact mem_union_left _ (mem_Icc.mpr ⟨hv,h'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h',h2⟩,h3⟩)
  have hd : Disjoint T P := by
    apply disjoint_left.mpr
    intro p hp h
    have h1 := (mem_Icc.mp hp).2
    have h2 := (mem_Icc.mp (mem_filter.mp h).1).1
    omega
  have hsum : (∑ j ∈ T, fibreSize S v j) + (∑ j ∈ P, fibreSize S v j) = S.card := by
    unfold fibreSize
    rw [← sum_union hd,sum_card_fiberwise_eq_card_filter,filter_true_of_mem hp]
  have ht' : (∑ j ∈ T, fibreSize S v j) ≤ t^4+t^5 := by
    apply small_columns S v t
    apply column_second S T u v (huniq u v r (fun a h => (hh a h).1))
    intro a ha h'
    obtain ⟨_,h1,_,h2⟩ := hh a ha
    refine mem_Icc.mpr ⟨h1,?_⟩
    exact h2.elim (fun h => h.1) (fun h => h.1.trans (Nat.pow_le_pow_right ht (by decide)))
  have hp' : (∑ j ∈ P, fibreSize S v j) ≤ P.card + t^4 := by
    rw [show t^4 = (t^2)^2 by ring]
    apply column_bound
    apply column_second S P u v (huniq u v r (fun a h => (hh a h).1))
    intro a ha h'
    have h0 := (mem_Icc.mp (mem_filter.mp h').1).1
    obtain ⟨_,h1,_,h2⟩ := hh a ha
    refine mem_Icc.mpr ⟨h1,?_⟩
    exact h2.elim (fun h => False.elim ((not_lt_of_ge h.2) h0)) (fun h => h.1)
  change S.card ≤ P.card + t^5 + 2*t^4
  omega

theorem short_kernel_count {S : Finset ℕ} {N H t : ℕ} (hs : H^3 ≤ N)
    (hi : S ⊆ Icc N (N+H)) (ht : 1 ≤ t)
    (hrep : ∀ x ∈ S, ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ x = m*r^2) :
    S.card ≤ ((Icc (t^4+1) (t^6)).filter Nat.Prime).card + t^5 + 2*t^4 := by
  refine bounded_kernel_grid ht (fun _ => True) ?_ ?_
  · intro a ha
    obtain ⟨m,r,h1,h2,he⟩ := hrep a ha
    exact ⟨m,r,h1,h2,he,trivial⟩
  intro u v r hr a b c d ha hb hc hd hab hcd hv hw hu ht'
  exact unique_pair hs hi u v r (fun z hz => (hr z hz).1) ha hb hc hd hab hcd hv hw hu ht'

def largeSquareCost (t : ℕ) : ℕ :=
  ((Icc (t^4+1) (t^6)).filter Nat.Prime).card + t^5 + 2*t^4

def blockedBelow (t x : ℕ) : Prop :=
  (∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p^2 ∣ x) ∧ ∀ d : ℕ, d^2 ∣ x → t^6 * d^2 < x

theorem many_below_cutoff {ι : Type*} (S : Finset ι) (f : ι → ℕ) {n H t : ℕ}
    (hn : Odd n) (hsize : H^3 + H ≤ n) (hH : 1 ≤ H) (ht : 1 ≤ t)
    (hev : ∀ i ∈ S, Even (f i)) (hsmall : ∀ i ∈ S, f i ≤ H)
    (hinj : Set.InjOn f (S : Set ι)) (hfail : ∀ i ∈ S, ¬ Squarefree (n-f i)) :
    ∃ G ⊆ S, S.card ≤ G.card + largeSquareCost t ∧
      ∀ i ∈ G, blockedBelow t (n-f i) := by
  classical
  let A := S.filter (fun i => ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ n-f i = m*r^2)
  let g := fun i => n-f i
  have hs : A ⊆ S := filter_subset _ _
  have hi (i : ι) (h : i ∈ A) : g i ∈ Icc (n-H) (n-H+H) :=
    mem_Icc.mpr (by dsimp [g]; have := hsmall i (hs h); omega)
  have hg : Set.InjOn g (A : Set ι) := by
    intro i hi j hj he
    apply hinj (hs hi) (hs hj)
    dsimp [g] at he
    have h1 := hsmall i (hs hi)
    have h2 := hsmall j (hs hj)
    omega
  have ha : A.card ≤ largeSquareCost t := by
    rw [← card_image_of_injOn hg]
    refine short_kernel_count (N:=n-H) (H:=H) (by omega) ?_ ht ?_
    · intro x hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp hx
      exact hi i h
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h).2
  refine ⟨S \ A,sdiff_subset,?_,?_⟩
  · have hh := card_sdiff_add_card_eq_card hs
    omega
  intro i h
  obtain ⟨hi,hnot⟩ := mem_sdiff.mp h
  have hx := hsmall i hi
  have hx' : 0 < n-f i := by have := Nat.one_le_pow 3 H hH; omega
  constructor
  · have hh := hfail i hi
    rw [Nat.squarefree_iff_prime_squarefree] at hh
    push Not at hh
    obtain ⟨p,hp,hd⟩ := hh
    refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa only [pow_two]⟩
    rintro rfl
    have := (hev i hi).two_dvd
    rw [Nat.odd_iff] at hn
    omega
  intro d hd
  obtain ⟨m,hm⟩ := hd
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hx')
  have hd' : 0 < d^2 := Nat.pos_of_mul_pos_right (hm ▸ hx')
  have hmt : t^6 < m := by
    by_contra! he
    exact hnot (mem_filter.mpr ⟨hi,m,d,hm',he,hm.trans (mul_comm ..)⟩)
  rw [hm,mul_comm (d^2)]
  exact Nat.mul_lt_mul_of_pos_right hmt hd'

theorem one_failure_cutoff {n k t : ℕ} (hn : Odd n) (hsize : (2^k)^3+2^k ≤ n)
    (ht : 1 ≤ t) (hno : ¬One n) :
    ∃ G ⊆ range k, k ≤ G.card + largeSquareCost t ∧
      ∀ i ∈ G, blockedBelow t (n-2^(i+1)) := by
  let f := fun i : ℕ => (2:ℕ)^(i+1)
  have he (i : ℕ) (_ : i ∈ range k) : Even (f i) :=
    even_iff_two_dvd.mpr (dvd_pow_self _ (Nat.succ_ne_zero _))
  have hle (i : ℕ) (hi : i ∈ range k) : f i ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (mem_range.mp hi)
  have hi : Set.InjOn f (range k : Set ℕ) := by
    intro i _ j _ he
    have := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective he
    omega
  have hf (i : ℕ) (hi : i ∈ range k) : ¬Squarefree (n-f i) := by
    intro h
    have h1 := hle i hi
    exact hno ⟨_,i+1,h,(Nat.sub_add_cancel (show f i ≤ n by omega)).symm⟩
  simpa only [card_range] using
    many_below_cutoff (range k) f hn hsize (Nat.two_pow_pos k) ht he hle hi hf

def pairIndices (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k ×ˢ range k).filter (fun z => z.1 < z.2)

def pairShift (z : ℕ × ℕ) : ℕ := 2^(z.1+1)+2^(z.2+1)

theorem pairIndices_card (k : ℕ) : (pairIndices k).card = k*(k-1)/2 := by
  have hsum := sum_card_fiberwise_eq_card_filter (pairIndices k) (range k) Prod.snd
  rw [filter_true_of_mem (by intro z h; exact (mem_product.mp (mem_filter.mp h).1).2)] at hsum
  rw [← hsum, ← sum_range_id]
  refine sum_congr rfl ?_
  intro j hj
  let A := (pairIndices k).filter (fun z => z.2 = j)
  have h : A = (range j) ×ˢ ({j}:Finset ℕ) := by
    ext z
    simp only [A,pairIndices,mem_filter,mem_product,mem_singleton,mem_range]
    have := mem_range.mp hj
    omega
  change A.card = j
  rw [h,card_product,card_singleton,card_range,mul_one]

private theorem pairShift_bounds {k : ℕ} {z : ℕ × ℕ} (hz : z ∈ pairIndices k) :
    2^(z.2+1) < pairShift z ∧ pairShift z ≤ 2^(z.2+2) ∧ z.2+2 ≤ k+1 := by
  have h := mem_filter.mp hz
  have hl := mem_range.mp (mem_product.mp h.1).2
  have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.succ_le_succ h.2.le)
  have hp := Nat.two_pow_pos (z.1+1)
  unfold pairShift
  rw [pow_succ 2 (z.2+1)]
  omega

private theorem pair_ordered_injective {a b : ℕ × ℕ} (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2)
    (he : pairShift a = pairShift b) : a = b := by
  have hl (u v : ℕ × ℕ) (hu : u.1 ≤ u.2) (hlt : u.2 < v.2) : pairShift u < pairShift v := by
    have h1 : 2^(u.1+1) ≤ (2:ℕ)^(u.2+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2^(u.2+1+1) ≤ (2:ℕ)^(v.2+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h2
    have := Nat.two_pow_pos (v.1+1)
    unfold pairShift
    omega
  have he2 : a.2 = b.2 := le_antisymm (le_of_not_gt (fun h => he.not_gt (hl _ _ hb h)))
    (le_of_not_gt (fun h => he.not_lt (hl _ _ ha h)))
  unfold pairShift at he
  rw [he2] at he
  have h := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective (Nat.add_right_cancel he)
  exact Prod.ext (Nat.add_right_cancel h) he2

theorem pair_image_card (U : Finset (ℕ × ℕ)) : U.card ≤ 2*(U.image pairShift).card := by
  let g (z : ℕ × ℕ) := (pairShift z, decide (z.1 ≤ z.2))
  have hi : Set.InjOn g U := by
    intro z _ w _ h
    have he := congrArg Prod.fst h
    have hh := congrArg Prod.snd h
    change pairShift z = pairShift w at he
    change decide (z.1 ≤ z.2) = decide (w.1 ≤ w.2) at hh
    by_cases h1 : z.1 ≤ z.2
    · exact pair_ordered_injective h1 (by simpa [h1] using hh.symm) he
    have h2 : w.2 < w.1 := by simpa [h1] using hh.symm
    have he' : pairShift z.swap = pairShift w.swap := by
      simpa only [pairShift,Prod.fst_swap,Prod.snd_swap,add_comm] using he
    exact Prod.swap_injective (pair_ordered_injective (le_of_not_ge h1) h2.le he')
  have hm : Set.MapsTo g U ((U.image pairShift) ×ˢ (univ : Finset Bool) : Finset _) :=
    fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩
  simpa [card_product,mul_comm] using card_le_card_of_injOn g hm hi

#print axioms Erdos11.pair_image_card

private theorem pairShift_inj (k : ℕ) : Set.InjOn pairShift (pairIndices k : Set (ℕ × ℕ)) := by
  intro z hz w hw he
  exact pair_ordered_injective (mem_filter.mp hz).2.le (mem_filter.mp hw).2.le he

theorem two_failure_cutoff {n k t : ℕ} (hn : Odd n) (hsize : (2^(k+1))^3+2^(k+1) ≤ n)
    (ht : 1 ≤ t) (hno : ¬Two n) :
    ∃ G ⊆ pairIndices k, k*(k-1)/2 ≤ G.card + largeSquareCost t ∧
      ∀ z ∈ G, blockedBelow t (n-pairShift z) := by
  have he (z : ℕ × ℕ) (_ : z ∈ pairIndices k) : Even (pairShift z) :=
    even_iff_two_dvd.mpr (dvd_add (dvd_pow_self _ (Nat.succ_ne_zero _))
      (dvd_pow_self _ (Nat.succ_ne_zero _)))
  have hle (z : ℕ × ℕ) (hz : z ∈ pairIndices k) : pairShift z ≤ 2^(k+1) := by
    obtain ⟨_,h,h'⟩ := pairShift_bounds hz
    exact h.trans (Nat.pow_le_pow_right (by decide) h')
  have hf (z : ℕ × ℕ) (hz : z ∈ pairIndices k) : ¬Squarefree (n-pairShift z) := by
    intro h
    have h1 := hle z hz
    refine hno ⟨_,z.1+1,z.2+1,h,?_⟩
    rw [add_assoc]
    exact (Nat.sub_add_cancel (show pairShift z ≤ n by omega)).symm
  simpa only [pairIndices_card] using
    many_below_cutoff (pairIndices k) pairShift hn hsize (Nat.two_pow_pos _) ht he hle
      (pairShift_inj k) hf

private theorem misses_factorial {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ,hp.dvd_mul,not_or]
    exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hn,ih (by omega)⟩

private theorem divides_middle {p n : ℕ} (hp : p.Prime) (hn : n < p) (h : p ≤ n+n) :
    p ∣ n.centralBinom := by
  have hd := Nat.dvd_factorial hp.pos h
  rw [← Nat.add_choose_mul_factorial_mul_factorial, hp.dvd_mul, hp.dvd_mul] at hd
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
  exact (hd.resolve_right (misses_factorial hp hn)).resolve_right (misses_factorial hp hn)

private theorem large_prime_product {P : Finset ℕ} {n : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ n+n) : (∏ p ∈ P, p) ≤ 4^n := by
  have hd : (∏ p ∈ P, p) ∣ n.centralBinom := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hn ih =>
      obtain ⟨hpr,h1,h2⟩ := hp p (mem_insert_self ..)
      have hc : p.Coprime (∏ q ∈ P, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hpr (hp q (mem_insert_of_mem hq)).1).mpr
          (fun e => hn (e.symm ▸ hq))
      rw [prod_insert hn]
      exact hc.mul_dvd_of_dvd_of_dvd (divides_middle hpr h1 h2)
        (ih (fun q h => hp q (mem_insert_of_mem h)))
  exact (Nat.le_of_dvd (Nat.centralBinom_pos n) hd).trans (Nat.centralBinom_le_four_pow n)

theorem dyadic_product (m : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^m) :
    (∏ p ∈ P, p) ≤ 4^(2^m) := by
  induction m generalizing P with
  | zero =>
    have h : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hp',hle⟩ := hp p h
      exact hp'.one_lt.not_ge hle
    rw [h,prod_empty]
    decide
  | succ m ih =>
    rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ 2^m)]
    have h1 := ih (P.filter (fun p => p ≤ 2^m)) fun p h =>
      ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have h2 : (∏ p ∈ P.filter (fun p => ¬p ≤ 2^m), p) ≤ 4^(2^m) := by
      apply large_prime_product
      intro p h
      obtain ⟨hp',hgt⟩ := mem_filter.mp h
      obtain ⟨hpr,hle⟩ := hp p hp'
      rw [pow_succ,mul_two] at hle
      exact ⟨hpr,lt_of_not_ge hgt,hle⟩
    refine (Nat.mul_le_mul h1 h2).trans_eq ?_
    rw [← pow_add,pow_succ,mul_two]

private theorem four_mul_le_two_pow {k : ℕ} (hk : 5 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem dyadic_square_cost {k : ℕ} (hk : 5 ≤ k) :
    k*largeSquareCost (2^k) ≤ (2^k)^6 := by
  let t := (2:ℕ)^k
  let P := (Icc (t^4+1) (t^6)).filter Nat.Prime
  have h4 : 4*k ≤ t := four_mul_le_two_pow hk
  have hu : (t^4)^P.card ≤ 4^(t^6) := by
    have h1 : (t^4)^P.card ≤ ∏ p ∈ P, p := by
      rw [← prod_const]
      apply prod_le_prod
      intro p hp
      exact (Nat.le_succ _).trans (mem_Icc.mp (mem_filter.mp hp).1).1
    refine h1.trans ?_
    dsimp only [t]
    rw [← pow_mul]
    apply dyadic_product
    intro p hp
    obtain ⟨hh,hpr⟩ := mem_filter.mp hp
    rw [pow_mul]
    exact ⟨hpr,(mem_Icc.mp hh).2⟩
  have hcard : 2*(k*P.card) ≤ t^6 := by
    have he : ((2:ℕ)^k)^4 = 4^(2*k) := by
      rw [← pow_mul,show (4:ℕ)=2^2 by decide, ← pow_mul]
      congr 1
      omega
    change (((2:ℕ)^k)^4)^P.card ≤ 4^(t^6) at hu
    rw [he,←pow_mul,mul_assoc, Nat.pow_le_pow_iff_right (by decide : 1 < (4:ℕ))] at hu
    exact hu
  have hh : 2*(k*(t^5+2*t^4)) ≤ t^6 := by
    calc
      _ = (2*k)*(t+2)*t^4 := by ring
      _ ≤ (2*k)*(2*t)*t^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (4*k)*t^5 := by ring
      _ ≤ t*t^5 := Nat.mul_le_mul_right _ h4
      _ = _ := by ring
  change k*(P.card+t^5+2*t^4) ≤ t^6
  rw [add_assoc,mul_add]
  omega

theorem one_failure_log_cutoff {n b k : ℕ} (hn : Odd n) (hsize : (2^b)^3+2^b ≤ n)
    (hk : 5 ≤ k) (hno : ¬One n) :
    ∃ G ⊆ range b, k*b ≤ k*G.card + 2^(6*k) ∧
      ∀ i ∈ G, blockedBelow (2^k) (n-2^(i+1)) := by
  obtain ⟨G,hg,hc,hw⟩ := one_failure_cutoff hn hsize (Nat.two_pow_pos k) hno
  refine ⟨G,hg,?_,hw⟩
  have ha := Nat.mul_le_mul_left k hc
  rw [mul_add] at ha
  rw [mul_comm 6 k,pow_mul]
  exact ha.trans (Nat.add_le_add_left (dyadic_square_cost hk) _)

theorem two_failure_log_cutoff {n b k : ℕ} (hn : Odd n)
    (hsize : (2^(b+1))^3+2^(b+1) ≤ n) (hk : 5 ≤ k) (hno : ¬Two n) :
    ∃ G ⊆ pairIndices b, k*(b*(b-1)/2) ≤ k*G.card + 2^(6*k) ∧
      ∀ z ∈ G, blockedBelow (2^k) (n-pairShift z) := by
  obtain ⟨G,hg,hc,hw⟩ := two_failure_cutoff hn hsize (Nat.two_pow_pos k) hno
  refine ⟨G,hg,?_,hw⟩
  have ha := Nat.mul_le_mul_left k hc
  rw [mul_add] at ha
  rw [mul_comm 6 k,pow_mul]
  exact ha.trans (Nat.add_le_add_left (dyadic_square_cost hk) _)

private theorem cancel_even_part {k : ℕ} {q z w : ℤ} (hq : q ≠ 0)
    (h : q*(2:ℤ)^k ∣ z*w) (hw : ∃ v : ℤ, w = q*(2*v+1)) : (2:ℤ)^k ∣ z := by
  obtain ⟨v,rfl⟩ := hw
  rw [mul_left_comm z q, mul_dvd_mul_iff_left hq] at h
  have hc (m : ℕ) : IsCoprime ((2:ℤ)^m) (2*v+1) := by
    induction m with
    | zero => rw [pow_zero]; exact isCoprime_one_left
    | succ m ih => rw [pow_succ]; exact ih.mul_left ⟨-v,1,by ring⟩
  exact (hc k).dvd_of_dvd_mul_right h

private theorem scaled_pair_lower {a b x k D : ℕ} (hD : D = 8*2^k)
    (ha : Odd a) (hb : a ≡ b [MOD D]) (hx : x % 4 = a % 4) (he : a*b = x^2)
    (hp : 0 < (a:ℤ)+b-2*x) : (D:ℤ)^2 ≤ 4*((a:ℤ)+b-2*x) := by
  have hm : a ≡ b [MOD 8] := hb.of_dvd (hD ▸ dvd_mul_right ..)
  have hw : ∃ v : ℤ, (a:ℤ)+b+2*x = 4*(2*v+1) := by
    refine ⟨((a:ℤ)+b+2*x)/8,?_⟩
    rw [Nat.odd_iff] at ha
    change a % 8 = b % 8 at hm
    omega
  have he' : (a:ℤ)*b = (x:ℤ)^2 := by exact_mod_cast he
  have hf : (D:ℤ)^2 = 4*(2:ℤ)^(4+k*2) := by
    rw [hD,pow_add,pow_mul]
    push_cast
    ring
  have hd : 4*(2:ℤ)^(4+k*2) ∣ ((a:ℤ)+b-2*x)*((a:ℤ)+b+2*x) := by
    rw [← hf, show ((a:ℤ)+b-2*x)*((a:ℤ)+b+2*x) = ((b:ℤ)-a)^2 by linear_combination 4*he']
    obtain ⟨v,hv⟩ := hb.dvd
    rw [hv,mul_pow]
    exact dvd_mul_right ..
  rw [hf]
  exact mul_le_mul_of_nonneg_left (Int.le_of_dvd hp
    (cancel_even_part (by decide : (4:ℤ) ≠ 0) hd hw)) (by decide)

private theorem scaled_four_lower {a b c d x k D : ℕ} (hD : D = 8*2^k)
    (ha : Odd a) (hb : a ≡ b [MOD D]) (hc : a ≡ c [MOD D]) (hd : a ≡ d [MOD D])
    (hx : x % 4 = 1) (he : a*b*c*d = x^2)
    (hp : 4*((a:ℤ)*d+(b:ℤ)*c-2*x)-((a:ℤ)+d-b-c)^2 ≠ 0) :
    (D:ℤ)^3 ≤ 16*|4*((a:ℤ)*d+(b:ℤ)*c-2*x)-((a:ℤ)+d-b-c)^2| := by
  let L := 4*((a:ℤ)*d+(b:ℤ)*c)-((a:ℤ)+d-b-c)^2
  have h8 : 8 ∣ D := hD ▸ dvd_mul_right ..
  have hw : ∃ v : ℤ, L+8*x = 16*(2*v+1) := by
    obtain ⟨i,hi⟩ := (hb.of_dvd h8).dvd
    obtain ⟨j,hj⟩ := (hc.of_dvd h8).dvd
    obtain ⟨l,hl⟩ := (hd.of_dvd h8).dvd
    obtain ⟨s,hs⟩ : ∃ s : ℤ, (a:ℤ) = 2*s+1 := by
      rw [Nat.odd_iff] at ha
      exact ⟨(a:ℤ)/2,by omega⟩
    obtain ⟨u,hu⟩ : ∃ u : ℤ, (x:ℤ) = 4*u+1 := ⟨(x:ℤ)/4,by omega⟩
    refine ⟨s*(s+1)+a*(i+j+l)+8*i*j-2*(l-i-j)^2+u,?_⟩
    dsimp only [L]
    rw [show (b:ℤ) = a+8*i by omega,show (c:ℤ) = a+8*j by omega,
      show (d:ℤ) = a+8*l by omega,hs,hu]
    ring
  have hf : (D:ℤ)^3 = 16*(2:ℤ)^(5+k*3) := by
    rw [hD,pow_add,pow_mul]
    push_cast
    ring
  have he' : (a:ℤ)*b*c*d = (x:ℤ)^2 := by exact_mod_cast he
  have hv : (D:ℤ) ∣ (a:ℤ)+d-b-c := by
    rw [show (a:ℤ)+d-b-c = ((d:ℤ)-a)-((b:ℤ)-a)-((c:ℤ)-a) by ring]
    exact dvd_sub (dvd_sub hd.dvd hb.dvd) hc.dvd
  have heq : (L-8*x)*(L+8*x) =
      (((d:ℤ)-a)^2-((c:ℤ)-b)^2)^2-
        4*((a:ℤ)+d-b-c)*(((b:ℤ)+c)*((d:ℤ)-a)^2-((a:ℤ)+d)*((c:ℤ)-b)^2) := by
    dsimp only [L]
    linear_combination 64*he'
  have hpoly : 16*(2:ℤ)^(5+k*3) ∣ (L-8*x)*(L+8*x) := by
    rw [← hf,heq]
    obtain ⟨i,hi⟩ := hd.dvd
    obtain ⟨j,hj⟩ := (hb.symm.trans hc).dvd
    obtain ⟨l,hl⟩ := hv
    rw [hi,hj,hl]
    exact ⟨D*(i^2-j^2)^2-4*l*(((b:ℤ)+c)*i^2-((a:ℤ)+d)*j^2),by ring⟩
  rw [hf]
  have hid : 4*((a:ℤ)*d+(b:ℤ)*c-2*x)-((a:ℤ)+d-b-c)^2 = L-8*x := by dsimp [L]; ring
  rw [hid] at hp ⊢
  exact mul_le_mul_of_nonneg_left (Int.le_of_dvd (abs_pos.mpr hp)
    (by rw [← Int.natCast_natAbs,Int.dvd_natAbs]; exact cancel_even_part (by decide : (16:ℤ) ≠ 0) hpoly hw)) (by decide)

private theorem gap_estimate {a b H N : ℕ} (hs : N ≤ a) (h : a < b) (hb : b ≤ a+H) :
    (4*(N:ℝ)+H)*(Real.sqrt b-Real.sqrt a)^2 ≤ (H:ℝ)^2 := by
  have h₁ : (N:ℝ) ≤ a := by exact_mod_cast hs
  have h₂ : (b:ℝ) ≤ a+H := by exact_mod_cast hb
  have h₃ : (a:ℝ) < b := by exact_mod_cast h
  have h₄ := Real.sqrt_lt_sqrt (by positivity) h₃
  have h₅ := Real.sq_sqrt (show 0 ≤ (a:ℝ) by positivity)
  have h₆ := Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity)
  have hu : 4*(N:ℝ)+((b:ℝ)-a) ≤ (Real.sqrt b + Real.sqrt a)^2 := by
    nlinarith [Real.sqrt_nonneg (a:ℝ)]
  have hz : (Real.sqrt b-Real.sqrt a)^2 ≤ (b:ℝ)-a := by
    nlinarith [Real.sqrt_nonneg (a:ℝ)]
  have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.sqrt b-Real.sqrt a))
  rw [← mul_pow, ← sq_sub_sq, h₆,h₅] at hh
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ (H:ℝ)-((b:ℝ)-a) by linarith)]

theorem signed_pair_nonsquare {a b H N x k D : ℕ} (hD : D = 8*2^k)
    (hsize : H^2 < N*D^2) (hN : N ≤ a) (hab : a < b) (hH : b ≤ a+H)
    (ha : Odd a) (hb : a ≡ b [MOD D]) (hx : x%4 = a%4) : a*b ≠ x^2 := by
  intro he
  have hp : (a:ℝ)*b = (x:ℝ)^2 := by exact_mod_cast he
  have hx' : Real.sqrt a * Real.sqrt b = x := by
    rw [← Real.sqrt_mul (by positivity),hp,Real.sqrt_sq (by positivity)]
  have hr := Real.sqrt_lt_sqrt (by positivity) (show (a:ℝ) < b by exact_mod_cast hab)
  have hpos := sq_pos_of_pos (sub_pos.mpr hr)
  have heq : (((a:ℤ)+b-2*x:ℤ):ℝ) = (Real.sqrt b-Real.sqrt a)^2 := by
    push_cast
    nlinarith [Real.sq_sqrt (show 0 ≤ (a:ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity)]
  have hz : 0 < (a:ℤ)+b-2*x := by exact_mod_cast (hpos.trans_eq heq.symm)
  have hreal : (D:ℝ)^2 ≤ 4*(((a:ℤ)+b-2*x:ℤ):ℝ) := by
    exact_mod_cast scaled_pair_lower hD ha hb hx he hz
  rw [heq] at hreal
  have hsize' : (H:ℝ)^2 < N*(D:ℝ)^2 := by exact_mod_cast hsize
  nlinarith [gap_estimate hN hab hH, mul_le_mul_of_nonneg_left hreal
    (show 0 ≤ (N:ℝ) by positivity)]

private theorem rational_pair {p q x : ℕ} {v : ℤ}
    (he : p*q = x^2) (hv : v ≠ 0)
    (hs : 4*((p:ℤ)+q-2*x) = v^2) : ∃ z : ℕ, p = z^2 := by
  have he' : (p:ℤ)*q = (x:ℤ)^2 := by exact_mod_cast he
  have hsq : (2*((p:ℤ)-x))^2 = v^2*p := by
    linear_combination (p:ℤ)*hs - 4*he'
  have hv' : v ∣ 2*((p:ℤ)-x) := by
    rw [← Int.pow_dvd_pow_iff (by decide : 2 ≠ 0),hsq]
    exact dvd_mul_right ..
  obtain ⟨z,hz⟩ := hv'
  rw [hz,mul_pow] at hsq
  have hzz := mul_left_cancel₀ (pow_ne_zero 2 hv) hsq
  refine ⟨z.natAbs,?_⟩
  have hh := congrArg Int.natAbs hzz.symm
  rwa [Int.natAbs_natCast,Int.natAbs_pow] at hh

private theorem triangle_pair {a b c r s : ℕ} (ha : Odd a) (hb : a ≡ b [MOD 4])
    (hc : a ≡ c [MOD 4]) (hr : a*b = r^2) (hs : a*c = s^2)
    (hr' : r%4 ≠ a%4) (hs' : s%4 ≠ a%4) : ∃ t : ℕ, b*c = t^2 ∧ t%4 = b%4 := by
  have hsq : (r*s)^2 = a^2*(b*c) := by rw [mul_pow,← hr,← hs]; ring
  have hd : a ∣ r*s := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0),hsq]
    exact dvd_mul_right ..
  obtain ⟨t,ht⟩ := hd
  rw [ht,mul_pow] at hsq
  have h1 : Odd b := Nat.odd_iff.mpr (by
    change a%4 = b%4 at hb
    rw [Nat.odd_iff] at ha
    omega)
  have h2 : Odd c := Nat.odd_iff.mpr (by
    change a%4 = c%4 at hc
    rw [Nat.odd_iff] at ha
    omega)
  have hr0 : Odd r := Odd.of_dvd_nat (ha.mul h1) (hr.symm ▸ dvd_pow_self r (by decide))
  have hs0 : Odd s := Odd.of_dvd_nat (ha.mul h2) (hs.symm ▸ dvd_pow_self s (by decide))
  refine ⟨t,(Nat.mul_left_cancel (pow_pos ha.pos 2) hsq).symm,?_⟩
  have h := congrArg (fun z : ℕ => z%4) ht
  rw [Nat.mul_mod,Nat.mul_mod a t] at h
  rw [Nat.odd_iff] at ha hr0 hs0
  change a%4 = b%4 at hb
  rcases (show a%4 = 1 ∨ a%4 = 3 by omega) with e|e
  · rw [e,show r%4 = 3 by omega,show s%4 = 3 by omega] at h
    omega
  rw [e,show r%4 = 1 by omega,show s%4 = 1 by omega] at h
  omega

private theorem four_nonzero {a b c d H N M k x : ℕ} (hm : M = 8*2^k)
    (hsize : 8*H^3 ≤ N*M^3) (ha : N ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ a+H)
    (ha' : Odd a) (hb' : a ≡ b [MOD M]) (hc' : a ≡ c [MOD M])
    (he : a*b*c*d = x^2) :
    4*((a:ℤ)*d+(b:ℤ)*c-2*x)-((a:ℤ)+d-b-c)^2 ≠ 0 := by
  intro hz
  have hM : 4 ∣ M := hm ▸ dvd_mul_of_dvd_left (by decide : 4 ∣ 8) _
  have hMH : M ≤ H := by
    have hdv := (Nat.modEq_iff_dvd' hab.le).mp hb'
    have := Nat.le_of_dvd (by omega : 0 < b-a) hdv
    omega
  have h2 : H^2 < N*M^2 := by
    have hh : 0 < H^3 := Nat.pow_pos (by omega)
    apply Nat.lt_of_mul_lt_mul_right (a:=M)
    rw [mul_assoc N,← pow_succ]
    exact (Nat.mul_le_mul_left (H^2) hMH).trans_lt (by rw [← pow_succ]; norm_num; omega)
  obtain ⟨r,hr⟩ := rational_pair (p:=a*b) (q:=c*d) (x:=x)
    (v:=(a:ℤ)+b-c-d) (by rw [← mul_assoc]; exact he) (by omega)
    (by push_cast; linear_combination hz)
  obtain ⟨s,hs⟩ := rational_pair (p:=a*c) (q:=b*d) (x:=x)
    (v:=(a:ℤ)+c-b-d) (by rw [mul_assoc a b] at he; rw [← mul_assoc, mul_assoc a c, mul_comm c b]; exact he)
    (by omega) (by push_cast; linear_combination hz)
  obtain ⟨t,ht,ht'⟩ := triangle_pair ha' (hb'.of_dvd hM) (hc'.of_dvd hM) hr hs
    (fun h => signed_pair_nonsquare hm h2 ha hab (by omega) ha' hb' h hr)
    (fun h => signed_pair_nonsquare hm h2 ha (hab.trans hbc) (by omega) ha' hc' h hs)
  have hodd : Odd b := Nat.odd_iff.mpr (by
    have h := hb'.of_dvd (dvd_trans (by decide : 2 ∣ 4) hM)
    exact Eq.trans h.symm (Nat.odd_iff.mp ha'))
  exact signed_pair_nonsquare hm h2 (ha.trans hab.le) hbc (by omega)
    hodd (hb'.symm.trans hc') ht' ht

theorem absolute_four_nonsquare {a b c d H N M k x : ℕ} (hm : M = 8*2^k)
    (hsize : 8*H^3 ≤ N*M^3) (ha : N ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ a+H)
    (ha' : Odd a) (hb' : a ≡ b [MOD M]) (hc' : a ≡ c [MOD M]) (hd' : a ≡ d [MOD M])
    (hx' : x % 4 = 1) : a*b*c*d ≠ x^2 := by
  intro he
  let A := Real.sqrt (a:ℝ)
  let B := Real.sqrt (b:ℝ)
  let C := Real.sqrt (c:ℝ)
  let D := Real.sqrt (d:ℝ)
  let u := 2*(A*D-B*C)
  let v := (a:ℤ)+d-b-c
  let w := 4*((a:ℤ)*d+(b:ℤ)*c-2*x)
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have h : (4*(N:ℝ)+H)*(D-A)^2 ≤ (H:ℝ)^2 := gap_estimate ha (by omega) hd
  have hp : (a:ℝ)*b*c*d = (x:ℝ)^2 := by exact_mod_cast he
  have hx : A*B*C*D = x := by
    dsimp only [A,B,C,D]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity),hp,Real.sqrt_sq (by positivity)]
  have hA : A^2 = a := Real.sq_sqrt (by positivity)
  have hB : B^2 = b := Real.sq_sqrt (by positivity)
  have hC : C^2 = c := Real.sq_sqrt (by positivity)
  have hD : D^2 = d := Real.sq_sqrt (by positivity)
  have huv : (v:ℝ)-u = (D-A)^2 - (C-B)^2 := by
    dsimp only [v,u]
    push_cast
    linarith only [hA,hB,hC,hD]
  have h₁ : A < B := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hab)
  have h₂ : B < C := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hbc)
  have h₃ : C < D := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hcd)
  have hsmall : u < (v:ℝ) := by nlinarith
  have hlarge : (4*(N:ℝ)+H)*((v:ℝ)-u) ≤ (H:ℝ)^2 := by
    rw [huv]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)).trans h
  have hu : u^2 = (w:ℝ) := by
    calc
      _ = 4*(A^2*D^2+B^2*C^2-2*(A*B*C*D)) := by dsimp only [u]; ring
      _ = _ := by rw [hA,hD,hB,hC,hx]; dsimp only [w]; push_cast; rfl
  have hv₁ : -(H:ℝ) ≤ v := by exact_mod_cast (show -(H:ℤ) ≤ v by dsimp [v]; omega)
  have hv₂ : (v:ℝ) ≤ H := by exact_mod_cast (show v ≤ (H:ℤ) by dsimp [v]; omega)
  have hne : w-v^2 ≠ 0 := four_nonzero hm hsize ha hab hbc hcd hd ha' hb' hc' he
  have hlow : (M:ℝ)^3 ≤ 16*|((w-v^2:ℤ):ℝ)| := by
    have hh : (M:ℤ)^3 ≤ 16*|w-v^2| := scaled_four_lower hm ha' hb' hc' hd' hx' he hne
    exact_mod_cast hh
  rw [Int.cast_sub,Int.cast_pow,← hu] at hlow
  have hsize' : (8:ℝ)*H^3 ≤ (N:ℝ)*M^3 := by exact_mod_cast hsize
  let z := (v:ℝ)-u
  have hz : 0 < z := sub_pos.mpr hsmall
  have hupp : |u+v| ≤ 2*(H:ℝ)+z := abs_le.mpr ⟨by dsimp [z]; linarith,by dsimp [z]; linarith⟩
  have hbound : 4*(N:ℝ)*z ≤ (H:ℝ)^2-H*z := by dsimp [z]; linarith
  apply hsize'.not_gt
  calc
    _ ≤ N*(16*|u^2-(v:ℝ)^2|) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = 4*(4*(N:ℝ)*z)*|u+v| := by
      rw [abs_sub_comm,sq_sub_sq,abs_mul,abs_of_pos (sub_pos.mpr hsmall),add_comm (v:ℝ) u]
      dsimp [z]
      ring
    _ ≤ 4*((H:ℝ)^2-H*z)*(2*H+z) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hbound (by norm_num)) hupp (abs_nonneg _)
      exact mul_nonneg (by norm_num) ((show 0 ≤ 4*(N:ℝ)*z by positivity).trans hbound)
    _ = 8*(H:ℝ)^3-4*H*z*(H+z) := by ring
    _ < _ := sub_lt_self _ (by positivity)

private def noSignedFour (S : Finset ℕ) : Prop :=
  ∀ ⦃a b c d x : ℕ⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a < b → b < c → c < d → x % 4 = 1 → a*b*c*d ≠ x^2

private theorem first_outer {S : Finset ℕ} (h : noSignedFour S)
    {a b c d x : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hcd : c < d) (hac : a < c) (hbc : b ≠ c) (hbd : b ≠ d)
    (hx : x%4 = 1) : a*b*c*d ≠ x^2 := by
  intro he
  rcases hbc.lt_or_gt with e|e
  · exact h ha hb hc hd hab e hcd hx he
  rcases hbd.lt_or_gt with e'|e'
  · apply h ha hc hb hd hac e e' hx
    rw [← he]; ring
  apply h ha hc hd hb hac hcd e' hx
  rw [← he]; ring

private theorem sorted_signed {S : Finset ℕ} (h : noSignedFour S)
    {a b c d x : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hcd : c < d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hx : x%4 = 1) : a*b*c*d ≠ x^2 := by
  intro he
  rcases hac.lt_or_gt with e|e
  · exact first_outer h ha hb hc hd hab hcd e hbc hbd hx he
  apply first_outer h hc hd ha hb hcd hab e had.symm hbd.symm hx
  rw [← he]; ring

private theorem distinct_signed {S : Finset ℕ} (h : noSignedFour S)
    {a b c d x : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hx : x%4 = 1) : a*b*c*d ≠ x^2 := by
  intro he
  rcases hab.lt_or_gt with e|e <;> rcases hcd.lt_or_gt with e'|e'
  · exact sorted_signed h ha hb hc hd e e' hac had hbc hbd hx he
  · apply sorted_signed h ha hb hd hc e e' had hac hbd hbc hx
    rw [← he]; ring
  · apply sorted_signed h hb ha hc hd e e' hbc hbd hac had hx
    rw [← he]; ring
  apply sorted_signed h hb ha hd hc e e' hbd hbc had hac hx
  rw [← he]; ring

private theorem signed_grid {S : Finset ℕ}
    (hodd : ∀ a ∈ S, Odd a)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD 4])
    (hp : ∀ ⦃a b x : ℕ⦄, a ∈ S → b ∈ S → a < b → x%4 = a%4 → a*b ≠ x^2)
    (h4 : noSignedFour S) (s : ℕ) (u v r : ℕ → ℕ)
    (hf : ∀ a ∈ S, a = u a*v a*(r a)^2 ∧ r a % 4 = s) : kernelGridUnique S u v := by
  have hroot (a b c : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
      u a*v a*r b*r c ≡ a [MOD 4] := by
    have hr (z : ℕ) (hz : z ∈ S) : r z ≡ r a [MOD 4] :=
      (hf z hz).2.trans (hf a ha).2.symm
    rw [mul_assoc]
    have he : u a*v a*(r a*r a) = a := by rw [← pow_two]; exact (hf a ha).1.symm
    exact ((Nat.ModEq.refl _).mul ((hr b hb).mul (hr c hc))).trans
      (congrArg (fun t : ℕ => t % 4) he)
  have huq (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hu : u a = u b) (hv : v a = v b) :
      a = b := by
    have he : a*b = (u b*v b*r a*r b)^2 := by
      calc
        _ = (u a*v a*(r a)^2)*(u b*v b*(r b)^2) := congrArg₂ (· * ·) (hf a ha).1 (hf b hb).1
        _ = _ := by rw [hu,hv]; ring
    have hr := hroot b a b hb ha hb
    rcases lt_trichotomy a b with e|e|e
    · exact False.elim (hp ha hb e (hr.trans (hmod b hb a ha)) he)
    · exact e
    rw [mul_comm a b] at he
    exact False.elim (hp hb ha e hr he)
  intro a b c d ha hb hc hd hab hcd hv hw hu ht
  by_cases h : v a = v c
  · exact ⟨huq a c ha hc hu h,huq b d hb hd ht (by rw [← hv,h,hw])⟩
  let x := (u a*v a*r a*r b)*(u d*v d*r c*r d)
  have he : a*b*c*d = x^2 := by
    calc
      _ = (u a*v a*(r a)^2)*(u b*v b*(r b)^2)*(u c*v c*(r c)^2)*(u d*v d*(r d)^2) :=
        congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hf a ha).1 (hf b hb).1)
          (hf c hc).1) (hf d hd).1
      _ = _ := by dsimp [x]; rw [hu,ht,hv,hw]; ring
  have hh (j l : ℕ) (hj : v j = v a) (hl : v l = v c) : j ≠ l :=
    fun h' => h (by rw [← hj,h',hl])
  have hx : x % 4 = 1 := by
    have hxa : x ≡ a*a [MOD 4] :=
      (hroot a a b ha ha hb).mul ((hroot d c d hd hc hd).trans (hmod d hd a ha))
    have hodd' := Nat.odd_iff.mp (hodd a ha)
    change x % 4 = a*a % 4 at hxa
    rw [hxa,Nat.mul_mod]
    rcases (show a%4 = 1 ∨ a%4 = 3 by omega) with h|h <;> rw [h]
  exact False.elim (distinct_signed h4 ha hb hc hd hab (hh a c rfl rfl) (hh a d rfl hw.symm)
    (hh b c hv.symm rfl) (hh b d hv.symm hw.symm) hcd hx he)

theorem absolute_kernel_count {S : Finset ℕ} {N H M k t : ℕ} (hm : M = 8*2^k)
    (h3 : 8*H^3 ≤ N*M^3)
    (hi : S ⊆ Icc N (N+H)) (ho : ∀ a ∈ S, Odd a)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD M])
    (ht : 1 ≤ t) (hrep : ∀ x ∈ S, ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ x = m*r^2) :
    S.card ≤ 2*largeSquareCost t := by
  classical
  have hf (A : Finset ℕ) (s : ℕ) (ha : A ⊆ S)
      (h : ∀ x ∈ A, ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ x = m*r^2 ∧ r%4 = s) :
      A.card ≤ largeSquareCost t := by
    refine bounded_kernel_grid ht (fun r => r%4 = s) h ?_
    intro u v r hr
    apply signed_grid (fun a h => ho a (ha h)) _ _ _ s u v r hr
    · intro a h b h'
      exact (hmod a (ha h) b (ha h')).of_dvd (by rw [hm]; exact dvd_mul_of_dvd_left (by decide : 4 ∣ 8) _)
    · intro a b x ha' hb' hab hx
      have h1 := mem_Icc.mp (hi (ha ha'))
      have h2' := mem_Icc.mp (hi (ha hb'))
      have h2 : H^2 < N*M^2 := by
        have hmod' := (Nat.modEq_iff_dvd' hab.le).mp (hmod a (ha ha') b (ha hb'))
        have hm' := Nat.le_of_dvd (by omega : 0 < b-a) hmod'
        have hh : 0 < H^3 := Nat.pow_pos (by omega)
        apply Nat.lt_of_mul_lt_mul_right (a:=M)
        rw [mul_assoc N,← pow_succ]
        exact (Nat.mul_le_mul_left (H^2) (show M ≤ H by omega)).trans_lt
          (by rw [← pow_succ]; norm_num; omega)
      exact signed_pair_nonsquare hm h2 h1.1 hab (by omega) (ho a (ha ha'))
        (hmod a (ha ha') b (ha hb')) hx
    · intro a b c d x ha' hb' hc' hd' hab hbc hcd hx
      have h1 := mem_Icc.mp (hi (ha ha'))
      have h4 := mem_Icc.mp (hi (ha hd'))
      exact absolute_four_nonsquare hm h3 h1.1 hab hbc hcd (by omega)
        (ho a (ha ha')) (hmod a (ha ha') b (ha hb')) (hmod a (ha ha') c (ha hc'))
        (hmod a (ha ha') d (ha hd')) hx
  let P := fun x : ℕ => ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ x = m*r^2 ∧ r%4 = 1
  have h1 := hf (S.filter P) 1 (filter_subset _ _) (fun x h => (mem_filter.mp h).2)
  have h3' : (S.filter (fun x => ¬ P x)).card ≤ largeSquareCost t := by
    apply hf _ 3 (filter_subset _ _)
    intro x h
    obtain ⟨hx,nh⟩ := mem_filter.mp h
    obtain ⟨m,r,hm,hb,he⟩ := hrep x hx
    have hro : Odd r := Odd.of_dvd_nat (ho x hx)
      (he.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 2 ≠ 0)) _)
    have hne : r%4 ≠ 1 := fun h => nh ⟨m,r,hm,hb,he,h⟩
    rw [Nat.odd_iff] at hro
    exact ⟨m,r,hm,hb,he,by omega⟩
  have := card_filter_add_card_filter_not (s:=S) P
  omega

theorem kernel_window_count {n a b t : ℕ} (hn : Odd n) (ha : 3 ≤ a)
    (h1 : 2^(a+b) ≤ n) (h2 : 2^(3*b+1) ≤ n) (ht : 1 ≤ t)
    {S : Finset ℕ} (hi : S ⊆ Ico a (a+b))
    (hrep : ∀ i ∈ S, ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ n-2^i = m*r^2) :
    S.card ≤ 2*largeSquareCost t := by
  by_cases hb : 1 ≤ b
  swap
  · have hh := card_le_card hi
    rw [Nat.card_Ico] at hh
    omega
  let M := (2:ℕ)^a
  let H := (2:ℕ)^(a+(b-1))
  let N := n-H
  let f := fun i : ℕ => n-2^i
  have hh : H*2 = 2^(a+b) := by
    rw [show a+b = a+(b-1)+1 by omega,pow_succ]
  have hn' : H ≤ n := by omega
  have hN : 2^(3*b) ≤ N := by
    rw [pow_succ] at h2
    dsimp [N]
    omega
  have hq : 8*H^3 ≤ N*M^3 := by
    have hg : H*2 = 2^b*M := by rw [hh,add_comm,pow_add]
    rw [show 8*H^3 = (H*2)^3 by ring, hg, mul_pow, ← pow_mul, mul_comm b 3]
    exact Nat.mul_le_mul_right _ hN
  have he : M = 8*2^(a-3) := by
    dsimp [M]
    rw [show (8:ℕ)=2^3 by decide,← pow_add, Nat.add_sub_cancel' ha]
  have hle (i : ℕ) (h : i ∈ S) : 2^i ≤ H :=
    Nat.pow_le_pow_right (by decide) (show i ≤ a+(b-1) by have := mem_Ico.mp (hi h); omega)
  have hm (x : ℕ) (hx : x ∈ S.image f) : x ≡ n [MOD M] := by
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    have hh := (hle i hi').trans hn'
    rw [Nat.modEq_iff_dvd' (show f i ≤ n from Nat.sub_le ..)]
    dsimp [f,M]
    rw [Nat.sub_sub_self hh]
    exact Nat.pow_dvd_pow _ (mem_Ico.mp (hi hi')).1
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro i h j h' hh
    have h₁ := hle i h
    have h₂ := hle j h'
    dsimp only [f] at hh
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective (by omega)
  rw [← card_image_of_injOn hinj]
  refine absolute_kernel_count he hq ?_ ?_ ?_ ht ?_
  · intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    have hu := hle i hi'
    have hpos := Nat.two_pow_pos i
    dsimp [f,N]
    exact mem_Icc.mpr (by omega)
  · intro x hx
    rw [Nat.odd_iff]
    exact ((hm x hx).of_dvd (show 2 ∣ M from dvd_pow_self _ (by omega : a ≠ 0))).trans
      (show n ≡ 1 [MOD 2] from Nat.odd_iff.mp hn)
  · intro x hx y hy
    exact (hm _ hx).trans (hm _ hy).symm
  intro x hx
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
  exact hrep i hi'

theorem global_kernel_count {n L t : ℕ} (hn : Odd n) (hL : 2^L ≤ n) (ht : 1 ≤ t)
    {S : Finset ℕ} (hi : S ⊆ Icc 1 L)
    (hrep : ∀ i ∈ S, ∃ m r : ℕ, 1 ≤ m ∧ m ≤ t^6 ∧ n-2^i = m*r^2) :
    S.card ≤ 6*largeSquareCost t+3 := by
  by_cases h : L < 7
  · have := card_le_card hi
    rw [Nat.card_Icc,Nat.add_sub_cancel] at this
    have hc : 1 ≤ largeSquareCost t := by
      unfold largeSquareCost
      have ht5 : 0 < t^5 := by positivity
      omega
    omega
  let b := (L-1)/3
  have hb : 3*b+1 ≤ L ∧ L ≤ 3*b+3 := by dsimp [b]; omega
  let W := fun a => S ∩ Ico a (a+b)
  have hw (a : ℕ) (ha : 3 ≤ a) (ha' : a+b ≤ L) : (W a).card ≤ 2*largeSquareCost t := by
    have h1 := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a+b ≤ L by omega)).trans hL
    have h2 := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb.1).trans hL
    exact kernel_window_count hn ha h1 h2 ht inter_subset_right
      (fun i h => hrep i (mem_inter.mp h).1)
  let A := Icc 1 2 ∪ Icc L L
  have hA : A.card ≤ 3 := by
    refine (card_union_le ..).trans ?_
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  have hsub : S ⊆ A ∪ W 3 ∪ W (3+b) ∪ W (L-b) := by
    intro i h
    have hu := mem_Icc.mp (hi h)
    simp only [mem_union,A,W,mem_inter,h,true_and,mem_Ico,mem_Icc]
    omega
  have hc := (card_le_card hsub).trans (card_union_le ..)
  have h₁ := card_union_le (A ∪ W 3) (W (3+b))
  have h₂ := card_union_le A (W 3)
  have h₃ := hw 3 le_rfl (by omega)
  have h₄ := hw (3+b) (by omega) (by omega)
  have h₅ := hw (L-b) (by omega) (by omega)
  omega

theorem one_global_failure_cutoff {n L k : ℕ} (hn : Odd n) (hL : 2^L ≤ n)
    (hk : 5 ≤ k) (hno : ¬One n) :
    ∃ G ⊆ Icc 1 L, k*L ≤ k*G.card + 6*2^(6*k) + 3*k ∧
      ∀ i ∈ G, blockedBelow (2^k) (n-2^i) := by
  classical
  let A := (Icc 1 L).filter (fun i => ∃ m r : ℕ, 1 ≤ m ∧ m ≤ (2^k)^6 ∧ n-2^i = m*r^2)
  have ha : A ⊆ Icc 1 L := filter_subset _ _
  have hc := global_kernel_count hn hL (Nat.two_pow_pos k) ha (fun _ h => (mem_filter.mp h).2)
  refine ⟨Icc 1 L \ A,sdiff_subset,?_,?_⟩
  · have hh := card_sdiff_add_card_eq_card ha
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
    have hb := dyadic_square_cost hk
    have hcost := Nat.mul_le_mul_left k hc
    rw [mul_add,mul_left_comm k 6,mul_comm k 3] at hcost
    rw [mul_comm 6 k,pow_mul]
    have hsum := congrArg (fun z => k * z) hh
    rw [mul_add] at hsum
    omega
  intro i hi
  obtain ⟨hi',hnot⟩ := mem_sdiff.mp hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi'
  have hi2 := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h2).trans hL
  have hev : 2 ∣ (2:ℕ)^i := dvd_pow_self _ (by omega)
  have ho := Nat.odd_iff.mp hn
  have hpos : 0 < n-2^i := by omega
  constructor
  · have hh : ¬ Squarefree (n-2^i) :=
      fun h => hno ⟨_,i,h,(Nat.sub_add_cancel hi2).symm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hh
    push Not at hh
    obtain ⟨p,hp,hd⟩ := hh
    refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa only [pow_two]⟩
    rintro rfl
    omega
  rintro d ⟨m,hm⟩
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hpos)
  have hd' : 0 < d^2 := Nat.pos_of_mul_pos_right (hm ▸ hpos)
  have hmt : (2^k)^6 < m := by
    by_contra! he
    exact hnot (mem_filter.mpr ⟨hi',m,d,hm',he,hm.trans (mul_comm ..)⟩)
  rw [hm,mul_comm (d^2)]
  exact Nat.mul_lt_mul_of_pos_right hmt hd'

#print axioms Erdos11.near_two_nonsquare
#print axioms Erdos11.near_four_nonsquare
#print axioms Erdos11.short_four_nonsquare
#print axioms Erdos11.bounded_kernel_grid
#print axioms Erdos11.short_kernel_count
#print axioms Erdos11.many_below_cutoff
#print axioms Erdos11.one_failure_cutoff
#print axioms Erdos11.pairIndices_card
#print axioms Erdos11.two_failure_cutoff
#print axioms Erdos11.dyadic_product
#print axioms Erdos11.dyadic_square_cost
#print axioms Erdos11.one_failure_log_cutoff
#print axioms Erdos11.two_failure_log_cutoff
#print axioms Erdos11.signed_pair_nonsquare
#print axioms Erdos11.absolute_four_nonsquare
#print axioms Erdos11.absolute_kernel_count
#print axioms Erdos11.kernel_window_count
#print axioms Erdos11.global_kernel_count
#print axioms Erdos11.one_global_failure_cutoff

end Erdos11
end
