module

public import Events
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic
public import Stepanov

@[expose] public section
noncomputable section

open Finset
namespace Erdos11.OrderFront

private theorem prefix_mass {I : Finset ℕ} {S : ℕ → Finset ℕ}
    {F : ℕ → ℕ → ℕ} {r : ℕ → ℝ} {U : Finset ℕ}
    (hr : ∀ p ∈ U, 0 ≤ r p ∧ r p < 1)
    (hs : ∀ i ∈ I, S i ⊆ U)
    (hm : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → S i ⊆ S j)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i < j → ∃ p ∈ S i, F i p ≠ F j p) :
    ∑ i ∈ I, ∏ p ∈ S i, (1 - r p) * (r p) ^ (F i p) ≤ 1 := by
  classical
  induction U using Finset.strongInductionOn generalizing I S with
  | _ U ih =>
    by_cases hne : I.Nonempty
    · let a := I.min' hne
      have ha : a ∈ I := min'_mem I hne
      have hmin (j : ℕ) (hj : j ∈ I) : a ≤ j := min'_le I j hj
      by_cases he : (S a).Nonempty
      · obtain ⟨p,hp⟩ := he
        have hpU := hs a ha hp
        have hpI (i : ℕ) (hi : i ∈ I) : p ∈ S i := hm a ha i hi (hmin i hi) hp
        let J := I.image (fun i => F i p)
        have hm' (k : ℕ) : (∑ i ∈ I with F i p = k,
            ∏ q ∈ (S i).erase p, (1 - r q) * r q ^ (F i q)) ≤ 1 := by
          refine ih (U.erase p) (erase_ssubset hpU) (fun q h => hr q (mem_erase.mp h).2)
            (fun i hi => erase_subset_erase _ (hs i (mem_filter.mp hi).1))
            (fun i hi j hj hij => erase_subset_erase _ (hm i (mem_filter.mp hi).1
              j (mem_filter.mp hj).1 hij)) ?_
          intro i hi j hj hij
          obtain ⟨q,hq,hne'⟩ := hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
          refine ⟨q,mem_erase.mpr ⟨?_,hq⟩,hne'⟩
          rintro rfl
          exact hne' ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
        obtain ⟨h₀,h₁⟩ := hr p hpU
        rw [← sum_fiberwise_of_maps_to (s := I) (t := J) (g := fun i => F i p)
          (fun i hi => mem_image_of_mem _ hi)]
        calc
          _ ≤ ∑ k ∈ J, (1-r p) * r p ^ k := by
            refine sum_le_sum fun k _ => ?_
            refine le_trans ?_ (mul_le_of_le_one_right
              (mul_nonneg (sub_nonneg.mpr h₁.le) (pow_nonneg h₀ k)) (hm' k))
            rw [mul_sum]
            refine le_of_eq (sum_congr rfl fun i hi => ?_)
            rw [← mul_prod_erase (S i) (fun q => (1 - r q) * r q ^ F i q)
              (hpI i (mem_filter.mp hi).1), (mem_filter.mp hi).2]
          _ ≤ 1 := by
            rw [← mul_sum]
            have hmax : J ⊆ range (J.sup id + 1) := fun i hi =>
              mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
            have hg : (∑ i ∈ J, r p ^ i) ≤ ∑ i ∈ range (J.sup id + 1), r p ^ i :=
              sum_le_sum_of_subset_of_nonneg hmax fun i _ _ => pow_nonneg h₀ i
            refine (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h₁.le)).trans ?_
            nlinarith only [geom_sum_mul (r p) (J.sup id+1), pow_nonneg h₀ (J.sup id+1)]
      · have he' := not_nonempty_iff_eq_empty.mp he
        have hI : I = {a} := by
          refine eq_singleton_iff_unique_mem.mpr ⟨ha,fun j hj => ?_⟩
          by_contra h
          obtain ⟨p,hp,_⟩ := hd a ha j hj (lt_of_le_of_ne (hmin j hj) (Ne.symm h))
          simp [he'] at hp
        rw [hI, sum_singleton, he', prod_empty]
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      exact zero_le_one

def reserve (p : ℕ) : ℝ := 1 / (2 * √(√p))

def factor (p : ℕ) : ℝ := (1 - reserve p)⁻¹

def rate (p : ℕ) : ℝ := factor p / p

theorem reserve_pos {p : ℕ} (hp : 0 < p) : 0 < reserve p := by
  unfold reserve
  positivity

theorem reserve_lt {p : ℕ} (hp : p.Prime) : reserve p < 1/2 := by
  have h₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs := Real.sqrt_lt_sqrt (by norm_num) h₁
  rw [Real.sqrt_one] at hs
  have hs' := Real.sqrt_lt_sqrt (by norm_num) hs
  rw [Real.sqrt_one] at hs'
  unfold reserve
  apply one_div_lt_one_div_of_lt (by norm_num)
  linarith

theorem factor_bounds {p : ℕ} (hp : p.Prime) : 1 ≤ factor p ∧ factor p < 2 := by
  have h₀ := reserve_pos hp.pos
  have h₁ := reserve_lt hp
  unfold factor
  rw [← one_div, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> linarith

theorem rate_bounds {p : ℕ} (hp : p.Prime) : 0 < rate p ∧ rate p < 1 ∧ rate p ≤ 2/p := by
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := factor_bounds hp
  refine ⟨div_pos (by linarith) h₀, (div_lt_one h₀).mpr (by linarith), ?_⟩
  exact div_le_div_of_nonneg_right h.2.le h₀.le

def bases (t : ℕ) : Finset ℕ := (range (t^4+1)).filter Nat.Prime

theorem mem_bases {p t : ℕ} : p ∈ bases t ↔ p.Prime ∧ p ≤ t^4 := by
  simp [bases, and_comm]

def allowance (t : ℕ) : ℝ := ∏ p ∈ bases t, (1 - rate p)

theorem allowance_pos (t : ℕ) : 0 < allowance t :=
  prod_pos fun _ h => sub_pos.mpr (rate_bounds (mem_bases.mp h).1).2.1

def early (t q : ℕ) : ℕ :=
  ∏ p ∈ t.primeFactors with p < q, p ^ t.factorization p

def jumps (t : ℕ) := t.primeFactors.filter fun q => early t q ^ 4 < q

def lastJump (t : ℕ) : ℕ := if h : (jumps t).Nonempty then (jumps t).max' h else 0

def fresh (t : ℕ) : Finset ℕ := t.primeFactors.filter fun p => lastJump t ≤ p

def mask (t q : ℕ) : Finset ℕ := (bases t).filter fun p => q ≤ p

theorem jump_nonempty {t : ℕ} (ht : 1 < t) : (jumps t).Nonempty := by
  have hne : t.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr ht
  let q := t.primeFactors.min' hne
  have hq : q ∈ t.primeFactors := min'_mem _ hne
  refine ⟨q,mem_filter.mpr ⟨hq,?_⟩⟩
  have he : (t.primeFactors.filter fun p => p < q) = ∅ :=
    filter_eq_empty_iff.mpr fun p hp => not_lt.mpr (min'_le _ _ hp)
  simp only [early, he, prod_empty, one_pow]
  exact (Nat.prime_of_mem_primeFactors hq).one_lt

theorem jump_eq {t : ℕ} (ht : 1 < t) : lastJump t = (jumps t).max' (jump_nonempty ht) := by
  rw [lastJump, dite_eq_left (jump_nonempty ht)]

theorem jump_spec {t : ℕ} (ht : 1 < t) : lastJump t ∈ t.primeFactors ∧
    early t (lastJump t) ^ 4 < lastJump t := by
  rw [jump_eq ht]
  have h := max'_mem (jumps t) (jump_nonempty ht)
  unfold jumps at h
  have hh := mem_filter.mp h
  exact hh

theorem early_pos (t q : ℕ) : 0 < early t q :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem early_mul (t q : ℕ) (ht : 0 < t) :
    early t q * ∏ p ∈ t.primeFactors with q ≤ p, p ^ t.factorization p = t := by
  simp only [early, ← not_lt]
  rw [prod_filter_mul_prod_filter_not, ← Nat.prod_primeFactors_pow_factorization ht.ne']

theorem factor_support {p t : ℕ} : t.factorization p ≠ 0 ↔ p ∈ t.primeFactors :=
  Finsupp.mem_support_iff.symm

theorem early_cut (r q t : ℕ) (hq : q ≤ r) :
    early t r = early t q * ∏ p ∈ t.primeFactors with q ≤ p ∧ p < r,
       p ^ t.factorization p := by
  unfold early
  rw [← prod_filter_mul_prod_filter_not (t.primeFactors.filter fun p => p < r)
    (fun p => p < q), filter_filter, filter_filter]
  congr 2
  · exact filter_congr fun p _ => by omega
  · exact filter_congr fun p _ => by omega

theorem factor_le {p t : ℕ} (hp : p ∈ t.primeFactors) : p ≤ t^4 := by
  obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans (Nat.le_self_pow (by decide) t)

theorem mask_separated {t u q : ℕ} (ht : 1 < t) (h : t < u)
    (hqt : lastJump t = q) (hq : lastJump u = q) (he : early t q = early u q) :
    ∃ p ∈ mask t q, t.factorization p ≠ u.factorization p := by
  have hu := ht.trans h
  by_contra! no
  have core (r : ℕ) (hr : t^4 < r) (hr' : q ≤ r)
      (hall : ∀ p ∈ u.primeFactors, p < r → p ≤ t^4) : early u r = t := by
    have hset : (u.primeFactors.filter fun p => q ≤ p ∧ p < r) =
        t.primeFactors.filter fun p => q ≤ p := by
      ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨hp,hqp,hpr⟩
        have hm : p ∈ mask t q := mem_filter.mpr
          ⟨mem_bases.mpr ⟨Nat.prime_of_mem_primeFactors hp,hall p hp hpr⟩,hqp⟩
        exact ⟨factor_support.mp (by rw [no p hm]; exact factor_support.mpr hp),hqp⟩
      · rintro ⟨hp,hqp⟩
        have hm : p ∈ mask t q := mem_filter.mpr
          ⟨mem_bases.mpr ⟨Nat.prime_of_mem_primeFactors hp,factor_le hp⟩, hqp⟩
        exact ⟨factor_support.mp (by rw [← no p hm]; exact factor_support.mpr hp),
          hqp, lt_of_le_of_lt (factor_le hp) hr⟩
    rw [early_cut r q u hr',hset,← he]
    refine Eq.trans (congrArg (early t q * ·) (prod_congr rfl ?_)) (early_mul t q (by omega))
    intro p hp
    obtain ⟨hp,hqp⟩ := mem_filter.mp hp
    rw [no p (mem_filter.mpr ⟨mem_bases.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,factor_le hp⟩,hqp⟩)]
  have hl : q ∈ u.primeFactors := hq ▸ (jump_spec hu).1
  by_cases hn : (u.primeFactors.filter fun p => t^4 < p).Nonempty
  · let r := (u.primeFactors.filter fun p => t^4 < p).min' hn
    obtain ⟨hr,hrt⟩ := mem_filter.mp (min'_mem _ hn)
    have hall (p : ℕ) (hp : p ∈ u.primeFactors) (hpr : p < r) : p ≤ t^4 :=
      le_of_not_gt fun hpt => hpr.not_ge (min'_le _ _ (mem_filter.mpr ⟨hp,hpt⟩))
    have hqr : q < r := by
      have htq : q ∈ t.primeFactors := hqt ▸ (jump_spec ht).1
      exact lt_of_le_of_lt (factor_le htq) hrt
    have hc := core r hrt hqr.le hall
    have hrj : r ∈ jumps u := mem_filter.mpr ⟨hr,by rwa [hc]⟩
    exact hqr.not_ge (by rw [← hq,jump_eq hu]; exact le_max' _ _ hrj)
  · have hall (p : ℕ) (hp : p ∈ u.primeFactors) : p ≤ t^4 :=
      le_of_not_gt fun hpt => hn ⟨p,mem_filter.mpr ⟨hp,hpt⟩⟩
    have hc := core (t^4+1) (Nat.lt_succ_self _) ((hall q hl).trans (Nat.le_succ _))
      (fun p hp _ => hall p hp)
    unfold early at hc
    rw [filter_true_of_mem (fun p hp => Nat.lt_succ_of_le (hall p hp)),
      ← Nat.prod_primeFactors_pow_factorization (by omega : u ≠ 0)] at hc
    exact h.ne hc.symm

def mass (t q : ℕ) : ℝ :=
  ∏ p ∈ mask t q, (1 - rate p) * rate p ^ t.factorization p

def charge (t : ℕ) : ℝ := early t (lastJump t) * mass t (lastJump t)

def load (r t : ℕ) : ℝ := if r ∈ fresh t then charge t else 0

theorem charge_nonneg (t : ℕ) : 0 ≤ charge t := by
  refine mul_nonneg (by positivity) (prod_nonneg fun p hp => ?_)
  obtain ⟨h₀,h₁,_⟩ := rate_bounds (mem_bases.mp (mem_filter.mp hp).1).1
  exact mul_nonneg (sub_nonneg.mpr h₁.le) (pow_nonneg h₀.le _)

theorem load_nonneg (r t : ℕ) : 0 ≤ load r t := by
  unfold load
  split
  · exact charge_nonneg _
  · exact le_rfl

theorem support_mask {q t : ℕ} (hq : lastJump t = q) : fresh t ⊆ mask t q := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_bases.mpr ⟨Nat.prime_of_mem_primeFactors h₁,factor_le h₁⟩, hq ▸ h₂⟩

theorem trim_mass {t q : ℕ} {E : Finset ℕ} (hq : lastJump t = q)
    (he : E ⊆ fresh t) :
    mass t q = (∏ p ∈ E, rate p) *
      ∏ p ∈ mask t q, (1 - rate p) * rate p ^ (t.factorization p - if p ∈ E then 1 else 0) := by
  have hs := he.trans (support_mask hq)
  unfold mass
  have hx : (∏ p ∈ E, rate p) = ∏ p ∈ mask t q, if p ∈ E then rate p else 1 := by
    rw [← prod_filter]
    congr 1
    ext p
    simp only [mem_filter]
    exact (and_iff_right_of_imp fun h => hs h).symm
  rw [hx, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ E
  · have htop := factor_support.mpr (mem_filter.mp (he hp)).1
    rw [ite_eq_left hp,ite_eq_left hp,← mul_assoc,mul_comm (rate p) (1-rate p),mul_assoc,
      ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t.factorization p)]
  · rw [ite_eq_right hp,ite_eq_right hp,Nat.sub_zero,one_mul]

theorem same_root {I E : Finset ℕ} {q m : ℕ} (hE : ∀ p ∈ E, p.Prime)
    (h : ∀ t ∈ I, 1 < t ∧ lastJump t = q ∧ early t q = m ∧ E ⊆ fresh t) :
    ∑ t ∈ I, charge t ≤ (m:ℝ) * ∏ p ∈ E, rate p := by
  let U := I.biUnion fun t => mask t q
  let F := fun t p : ℕ => t.factorization p - if p ∈ E then 1 else 0
  have hr (p : ℕ) (hp : p ∈ U) : 0 ≤ rate p ∧ rate p < 1 := by
    obtain ⟨_,_,hp⟩ := mem_biUnion.mp hp
    have hh := rate_bounds (mem_bases.mp (mem_filter.mp hp).1).1
    exact ⟨hh.1.le,hh.2.1⟩
  have hs (t : ℕ) (ht : t ∈ I) : mask t q ⊆ U := subset_biUnion_of_mem (fun t => mask t q) ht
  have hm (t : ℕ) (_ : t ∈ I) (u : ℕ) (_ : u ∈ I) (hu : t ≤ u) : mask t q ⊆ mask u q := by
    intro p hp
    obtain ⟨hb,hp⟩ := mem_filter.mp hp
    obtain ⟨hp',hl⟩ := mem_bases.mp hb
    exact mem_filter.mpr ⟨mem_bases.mpr ⟨hp',hl.trans (Nat.pow_le_pow_left hu 4)⟩,hp⟩
  have hd (t : ℕ) (ht : t ∈ I) (u : ℕ) (hu : u ∈ I) (hlt : t < u) :
      ∃ p ∈ mask t q, F t p ≠ F u p := by
    obtain ⟨ht',hqt,het,hEt⟩ := h t ht
    obtain ⟨_,hqu,heu,hEu⟩ := h u hu
    obtain ⟨p,hp,hne⟩ := mask_separated ht' hlt hqt hqu (het.trans heu.symm)
    refine ⟨p,hp,?_⟩
    by_cases he : p ∈ E
    · have ht0 := factor_support.mpr (mem_filter.mp (hEt he)).1
      have hu0 := factor_support.mpr (mem_filter.mp (hEu he)).1
      simp only [F,ite_eq_left he]
      omega
    · simpa [F,he] using hne
  have hnon : 0 ≤ ∏ p ∈ E, rate p :=
    prod_nonneg fun p hp => (rate_bounds (hE p hp)).1.le
  refine le_trans ?_ (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hnon)
    (prefix_mass hr hs hm hd))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun t ht => ?_)
  obtain ⟨_,hqt,het,hEt⟩ := h t ht
  unfold charge
  rw [hqt,het,trim_mass hqt hEt, ← mul_assoc]

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.reserve_pos
#print axioms Erdos11.OrderFront.reserve_lt
#print axioms Erdos11.OrderFront.factor_bounds
#print axioms Erdos11.OrderFront.rate_bounds
#print axioms Erdos11.OrderFront.mem_bases
#print axioms Erdos11.OrderFront.allowance_pos
#print axioms Erdos11.OrderFront.jump_nonempty
#print axioms Erdos11.OrderFront.jump_eq
#print axioms Erdos11.OrderFront.jump_spec
#print axioms Erdos11.OrderFront.early_pos
#print axioms Erdos11.OrderFront.early_mul
#print axioms Erdos11.OrderFront.factor_support
#print axioms Erdos11.OrderFront.early_cut
#print axioms Erdos11.OrderFront.factor_le
#print axioms Erdos11.OrderFront.mask_separated
#print axioms Erdos11.OrderFront.charge_nonneg
#print axioms Erdos11.OrderFront.load_nonneg
#print axioms Erdos11.OrderFront.support_mask
#print axioms Erdos11.OrderFront.trim_mass
#print axioms Erdos11.OrderFront.same_root
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront

def rz (a : ℝ) (n : ℕ) : ℝ := Real.exp (-a * Real.log n) / n

private theorem rz_nonneg (a : ℝ) (n : ℕ) : 0 ≤ rz a n :=
  div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)

private theorem rz_mul (a : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    rz a (m * n) = rz a m * rz a n := by
  simp only [rz,Nat.cast_mul, Real.log_mul (by positivity : (m:ℝ) ≠ 0)
    (by positivity : (n:ℝ) ≠ 0), mul_add, Real.exp_add, div_mul_div_comm]

private theorem rz_partial {a : ℝ} (ha : 0 < a) (n : ℕ) :
    a * (∑ i ∈ Icc 1 (n+1), rz a i) + Real.exp (-a * Real.log (n+1:ℝ)) ≤ a + 1 := by
  induction n with
  | zero => simp [rz]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1+1),mul_add]
    let x := (n:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
    rw [Real.log_div hx.ne' (by positivity)] at hl
    have hk : 1/(x+1) ≤ Real.log (x+1) - Real.log x := by
      have he : x/(x+1) - 1 = -(1/(x+1)) := by field_simp; ring
      rw [he] at hl
      linarith
    have hb : a * rz a (n + 1 + 1) + Real.exp (-a * Real.log (x+1)) ≤
        Real.exp (-a * Real.log x) := by
      let c := -a * Real.log (x+1)
      let d := -a * Real.log x
      have he := Real.add_one_le_exp (d-c)
      have hy : a * (1/(x+1)) + 1 ≤ Real.exp (d-c) := by
        refine le_trans ?_ he
        unfold d c
        linarith only [mul_le_mul_of_nonneg_left hk ha.le]
      have hmul := mul_le_mul_of_nonneg_right hy (Real.exp_pos c).le
      rw [← Real.exp_add, sub_add_cancel] at hmul
      unfold rz
      push_cast
      change a * (Real.exp c/(x+1)) + Real.exp c ≤ Real.exp d
      refine le_trans (le_of_eq ?_) hmul
      ring
    push_cast
    change a * _ + a * rz a (n+1+1) + Real.exp (-a * Real.log (x+1)) ≤ a+1
    change a * _ + Real.exp (-a * Real.log x) ≤ a+1 at ih
    linarith only [ih,hb]

theorem rz_bound {a : ℝ} (ha : 0 < a) (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) :
    ∑ n ∈ I, rz a n ≤ 1 + 1/a := by
  let m := I.sup id
  have hs : I ⊆ Icc 1 (m+1) := fun n h => mem_Icc.mpr ⟨hI n h,
    (le_sup (f := id) h).trans (Nat.le_succ _)⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => rz_nonneg a n)).trans ?_
  have hl := rz_partial ha m
  have h₀ := Real.exp_pos (-a * Real.log (m+1:ℝ))
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add,mul_one,mul_one_div_cancel ha.ne']
  linarith

private def roughSums (a : ℝ) (S : Finset ℕ) : Set ℝ :=
  {x | ∃ I : Finset ℕ, (∀ n ∈ I, 0 < n ∧ ∀ p ∈ S, ¬p ∣ n) ∧ x = ∑ n ∈ I, rz a n}

private theorem rough_bound {a : ℝ} (ha : 0 < a) (S : Finset ℕ) :
    ∀ x ∈ roughSums a S, x ≤ 1 + 1/a := by
  rintro _ ⟨I,hI,rfl⟩
  exact rz_bound ha I (fun n h => (hI n h).1)

private theorem rough_nonempty (a : ℝ) (S : Finset ℕ) : (roughSums a S).Nonempty :=
  ⟨0,∅,by simp⟩

private theorem rough_le {a : ℝ} (ha : 0 < a) {S : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hh : ∀ q ∈ S, q.Prime) (hne : p ∉ S) :
    sSup (roughSums a (insert p S)) ≤ (1 - rz a p) * sSup (roughSums a S) := by
  let A := roughSums a S
  have hA : BddAbove A := ⟨_,rough_bound ha S⟩
  have hp0 : 0 < rz a p := div_pos (Real.exp_pos _) (by exact_mod_cast hp.pos)
  refine csSup_le (rough_nonempty a _) ?_
  rintro _ ⟨I,hI,rfl⟩
  let x := ∑ n ∈ I, rz a n
  have hy : sSup A ≤ (sSup A - x) / rz a p := by
    refine csSup_le (rough_nonempty a _) ?_
    rintro _ ⟨J,hJ,rfl⟩
    let K := J.image (p * ·)
    have hd : Disjoint I K := by
      refine disjoint_left.mpr fun i hi hk => ?_
      obtain ⟨j,_,rfl⟩ := mem_image.mp hk
      exact (hI _ hi).2 p (mem_insert_self ..) (dvd_mul_right p j)
    have hK (n : ℕ) (hn : n ∈ I ∪ K) : 0 < n ∧ ∀ q ∈ S, ¬q ∣ n := by
      rcases mem_union.mp hn with hi | hk
      · exact ⟨(hI n hi).1,fun q h => (hI n hi).2 q (mem_insert_of_mem h)⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      refine ⟨Nat.mul_pos hp.pos (hJ _ hj).1,fun q hq h => ?_⟩
      rcases (hh q hq).dvd_mul.mp h with h | h
      · exact hne (((Nat.prime_dvd_prime_iff_eq (hh q hq) hp).mp h) ▸ hq)
      · exact (hJ j hj).2 q hq h
    have hsum : x + rz a p * (∑ n ∈ J, rz a n) ≤ sSup A := by
      refine le_csSup hA ⟨I ∪ K,hK,?_⟩
      unfold K
      rw [sum_union hd,sum_image
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),mul_sum]
      exact congrArg (x + ·) (sum_congr rfl fun n hn => (rz_mul a hp.pos (hJ n hn).1).symm)
    rw [le_div_iff₀ hp0]
    linarith only [hsum]
  rw [le_div_iff₀ hp0] at hy
  change x ≤ (1-rz a p) * sSup A
  linarith

theorem rz_lt {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : p.Prime) :
    rz a p ≤ 1/(p:ℝ) ∧ rz a p < 1 := by
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hv : rz a p ≤ 1/(p:ℝ) := div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (Real.log_nonneg h₁.le))) (Nat.cast_nonneg _)
  exact ⟨hv, hv.trans_lt ((div_lt_one (by linarith : (0:ℝ) < p)).mpr h₁)⟩

theorem rz_product {a : ℝ} (ha : 0 < a) {S : Finset ℕ} (hh : ∀ q ∈ S, q.Prime) :
    1 ≤ (∏ p ∈ S, (1 - rz a p)) * (1 + 1/a) := by
  have hone : (1:ℝ) ∈ roughSums a S := by
    refine ⟨{1},?_,by simp [rz]⟩
    simp only [mem_singleton,forall_eq]
    exact ⟨by decide,fun p h => Nat.not_dvd_of_pos_of_lt (by decide) (hh p h).one_lt⟩
  refine (le_csSup (s := roughSums a S) ⟨_,rough_bound ha _⟩ hone).trans ?_
  clear hone
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,one_mul]
    exact csSup_le (rough_nonempty _ _) (rough_bound ha _)
  | @insert p S hn ih =>
    have hp := hh p (mem_insert_self ..)
    have hs (q : ℕ) (h : q ∈ S) := hh q (mem_insert_of_mem h)
    rw [prod_insert hn,mul_assoc]
    exact (rough_le ha hp hs hn).trans (mul_le_mul_of_nonneg_left (ih hs)
      (sub_nonneg.mpr (rz_lt ha hp).2.le))

private theorem floor_bound {n p : ℕ} (hp : p.Prime) (hn : p ≤ n) :
    (n:ℝ) / p ≤ 2 * ((n.factorial.factorization p):ℝ) := by
  have h : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := p.log n + 2) (by omega)]
    have hh := single_le_sum (s := Ico 1 (p.log n+2)) (f := fun i => n/p^i)
      (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,(by omega : (1:ℕ) < p.log n + 2)⟩)
    simpa using hh
  have h₁ : p ≤ p * (n/p) := Nat.le_mul_of_pos_right p (Nat.div_pos hn hp.pos)
  have h₂ := Nat.mul_le_mul_left p h
  have h₃ := Nat.mod_add_div n p
  have h₄ := Nat.mod_lt n hp.pos
  rw [div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
  exact_mod_cast (show n ≤ 2 * n.factorial.factorization p * p by
    rw [mul_comm _ p,mul_left_comm]
    omega)

theorem prime_log_upper (n : ℕ) (hn : 0 < n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ n) :
    ∑ p ∈ S, Real.log p / p ≤ 2 * Real.log n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have htop : Real.log (n.factorial : ℝ) ≤ (n:ℝ)*Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) (by
      exact_mod_cast Nat.factorial_le_pow n)
  have hf : Real.log (n.factorial : ℝ) =
      ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p:ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    rfl
  have hsub : S ⊆ n.factorial.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨(hs p h).1, Nat.dvd_factorial (hs p h).1.pos (hs p h).2,
      (Nat.factorial_pos _).ne'⟩
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    _ ≤ 2 * ∑ p ∈ S, (n.factorial.factorization p:ℝ) * Real.log p := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hpn⟩ := hs p hp
      have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (floor_bound hp hpn) hl).trans_eq ?_)
      · ring
      · ring
    _ ≤ 2 * Real.log (n.factorial : ℝ) := by
      rw [hf]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub ?_) (by norm_num)
      intro p hp _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    _ ≤ _ := by linarith only [htop]

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.rz_bound
#print axioms Erdos11.OrderFront.rz_lt
#print axioms Erdos11.OrderFront.rz_product
#print axioms Erdos11.OrderFront.prime_log_upper
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront

private theorem rate_small {p : ℕ} (hp : p.Prime) : rate p ≤ 9/10 := by
  have h₁ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₂ : 9 / 8 ≤ √(√(p:ℝ)) :=
    Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by norm_num; linarith))
  have h₃ : reserve p ≤ 4/9 := by
    unfold reserve
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h₄ : factor p ≤ 9/5 := by
    rw [factor,← one_div,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [rate,div_le_iff₀ (by linarith : (0:ℝ) < p)]
  linarith

private theorem excess {a : ℝ} {p : ℕ} (hp : p.Prime) :
    rate p - rz a p ≤ rz (1/4) p + a * (Real.log p / p) := by
  have hn : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hs := Real.sqrt_pos.mpr hn
  have hc := Real.sqrt_pos.mpr hs
  have he : Real.exp (-(1/4) * Real.log p) = 2 * reserve p := by
    have hd : (-(1/4):ℝ) * Real.log p = -Real.log (√(√p)) := by
      rw [Real.log_sqrt hs.le,Real.log_sqrt hn.le]
      ring
    rw [hd, Real.exp_neg, Real.exp_log hc, reserve]
    field_simp
  have hv := mul_le_mul_of_nonneg_right (factor_bounds hp).2.le (reserve_pos hp.pos).le
  have hf : factor p * (1-reserve p) = 1 :=
    inv_mul_cancel₀ (by linarith only [reserve_lt hp])
  have ht : factor p ≤ 1 + 2 * reserve p := by linarith only [hf,hv]
  rw [rate,rz,rz,he,← sub_div,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ hn.le
  linarith only [ht,Real.add_one_le_exp (-a * Real.log p)]

private theorem log_loss {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : p.Prime) :
    Real.log (1-rz a p) - Real.log (1-rate p) ≤
      10 * (rz (1/4) p + a * (Real.log p / p)) := by
  have h₁ := sub_pos.mpr (rz_lt ha hp).2
  have h₂ := sub_pos.mpr (rate_bounds hp).2.1
  rw [← Real.log_div h₁.ne' h₂.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ h₂]
  have hnn : 0 ≤ rz (1/4) p + a * (Real.log p / p) :=
    add_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) (mul_nonneg ha.le
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Nat.cast_nonneg _)))
  linarith only [excess (a:=a) hp,
    mul_le_mul_of_nonneg_left (rate_small hp) hnn]

theorem allowance_lower {t : ℕ} (ht : 1 < t) :
    1 ≤ Real.exp 70 * allowance t * (1 + 4 * Real.log t) := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have hl := Real.log_pos ht'
  let a : ℝ := 1/(4 * Real.log t)
  have ha : 0 < a := by unfold a; positivity
  have hs (p : ℕ) (h : p ∈ bases t) := (mem_bases.mp h).1
  have hsum : ∑ p ∈ bases t, (rz (1/4) p + a * (Real.log p / p)) ≤ 7 := by
    rw [sum_add_distrib,← mul_sum]
    have h₁ := rz_bound (a:=1/4) (by norm_num) (bases t) (fun p h => (hs p h).pos)
    have h₂ := prime_log_upper (t^4) (by positivity) (bases t) (fun p h => mem_bases.mp h)
    rw [Nat.cast_pow,Real.log_pow] at h₂
    have h₃ : a * (∑ p ∈ bases t, Real.log p / p) ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left h₂ ha.le).trans_eq ?_
      unfold a
      norm_num
      field_simp
    linarith only [h₁,h₃]
  have hb : (∏ p ∈ bases t, (1 - rz a p)) ≤ Real.exp 70 * allowance t := by
    have hpos : 0 < ∏ p ∈ bases t, (1 - rz a p) :=
      prod_pos fun p hp => sub_pos.mpr (rz_lt ha (hs p hp)).2
    rw [← Real.log_le_log_iff hpos (mul_pos (Real.exp_pos _) (allowance_pos t)),
      Real.log_mul (Real.exp_pos _).ne' (allowance_pos t).ne', Real.log_exp,
      allowance, Real.log_prod (fun p hp => (sub_pos.mpr (rz_lt ha (hs p hp)).2).ne'),
      Real.log_prod (fun p hp => (sub_pos.mpr (rate_bounds (hs p hp)).2.1).ne')]
    have h := sum_le_sum (s := bases t) (fun p hp => log_loss ha (hs p hp))
    rw [← mul_sum,sum_sub_distrib] at h
    linarith only [h,hsum]
  have he : 1+1/a = 1+4*Real.log t := by unfold a; field_simp
  have h := rz_product ha hs
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.allowance_lower
end

@[expose] public section
noncomputable section

open Finset
namespace Erdos11.OrderFront

private theorem sum_small {q : ℕ} {I : Finset ℕ} (h : ∀ i ∈ I, 0 < i ∧ i^4 < q) :
    ∑ i ∈ I, (i:ℝ) ≤ √q := by
  by_cases hn : I.Nonempty
  · let a := I.max' hn
    have he : I ⊆ Icc 1 a := fun i hi => mem_Icc.mpr ⟨(h i hi).1, le_max' _ _ hi⟩
    have hc : I.card ≤ a := (card_le_card he).trans (by simp)
    have hg : (a:ℝ)^4 < q := by exact_mod_cast (h a (max'_mem _ _)).2
    calc
      _ ≤ ∑ _i ∈ I, (a:ℝ) := sum_le_sum fun i hi => by exact_mod_cast le_max' I i hi
      _ = I.card * (a:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ a * (a:ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
      _ ≤ √q := Real.le_sqrt_of_sq_le (by rw [show ((a:ℝ)*a)^2 = a^4 by ring]; exact hg.le)
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact Real.sqrt_nonneg _

private theorem root_load {I : Finset ℕ} {q r : ℕ} (h : ∀ t ∈ I, r ∈ fresh t ∧ lastJump t = q)
    (hq : q.Prime) (hr : r.Prime) :
    ∑ t ∈ I, charge t ≤ (2 / √q) * (if r = q then 1 else (2:ℝ)/r) := by
  let E : Finset ℕ := {q,r}
  let J := I.image fun t => early t q
  have hh (t : ℕ) (ht : t ∈ I) : 1 < t ∧ q ∈ fresh t ∧ early t q ^ 4 < q := by
    obtain ⟨hf,hj⟩ := h t ht
    have ht' : 1 < t := Nat.nonempty_primeFactors.mp ⟨r,(mem_filter.mp hf).1⟩
    obtain ⟨hj',he⟩ := jump_spec ht'
    rw [hj] at hj' he
    exact ⟨ht',mem_filter.mpr ⟨hj',hj.le⟩,he⟩
  have hE (p : ℕ) (hp : p ∈ E) : p.Prime := by
    simp only [E,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  have hp : (0:ℝ) ≤ ∏ p ∈ E, rate p := prod_nonneg fun p hp => (rate_bounds (hE p hp)).1.le
  have hn : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hprod : (∏ p ∈ E, rate p) ≤ 2/q * (if r = q then 1 else (2:ℝ)/r) := by
    by_cases he : r = q
    · subst r
      simpa [E] using (rate_bounds hq).2.2
    · have hne : q ∉ ({r}:Finset ℕ) := by simpa using Ne.symm he
      rw [ite_eq_right he,show E = insert q {r} from rfl,prod_insert hne,prod_singleton]
      exact mul_le_mul (rate_bounds hq).2.2 (rate_bounds hr).2.2
        (rate_bounds hr).1.le (by positivity)
  have hsum : ∑ i ∈ J, (i:ℝ) ≤ √q := by
    refine sum_small ?_
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact ⟨early_pos _ _, (hh t ht).2.2⟩
  rw [← sum_fiberwise_of_maps_to (s := I) (t := J) (g := fun t => early t q)
    (fun i hi => mem_image_of_mem _ hi)]
  calc
    _ ≤ ∑ i ∈ J, i * ∏ p ∈ E, rate p := by
      refine sum_le_sum fun m _ => same_root (q:=q) (m:=m) hE ?_
      intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      refine ⟨(hh t ht).1,(h t ht).2,he,?_⟩
      intro p hp'
      simp only [E,mem_insert,mem_singleton] at hp'
      rcases hp' with e|e
      · rw [e]; exact (hh t ht).2.1
      · rw [e]; exact (h t ht).1
    _ = (∑ i ∈ J, (i:ℝ)) * ∏ p ∈ E, rate p := by rw [sum_mul]
    _ ≤ √q * (2/q * (if r = q then 1 else (2:ℝ)/r)) :=
      mul_le_mul hsum hprod hp (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      have hp' := Real.sqrt_pos.mpr hn
      field_simp
      rw [Real.sq_sqrt hn.le]

private theorem sum_inv_sqrt (n : ℕ) :
    ∑ i ∈ Icc 1 n, (2 / √(i:ℝ)) ≤ 4 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n)]
    have hp : (0:ℝ) < n+1 := by positivity
    have h1 := Real.sqrt_pos.mpr hp
    rw [Nat.cast_add, Nat.cast_one]
    have ha : 2 / √((n:ℝ)+1) ≤ 4 * √((n:ℝ)+1) - 4 * √n := by
      rw [div_le_iff₀ h1]
      nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),
        sq_nonneg (√((n:ℝ)+1) - √(n:ℝ))]
    linarith only [ih,ha]

theorem load_bound (I : Finset ℕ) {r : ℕ} (hr : r.Prime) :
    ∑ t ∈ I, load r t ≤ 10/√r := by
  let S := I.filter fun t => r ∈ fresh t
  let J := S.image lastJump
  have hr' : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hj (q : ℕ) (hq : q ∈ J) : q.Prime ∧ q ≤ r := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨hf,hlt⟩ := mem_filter.mp (mem_filter.mp ht).2
    exact ⟨Nat.prime_of_mem_primeFactors
      (jump_spec (Nat.nonempty_primeFactors.mp ⟨_,hf⟩)).1,hlt⟩
  have hs : J ⊆ Icc 1 r := fun q h => mem_Icc.mpr ⟨(hj q h).1.pos,(hj q h).2⟩
  have he : (∑ q ∈ J, if q = r then 2/√(r:ℝ) else 0) ≤ 2/√(r:ℝ) := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · positivity
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => 2/√(q:ℝ)) hs
    (fun _ _ _ => by positivity)).trans (sum_inv_sqrt r)
  have hu : ∑ t ∈ I, load r t = ∑ t ∈ S, charge t := by
    simp only [S,load,sum_filter]
  rw [hu,← sum_fiberwise_of_maps_to (s := S) (t := J) (g := lastJump)
    (fun i hi => mem_image_of_mem _ hi)]
  calc
    _ ≤ ∑ q ∈ J, ((2/√(q:ℝ)) * (2/(r:ℝ)) + (if q = r then 2/√(r:ℝ) else 0)) := by
      refine sum_le_sum fun q hq => le_trans (root_load ?_ (hj q hq).1 hr) ?_
      · intro t ht
        exact ⟨(mem_filter.mp (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩
      · by_cases hh : r = q
        · subst q
          rw [ite_eq_left rfl,ite_eq_left rfl,mul_one]
          exact le_add_of_nonneg_left (by positivity)
        · rw [ite_eq_right hh,ite_eq_right (Ne.symm hh),add_zero]
    _ ≤ (4 * √r) * (2/r) + 2/√r := by
      rw [sum_add_distrib,← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hsum (by positivity)) he
    _ = _ := by
      have hsr := Real.sqrt_pos.mpr hr'
      field_simp
      rw [Real.sq_sqrt hr'.le]
      ring

private theorem fixed_tail {r : ℕ} (hr : r.Prime) {z : ℝ} (hz : 0 < z) :
    ∃ T : ℕ, ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ t) → ∑ t ∈ I, load r t ≤ z := by
  have hs : Summable (load r) :=
    summable_of_sum_le (fun t => load_nonneg r t) (fun I => load_bound I hr)
  obtain ⟨A,hA⟩ := summable_iff_vanishing.mp hs (Set.Iio z) (gt_mem_nhds hz)
  refine ⟨A.sup id + 1, fun I hI => le_of_lt (hA I ?_)⟩
  refine disjoint_left.mpr ?_
  intro t ht ha
  have h₁ := hI t ht
  have h₂ : t ≤ A.sup id := le_sup (f:=id) ha
  omega

theorem uniform_tail (K : ℝ) (hK : 0 < K) :
    ∃ T : ℕ, ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ t) → ∀ r : ℕ, r.Prime →
      K * ∑ t ∈ I, load r t ≤ reserve r / 2 := by
  obtain ⟨R,hR⟩ := exists_nat_gt ((40*K)^4)
  let S := (range R).filter Nat.Prime
  have hT (r : ℕ) (hr : r ∈ S) :
      ∃ T : ℕ, ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ t) →
        ∑ t ∈ I, load r t ≤ reserve r / 2 / K :=
    fixed_tail (mem_filter.mp hr).2 (div_pos (half_pos (reserve_pos (mem_filter.mp hr).2.pos)) hK)
  choose! B hB using hT
  refine ⟨S.sup B,fun I hI r hr => ?_⟩
  by_cases hl : r < R
  · have hm : r ∈ S := mem_filter.mpr ⟨mem_range.mpr hl,hr⟩
    rw [mul_comm,← le_div_iff₀ hK]
    exact hB r hm I (fun t ht => (le_sup (f := B) hm).trans (hI t ht))
  have hp : (0:ℝ) < r := by exact_mod_cast hr.pos
  have h₁ := Real.sqrt_pos.mpr hp
  have h₂ := Real.sqrt_pos.mpr h₁
  have hs : 40 * K ≤ √(√(r:ℝ)) := by
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    rw [← pow_mul]
    exact hR.le.trans (by exact_mod_cast le_of_not_gt hl)
  refine (mul_le_mul_of_nonneg_left (load_bound I hr) hK.le).trans ?_
  unfold reserve
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hs h₂.le,Real.sq_sqrt h₁.le]

private theorem mass_allowance {t : ℕ} :
    allowance t * ∏ p ∈ fresh t, rate p ^ t.factorization p ≤ mass t (lastJump t) := by
  have hs := support_mask (t:=t) rfl
  unfold mass
  rw [prod_mul_distrib]
  refine mul_le_mul ?_ ?_
    (prod_nonneg (fun p hp => pow_nonneg (rate_bounds
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1.le _))
    (prod_nonneg fun p hp => sub_nonneg.mpr (rate_bounds (mem_bases.mp (mem_filter.mp hp).1).1).2.1.le)
  · exact prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _)
      (fun p hp => sub_nonneg.mpr (rate_bounds (mem_bases.mp hp).1).2.1.le)
      (fun p hp _ => sub_le_self 1 (rate_bounds (mem_bases.mp hp).1).1.le)
  · refine le_of_eq (prod_subset hs ?_)
    intro p hp hn
    have h0 : t.factorization p = 0 := by
      by_contra ne
      exact hn (mem_filter.mpr ⟨factor_support.mp ne,(mem_filter.mp hp).2⟩)
    rw [h0,pow_zero]

theorem reserve_charge {t : ℕ} (ht : 1 < t) :
    t * allowance t * (∏ p ∈ fresh t, (1 / (p ^ t.factorization p : ℝ)) ^ 2) ≤
    charge t * ∏ p ∈ fresh t, (1 - reserve p) := by
  have he : (t:ℝ) = (early t (lastJump t) : ℝ) *
      ∏ p ∈ fresh t, (p:ℝ)^t.factorization p := by
    exact_mod_cast (early_mul t (lastJump t) (by omega)).symm
  have hmass := mass_allowance (t:=t)
  have hpos : 0 ≤ (early t (lastJump t):ℝ) := Nat.cast_nonneg _
  have hprod : 0 ≤ ∏ p ∈ fresh t, (1 - reserve p) := by
    refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
    linarith only [reserve_lt (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)]
  unfold charge
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hpos) hprod)
  rw [he]
  simp only [mul_assoc]
  rw [mul_left_comm (∏ p ∈ fresh t, (p:ℝ)^t.factorization p) (allowance t),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (allowance_pos t).le) hpos
  refine prod_le_prod₀ (fun p _ => mul_nonneg (by positivity) (sq_nonneg _)) ?_
  intro p hp
  have hu := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have h₀ : (0:ℝ) < p := by exact_mod_cast hu.pos
  have hf := (factor_bounds hu).1
  have he' : 1 ≤ t.factorization p := Nat.one_le_iff_ne_zero.mpr
    (factor_support.mpr (mem_filter.mp hp).1)
  have h₁ : 0 < 1 - reserve p := by linarith only [reserve_lt hu]
  have h₂ := pow_le_pow_right₀ hf he'
  rw [pow_one] at h₂
  rw [rate,div_pow (factor p)]
  have h₃ : 1 ≤ factor p ^ t.factorization p * (1 - reserve p) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ h₁.le)
    exact (inv_mul_cancel₀ h₁.ne').symm.le
  rw [show (p:ℝ)^t.factorization p * (1/(p:ℝ)^t.factorization p)^2 =
      1/(p:ℝ)^t.factorization p by field_simp,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h₃ (by positivity)

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.load_bound
#print axioms Erdos11.OrderFront.uniform_tail
#print axioms Erdos11.OrderFront.reserve_charge
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront

abbrev Cell (L : ℕ) := Fin L × Fin L
abbrev Point (L : ℕ) := ℕ → Cell L

def uniform {L : ℕ} (_ : ℕ) (_ : Cell L) : ℝ := 1 / (L:ℝ)^2

variable {L : ℕ}

theorem uniform_pos (a : ℕ) (b : Cell L) : 0 ≤ uniform a b := by
  unfold uniform
  positivity

theorem uniform_sum (hL : 0 < L) (a : ℕ) : ∑ b : Cell L, uniform a b = 1 := by
  simp only [uniform,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul]
  have h : (0:ℝ) < L := by exact_mod_cast hL
  field_simp

theorem assemble_exists (L : ℕ) (x : ℕ → ℕ) :
    ∃ a : ℕ, ∀ p ∈ L.primeFactors, a ≡ x p [MOD p^L.factorization p] := by
  let d := fun p => p^L.factorization p
  have hd (p : ℕ) (h : p ∈ L.primeFactors) : d p ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero
  have hc : Set.Pairwise (↑L.primeFactors : Set ℕ) fun p q => (d p).Coprime (d q) :=
    fun p hp q hq ne => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) ne
  exact ⟨_,(Nat.chineseRemainderOfFinset x d L.primeFactors hd hc).prop⟩

def decode (z : Point L) : ℕ × ℕ :=
  ((assemble_exists L (fun p => (z p).1.val)).choose,
   (assemble_exists L (fun p => (z p).2.val)).choose)

theorem decode_mod {t p : ℕ} (hL : 0 < L) (ht : t ∣ L) (hp : p ∈ t.primeFactors)
    (z : Point L) : (decode z).1 ≡ (z p).1.val [MOD p^t.factorization p] ∧
    (decode z).2 ≡ (z p).2.val [MOD p^t.factorization p] := by
  obtain ⟨hp',hd,ht'⟩ := Nat.mem_primeFactors.mp hp
  have h₁ : p ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hp',hd.trans ht,hL.ne'⟩
  have h₂ : p ^ t.factorization p ∣ p ^ L.factorization p :=
    pow_dvd_pow p ((Nat.factorization_le_iff_dvd ht' hL.ne').mpr ht p)
  exact ⟨((assemble_exists L (fun p => (z p).1.val)).choose_spec p h₁).of_dvd h₂,
    ((assemble_exists L (fun p => (z p).2.val)).choose_spec p h₁).of_dvd h₂⟩

theorem decode_digit {q : ℕ} (hL : 0 < L) (hq : q.Prime) (hd : q ∣ L) (z : Point L)
    (b : Cell L) :
    (decode (Function.update z q b)).1 ≡ b.1.val [MOD q] ∧
    (decode (Function.update z q b)).2 ≡ b.2.val [MOD q] := by
  have h := decode_mod hL hd (Nat.mem_primeFactors.mpr ⟨hq,dvd_refl _, hq.ne_zero⟩)
    (Function.update z q b)
  simpa only [Function.update_self, hq.factorization_self, pow_one] using h

private theorem local_eq {a b t : ℕ} (ht : 0 < t)
    (h : ∀ p ∈ t.primeFactors, a ≡ b [MOD p^t.factorization p]) (hab : a ≤ b) :
    a ≡ b [MOD t] := by
  rw [Nat.modEq_iff_dvd' hab,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  by_cases h₀ : k = 0
  · rw [h₀,pow_zero]
    exact one_dvd _
  have hm := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p h₀).trans hd,ht.ne'⟩
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization ht.ne').mp hd)).trans
    ((Nat.modEq_iff_dvd' hab).mp (h p hm))

theorem decode_update {t p : ℕ} (hL : 0 < L) (ht : t ∣ L) (hp : p ∉ t.primeFactors)
    (z : Point L) (b : Cell L) :
    (decode (Function.update z p b)).1 ≡ (decode z).1 [MOD t] ∧
    (decode (Function.update z p b)).2 ≡ (decode z).2 [MOD t] := by
  have ht' := Nat.pos_of_dvd_of_pos ht hL
  let y := Function.update z p b
  have hq (q : ℕ) (hq : q ∈ t.primeFactors) :
      (decode y).1 ≡ (decode z).1 [MOD q^t.factorization q] ∧
      (decode y).2 ≡ (decode z).2 [MOD q^t.factorization q] := by
    have h := decode_mod hL ht hq y
    have he : y q = z q := Function.update_of_ne (by rintro rfl; exact hp hq) _ _
    rw [he] at h
    have h' := decode_mod hL ht hq z
    exact ⟨h.1.trans h'.1.symm,h.2.trans h'.2.symm⟩
  constructor
  · rcases le_total (decode y).1 (decode z).1 with h|h
    · exact local_eq ht' (fun q hm => (hq q hm).1) h
    · exact (local_eq ht' (fun q hm => (hq q hm).1.symm) h).symm
  · rcases le_total (decode y).2 (decode z).2 with h|h
    · exact local_eq ht' (fun q hm => (hq q hm).2) h
    · exact (local_eq ht' (fun q hm => (hq q hm).2.symm) h).symm

private theorem locate {a b m : ℕ} (h : a ≡ b [MOD m]) (h' : a/m = b/m) : a = b := by
  have he := Nat.mod_add_div a m
  rw [show a % m = b % m from h,h'] at he
  exact he.symm.trans (Nat.mod_add_div b m)

private def position {m : ℕ} (hm : 0 < m) (hd : m ∣ L) (a : Fin L) : Fin (L/m) :=
  ⟨a.val/m, by rw [Nat.div_lt_iff_lt_mul hm,Nat.div_mul_cancel hd]; exact a.isLt⟩

private theorem one_bin {m : ℕ} (hL : 0 < L) (hd : m ∣ L)
    (A : Finset (Cell L))
    (hA : ∀ i ∈ A, ∀ j ∈ A, i.2 = j.2 → i.1.val ≡ j.1.val [MOD m]) :
    (A.card:ℝ) * (1/(L:ℝ)^2) ≤ 1/m := by
  have hm := Nat.pos_of_dvd_of_pos hd hL
  have hc : A.card ≤ Fintype.card (Fin (L/m) × Fin L) := by
    rw [← Finset.card_univ]
    refine card_le_card_of_injOn (fun i => (position hm hd i.1,i.2))
      (fun _ _ => mem_univ _) ?_
    intro i hi j hj e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact Prod.ext (Fin.ext (locate (hA i hi j hj h₂) (congrArg Fin.val h₁))) h₂
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  have hh : (A.card:ℝ) * m ≤ (L:ℝ)^2 := by
    exact_mod_cast (show A.card * m ≤ L^2 from (Nat.mul_le_mul_right _ hc).trans
      (by rw [mul_right_comm,Nat.div_mul_cancel hd,pow_two]))
  have h₁ : (0:ℝ) < m := by exact_mod_cast hm
  have h₂ : (0:ℝ) < L := by exact_mod_cast hL
  field_simp
  exact hh

private theorem two_bins {m : ℕ} (hL : 0 < L) (hd : m ∣ L)
    (A : Finset (Cell L))
    (hA : ∀ i ∈ A, ∀ j ∈ A, i.1.val ≡ j.1.val [MOD m] ∧ i.2.val ≡ j.2.val [MOD m]) :
    (A.card:ℝ) * (1/(L:ℝ)^2) ≤ (1/m)^2 := by
  have hm := Nat.pos_of_dvd_of_pos hd hL
  have hc : A.card ≤ Fintype.card (Fin (L/m) × Fin (L/m)) := by
    rw [← Finset.card_univ]
    refine card_le_card_of_injOn (fun i => (position hm hd i.1,position hm hd i.2))
      (fun _ _ => mem_univ _) ?_
    intro i hi j hj e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact Prod.ext (Fin.ext (locate (hA i hi j hj).1 (congrArg Fin.val h₁)))
      (Fin.ext (locate (hA i hi j hj).2 (congrArg Fin.val h₂)))
  rw [Fintype.card_prod,Fintype.card_fin] at hc
  have hh : (A.card:ℝ) * m^2 ≤ (L:ℝ)^2 := by
    exact_mod_cast (show A.card * m^2 ≤ L^2 from (Nat.mul_le_mul_right _ hc).trans
      (by rw [← pow_two,← mul_pow,Nat.div_mul_cancel hd]))
  have h₁ : (0:ℝ) < m := by exact_mod_cast hm
  have h₂ : (0:ℝ) < L := by exact_mod_cast hL
  field_simp
  exact hh

open Erdos11.Ordered

theorem mean_mono (l : List ℕ) (y : Point L) {f g : Point L → ℝ} (h : ∀ z, f z ≤ g z) :
    mean uniform f l y ≤ mean uniform g l y := by
  induction l generalizing y with
  | nil => exact h _
  | cons a l ih =>
    rw [mean,mean]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _) (uniform_pos a b)

theorem mean_sum {ι : Type} (l : List ℕ) (y : Point L) (I : Finset ι)
    (f : ι → Point L → ℝ) :
    mean uniform (fun z => ∑ i ∈ I, f i z) l y = ∑ i ∈ I, mean uniform (f i) l y := by
  induction l generalizing y with
  | nil => simp [mean]
  | cons a l ih =>
    simp only [mean,ih,mul_sum]
    rw [sum_comm]

private theorem mean_gap (_hL : 0 < L) {f : Point L → ℝ} (l : List ℕ)
    (y : Point L) {a : ℕ} (ha : a ∉ l) (hf : ∀ z, z a = y a → f z ≤ 0) :
    mean uniform f l y ≤ 0 := by
  induction l generalizing y with
  | nil => exact hf _ rfl
  | cons b l ih =>
    rw [mean]
    refine sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (uniform_pos b v) ?_
    refine ih _ (fun h => ha (List.mem_cons_of_mem b h)) ?_
    intro z hz
    have hne : a ≠ b := by rintro rfl; exact ha List.mem_cons_self
    exact hf z (hz.trans (Function.update_of_ne hne _ _))

theorem mean_bins (hL : 0 < L) {t : ℕ} (ht : t ∣ L) {S : Finset ℕ}
    (f : Point L → ℝ) (hf : ∀ z, f z ≤ 1) (a b : ℕ)
    (hmatch : ∀ z, 0 < f z → ∀ p ∈ S,
      (z p).1.val ≡ a [MOD p^t.factorization p] ∧ (z p).2.val ≡ b [MOD p^t.factorization p])
    (l : List ℕ) (hn : l.Nodup) (hs : ∀ p ∈ S, p ∈ l) (y : Point L) :
    mean uniform f l y ≤ ∏ p ∈ S, (1/(p^t.factorization p:ℝ))^2 := by
  induction l generalizing y S with
  | nil =>
    have hem : S = ∅ := eq_empty_of_forall_notMem fun p hp => by simpa using hs p hp
    rw [mean,hem,prod_empty]
    exact hf _
  | cons p l ih =>
    rw [mean]
    obtain ⟨hnp,hl⟩ := List.nodup_cons.mp hn
    by_cases hp : p ∈ S
    · let m := p^t.factorization p
      let A := univ.filter fun v : Cell L => v.1.val ≡ a [MOD m] ∧ v.2.val ≡ b [MOD m]
      let W := ∏ q ∈ S.erase p, (1/(q^t.factorization q:ℝ))^2
      have hW : 0 ≤ W := prod_nonneg fun q _ => sq_nonneg _
      have hi (v : Cell L) : mean uniform f l (Function.update y p v) ≤ W := by
        refine ih (S := S.erase p) (fun z hz q hq => hmatch z hz q (mem_erase.mp hq).2)
          hl ?_ _
        intro q hq
        exact (List.mem_cons.mp (hs q (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1
      have hzero (v : Cell L) (hv : v ∉ A) :
          mean uniform f l (Function.update y p v) ≤ 0 := by
        refine mean_gap hL l _ hnp ?_
        intro z hz
        rw [Function.update_self] at hz
        by_contra! h
        exact hv (mem_filter.mpr ⟨mem_univ _,by rw [← hz]; exact hmatch z h p hp⟩)
      have hd : m ∣ L := (Nat.ordProj_dvd t p).trans ht
      have hcap := two_bins hL hd A (by
        intro i hi j hj
        obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
        obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
        exact ⟨hi₁.trans hj₁.symm,hi₂.trans hj₂.symm⟩)
      have hc : (A.card:ℝ) * (1/(L:ℝ)^2) ≤ (1/(p^t.factorization p:ℝ))^2 := by
        simpa [m] using hcap
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hc hW) ?_)
      · calc
          _ ≤ ∑ v : Cell L, if v ∈ A then (1/(L:ℝ)^2)*W else 0 := by
            refine sum_le_sum fun v _ => ?_
            split
            · exact mul_le_mul_of_nonneg_left (hi v) (uniform_pos _ _)
            · exact mul_nonpos_of_nonneg_of_nonpos (uniform_pos _ _) (hzero v (by assumption))
          _ = _ := by
            rw [← sum_filter]
            have hh : univ.filter (fun v => v ∈ A) = A := by ext; simp
            rw [hh,sum_const,nsmul_eq_mul,← mul_assoc]
      · exact (mul_prod_erase S (fun q => (1/(q^t.factorization q:ℝ))^2) hp).le
    · refine le_trans (sum_le_sum (s := univ) (fun v _ =>
        mul_le_mul_of_nonneg_left (ih hmatch hl (fun q hq =>
          (List.mem_cons.mp (hs q hq)).resolve_left (by rintro rfl; exact hp hq))
          (Function.update y p v)) (uniform_pos _ _))) ?_
      rw [← sum_mul,uniform_sum hL,one_mul]

theorem mean_first (hL : 0 < L) {m : ℕ} (hd : m ∣ L)
    (f : Point L → ℝ) (hf : ∀ z, f z ≤ 1) (p : ℕ) (l : List ℕ)
    (hv : ∀ q ∈ l, ∀ z b, f (Function.update z q b) = f z)
    (y : Point L)
    (ha : ∀ i j : Cell L, i.2 = j.2 → 0 < f (Function.update y p i) →
      0 < f (Function.update y p j) → i.1.val ≡ j.1.val [MOD m]) :
    mean uniform f (p :: l) y ≤ 1/m := by
  have hs (z : Point L) : mean uniform f l z = f z := by
    induction l generalizing z with
    | nil => rfl
    | cons q l ih =>
      rw [mean]
      have he (v : Cell L) : mean uniform f l (Function.update z q v) = f z :=
        (ih (fun r hr => hv r (List.mem_cons_of_mem q hr)) _).trans (hv q List.mem_cons_self z v)
      simp_rw [he]
      rw [← sum_mul,uniform_sum hL,one_mul]
  let A := univ.filter fun i : Cell L => 0 < f (Function.update y p i)
  have hc := one_bin hL hd A (fun i hi j hj h => ha i j h (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [mean]
  simp_rw [hs]
  refine le_trans ?_ hc
  calc
    _ ≤ ∑ v : Cell L, if v ∈ A then 1/(L:ℝ)^2 else 0 := by
      refine sum_le_sum fun v _ => ?_
      split
      · exact mul_le_of_le_one_right (uniform_pos _ _) (hf _)
      · rename_i hn
        refine mul_nonpos_of_nonneg_of_nonpos (uniform_pos _ _) (le_of_not_gt fun h => ?_)
        exact hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    _ = _ := by
      rw [← sum_filter]
      have hh : univ.filter (fun v => v ∈ A) = A := by ext; simp
      rw [hh,sum_const,nsmul_eq_mul]

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.uniform_pos
#print axioms Erdos11.OrderFront.uniform_sum
#print axioms Erdos11.OrderFront.assemble_exists
#print axioms Erdos11.OrderFront.decode_mod
#print axioms Erdos11.OrderFront.decode_digit
#print axioms Erdos11.OrderFront.decode_update
#print axioms Erdos11.OrderFront.mean_mono
#print axioms Erdos11.OrderFront.mean_sum
#print axioms Erdos11.OrderFront.mean_bins
#print axioms Erdos11.OrderFront.mean_first
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront
open Erdos11.Ordered

variable {L : ℕ}

private theorem list_split {p : ℕ} (hp : p ≤ L) :
    ∃ u l : List ℕ, List.range (L+1) = u ++ p :: l ∧
      (∀ q ∈ u, q < p) ∧ (∀ q ∈ l, p < q) ∧ (p :: l).Nodup ∧
      (∀ q, p ≤ q → q ≤ L → q ∈ p :: l) := by
  obtain ⟨u,l,he⟩ := List.mem_iff_append.mp (List.mem_range.mpr (Nat.lt_succ_of_le hp))
  have h : (List.range (L+1)).Pairwise (· < ·) := List.pairwise_lt_range
  rw [he,List.pairwise_append] at h
  have hu (q : ℕ) (hq : q ∈ u) : q < p := h.2.2 q hq p List.mem_cons_self
  refine ⟨u,l,he,hu,(List.pairwise_cons.mp h.2.1).1,h.2.1.imp Nat.ne_of_lt,?_⟩
  intro q hq hq'
  have hm := List.mem_range.mpr (Nat.lt_succ_of_le hq')
  rw [he,List.mem_append] at hm
  exact hm.resolve_left fun ha => not_lt.mpr hq (hu q ha)

def table (R : Finset (ℕ × ℕ)) (t : ℕ) (z : Point L) : ℝ :=
  if ((decode z).1 % t, (decode z).2 % t) ∈ R then 1 else 0

theorem table_pos (R : Finset (ℕ × ℕ)) (t : ℕ) (z : Point L) : 0 ≤ table R t z := by
  unfold table
  split <;> norm_num

theorem ordered_table {t : ℕ} (hL : 0 < L) (ht : 1 < t) (hd : t ∣ L)
    (R : Finset (ℕ × ℕ)) :
    OrderedScore uniform (List.range (L+1)) (fresh t) (table (L:=L) R t)
      (R.card * ∏ p ∈ fresh t, (1/(p ^ t.factorization p : ℝ)) ^ 2) := by
  have hle {p : ℕ} (hp : p ∈ t.primeFactors) : p ≤ L :=
    Nat.le_of_dvd hL ((Nat.mem_primeFactors.mp hp).2.1.trans hd)
  obtain ⟨u,l,he,hu,hl,hn,hs⟩ := list_split (hle (jump_spec ht).1)
  refine ⟨u,lastJump t,l,he,mem_filter.mpr ⟨(jump_spec ht).1,le_rfl⟩,
    fun q hq hq' => not_lt.mpr (mem_filter.mp hq').2 (hu q hq),?_,?_⟩
  · intro q hq hq' z b
    have h := decode_update hL hd (p:=q)
      (fun h => hq' (mem_filter.mpr ⟨h,(hl q hq).le⟩)) z b
    unfold table
    rw [show (decode (Function.update z q b)).1 % t = (decode z).1 % t from h.1,
      show (decode (Function.update z q b)).2 % t = (decode z).2 % t from h.2]
  intro y
  let f (a : ℕ × ℕ) (z : Point L) : ℝ :=
    if ((decode z).1 % t, (decode z).2 % t) = a then 1 else 0
  refine (mean_mono (lastJump t :: l) y
    (g:=fun z => ∑ a ∈ R, f a z) (fun z => by simp [f,table])).trans ?_
  rw [mean_sum]
  have hbound (a : ℕ × ℕ) : mean uniform (f a) (lastJump t :: l) y ≤
      ∏ p ∈ fresh t, (1/(p ^ t.factorization p : ℝ)) ^ 2 := by
    refine mean_bins hL hd (f a) (fun z => by unfold f; split <;> norm_num) a.1 a.2
      ?_ _ hn (fun p hp => hs p (mem_filter.mp hp).2 (hle (mem_filter.mp hp).1)) y
    intro z hz p hp
    have ha : ((decode z).1 % t, (decode z).2 % t) = a := by
      by_contra h
      simp [f,h] at hz
    rw [← ha]
    have hm := decode_mod hL hd (mem_filter.mp hp).1 z
    exact ⟨hm.1.symm.trans ((Nat.mod_modEq _ _).symm.of_dvd (Nat.ordProj_dvd t p)),
      hm.2.symm.trans ((Nat.mod_modEq _ _).symm.of_dvd (Nat.ordProj_dvd t p))⟩
  refine (sum_le_sum (s:=R) fun a _ => hbound a).trans ?_
  rw [sum_const,nsmul_eq_mul]

def LocalTest (q : ℕ) (f : ℕ → ℕ → Prop) : Prop :=
  ∀ i j a b, i ≡ a [MOD q-1] → j ≡ b [MOD q*(q-1)] →
    (i ≡ a [MOD q] → (f i j ↔ f a b)) ∧ (f i j → f a b → i ≡ a [MOD q])

open scoped Classical in
def trial (f : ℕ → ℕ → Prop) (z : Point L) : ℝ :=
  if f (decode z).1 (decode z).2 then 1 else 0

theorem trial_pos (f : ℕ → ℕ → Prop) (z : Point L) : 0 ≤ trial f z := by
  unfold trial
  split <;> norm_num

theorem coprime_prev {q : ℕ} (hq : q.Prime) : q.Coprime (q-1) :=
  hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt) (Nat.sub_lt hq.pos Nat.one_pos))

theorem ordered_trial {q : ℕ} {f : ℕ → ℕ → Prop} (hL : 0 < L) (hq : q.Prime)
    (hd : q*(q-1) ∣ L) (hf : LocalTest q f) :
    OrderedScore uniform (List.range (L+1)) {q} (trial (L:=L) f) (1/q) := by
  classical
  have hqL : q ∣ L := (dvd_mul_right q (q-1)).trans hd
  have hqp : q-1 ∣ L := (dvd_mul_left (q-1) q).trans hd
  obtain ⟨u,l,he,hu,hl,_,_⟩ := list_split (Nat.le_of_dvd hL hqL)
  have hg (v : ℕ) (hv : v ∈ l) (z : Point L) (b : Cell L) :
      trial f (Function.update z v b) = trial f z := by
    have hn : v ∉ (q*(q-1)).primeFactors := by
      intro hm
      obtain ⟨hp,hv',_⟩ := Nat.mem_primeFactors.mp hm
      have hg' := hl v hv
      rcases hp.dvd_mul.mp hv' with h|h
      · exact not_lt.mpr (Nat.le_of_dvd hq.pos h) hg'
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h
        omega
    have hs := decode_update hL hd hn z b
    have he' := (hf _ _ _ _ (hs.1.of_dvd (dvd_mul_left _ _)) hs.2).1
      (hs.1.of_dvd (dvd_mul_right _ _))
    unfold trial
    simp only [he']
  refine ⟨u,q,l,he,mem_singleton_self q,fun v hv hv' =>
    (hu v hv).ne (mem_singleton.mp hv'),fun v hv _ => hg v hv,?_⟩
  intro y
  refine mean_first hL hqL _ (fun z => by unfold trial; split <;> norm_num) q l hg y ?_
  intro i j hij hi hj
  have hn : q ∉ (q-1).primeFactors := fun h =>
    hq.coprime_iff_not_dvd.mp (coprime_prev hq) (Nat.mem_primeFactors.mp h).2.1
  have hi' := decode_update hL hqp hn y i
  have hj' := decode_update hL hqp hn y j
  have hi'' := decode_digit hL hq hqL y i
  have hj'' := decode_digit hL hq hqL y j
  have hs := hi''.2
  rw [hij] at hs
  refine hi''.1.symm.trans (Nat.ModEq.trans ?_ hj''.1)
  refine (hf _ _ _ _ (hi'.1.trans hj'.1.symm)
    ((Nat.modEq_and_modEq_iff_modEq_mul (coprime_prev hq)).mp
      ⟨hs.trans hj''.2.symm,hi'.2.trans hj'.2.symm⟩)).2 ?_ ?_
  · by_contra hc
    simp [trial,hc] at hi
  · by_contra hc
    simp [trial,hc] at hj

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.table_pos
#print axioms Erdos11.OrderFront.ordered_table
#print axioms Erdos11.OrderFront.trial_pos
#print axioms Erdos11.OrderFront.coprime_prev
#print axioms Erdos11.OrderFront.ordered_trial
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront
open Erdos11.Ordered

private def cap (q : ℕ) : ℝ := if q.Prime then reserve q else 0

private theorem cap_lt (q : ℕ) : cap q < 1 := by
  unfold cap
  split
  · rename_i h
    linarith only [reserve_lt h]
  · norm_num

private theorem singleton_cost {q : ℕ} (hq : q.Prime) (h : 100000 < q) :
    (1:ℝ)/q ≤ reserve q / 4 * (1-cap q) := by
  rw [cap,ite_eq_left hq]
  have hq' : (100000:ℝ) < q := by exact_mod_cast h
  have hp : (0:ℝ) < q := by linarith
  have h₁ := Real.sqrt_pos.mpr hp
  have h₂ := Real.sqrt_pos.mpr h₁
  have hs : 16 ≤ √(q:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hq'])
  have hroot : √(√(q:ℝ)) ≤ √(q:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨h₁.le, by nlinarith only [hs]⟩
  have hbound : 16 * √(√(q:ℝ)) ≤ q := by
    nlinarith only [hroot,mul_le_mul_of_nonneg_right hs h₁.le,Real.sq_sqrt hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ 1 - reserve q by linarith only [reserve_lt hq])
      (div_nonneg (reserve_pos hq.pos).le (by norm_num)))
  unfold reserve
  field_simp
  linarith only [hbound]

private theorem table_cost {K : ℝ} (hK : 0 < K) {t n : ℕ} (ht : 1 < t)
    (hn : n * (1+4*Real.log t) ≤ K*t) :
    n * (∏ p ∈ fresh t, (1 / (p ^ t.factorization p : ℝ)) ^ 2) ≤
      K * Real.exp 70 * charge t * ∏ p ∈ fresh t, (1-cap p) := by
  have hcap : ∏ p ∈ fresh t, (1-cap p) = ∏ p ∈ fresh t, (1-reserve p) := by
    refine prod_congr rfl fun p hp => ?_
    rw [cap,ite_eq_left (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)]
  rw [hcap]
  have hn' : (n:ℝ) ≤ K * Real.exp 70 * (t * allowance t) := by
    calc
      (n:ℝ) = n * 1 := (mul_one _).symm
      _ ≤ n * (Real.exp 70 * allowance t * (1+4*Real.log t)) :=
        mul_le_mul_of_nonneg_left (allowance_lower ht) (Nat.cast_nonneg _)
      _ = n * (1+4*Real.log t) * (Real.exp 70 * allowance t) := by ring
      _ ≤ K*t * (Real.exp 70 * allowance t) := mul_le_mul_of_nonneg_right hn
        (mul_pos (Real.exp_pos _) (allowance_pos t)).le
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right hn' (prod_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [mul_assoc (K * Real.exp 70), mul_assoc (K * Real.exp 70)]
  exact mul_le_mul_of_nonneg_left (reserve_charge ht) (mul_pos hK (Real.exp_pos _)).le

private def support (I U : Finset ℕ) : (I ⊕ (U × Bool)) → Finset ℕ :=
  Sum.elim (fun t => fresh t.val) (fun h => {h.1.val})

private def weight (I U : Finset ℕ) (C : ℝ) : (I ⊕ (U × Bool)) → ℝ :=
  Sum.elim (fun t => C * charge t.val) (fun h => reserve h.1.val / 4)

private theorem support_cost (I U : Finset ℕ) (C : ℝ) (hU : ∀ q ∈ U, q.Prime)
    (hI : ∀ p : ℕ, p.Prime → C * ∑ t ∈ I, load p t ≤ reserve p / 2) (p : ℕ) :
    ∑ j with p ∈ support I U j, weight I U C j ≤ cap p := by
  classical
  by_cases hp : p.Prime
  · rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,cap,ite_eq_left hp]
    have ha : ∑ t : I, (if p ∈ fresh t.val then C * charge t.val else 0) ≤ reserve p / 2 := by
      refine le_trans ?_ (hI p hp)
      rw [← sum_coe_sort I (load p),mul_sum]
      exact sum_le_sum fun t _ => by simp only [load,mul_ite,mul_zero,le_refl]
    have hb : ∑ t : U, ∑ _ : Bool, (if p ∈ ({t.val} : Finset ℕ) then reserve t.val / 4 else 0)
        ≤ reserve p / 2 := by
      simp only [mem_singleton,Fintype.sum_bool,sum_add_distrib]
      rw [sum_coe_sort U (fun q => if p = q then reserve q / 4 else 0),
        sum_ite_eq]
      split
      · linarith
      · exact (by simpa only [add_zero] using (half_pos (reserve_pos hp.pos)).le)
    exact (add_le_add ha hb).trans_eq (add_halves _)
  · rw [cap,ite_eq_right hp]
    refine le_of_eq (sum_eq_zero fun j hj => ?_)
    have hm := (mem_filter.mp hj).2
    cases j with
    | inl t => exact (hp (Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1)).elim
    | inr h =>
      have he : p = h.1.val := mem_singleton.mp hm
      exact (hp (he.symm ▸ hU h.1.val h.1.property)).elim

set_option maxHeartbeats 800000 in
theorem avoid_large_grids (K : ℝ) (hK : 0 < K) :
    ∃ T : ℕ, ∀ (I U : Finset ℕ) (R : ℕ → Finset (ℕ × ℕ)) (A : ℕ → Bool → ℕ → ℕ → Prop),
      (∀ t ∈ I, T ≤ t ∧ (R t).card * (1 + 4 * Real.log t) ≤ K*t) →
      (∀ q ∈ U, q.Prime ∧ 100000 < q ∧ ∀ b, LocalTest q (A q b)) →
      ∃ i j : ℕ, (∀ t ∈ I, (i%t,j%t) ∉ R t) ∧ (∀ q ∈ U, ∀ b, ¬ A q b i j) := by
  classical
  let C := K * Real.exp 70
  have hC : 0 < C := mul_pos hK (Real.exp_pos _)
  obtain ⟨T,hT⟩ := uniform_tail C hC
  refine ⟨max 2 T,?_⟩
  intro I U R A hI hU
  have hI' (t : ℕ) (ht : t ∈ I) : 1 < t := (le_max_left 2 T).trans (hI t ht).1
  let L := (∏ t ∈ I, t) * (∏ q ∈ U, q*(q-1))
  have hL : 0 < L := Nat.mul_pos (prod_pos fun t ht => Nat.zero_lt_of_lt (hI' t ht))
    (prod_pos fun q hq => Nat.mul_pos (hU q hq).1.pos (Nat.sub_pos_of_lt (hU q hq).1.one_lt))
  have hdI (t : ℕ) (ht : t ∈ I) : t ∣ L :=
    (dvd_prod_of_mem (fun t => t) ht).trans (dvd_mul_right _ _)
  have hdU (q : ℕ) (hq : q ∈ U) : q*(q-1) ∣ L :=
    (dvd_prod_of_mem (fun q => q*(q-1)) hq).trans (dvd_mul_left _ _)
  let F : (I ⊕ (U × Bool)) → Point L → ℝ :=
    Sum.elim (fun t => table (R t.val) t.val) (fun h => trial (A h.1.val h.2))
  let p : (I ⊕ (U × Bool)) → ℝ :=
    Sum.elim (fun t => (R t.val).card * ∏ q ∈ fresh t.val,
      (1 / (q ^ t.val.factorization q : ℝ)) ^ 2) (fun h => 1/h.1.val)
  have hf (i) (y : Point L) : 0 ≤ F i y := by
    cases i with
    | inl t => exact table_pos _ _ _
    | inr h => exact trial_pos _ _
  have ho (i) : OrderedScore uniform (List.range (L+1)) (support I U i) (F i) (p i) := by
    cases i with
    | inl t => exact ordered_table hL (hI' t.val t.property) (hdI t.val t.property) _
    | inr h =>
      exact ordered_trial hL (hU h.1.val h.1.property).1 (hdU h.1.val h.1.property)
        ((hU h.1.val h.1.property).2.2 h.2)
  have hp (i) : 0 ≤ p i := by
    cases i with
    | inl t => exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _)
    | inr h => exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hw (i) : 0 ≤ weight I U C i := by
    cases i with
    | inl t => exact mul_nonneg hC.le (charge_nonneg _)
    | inr h => exact div_nonneg (reserve_pos (hU h.1.val h.1.property).1.pos).le (by norm_num)
  have hl := support_cost I U C (fun q hq => (hU q hq).1)
    (hT I (fun t ht => (le_max_right 2 T).trans (hI t ht).1))
  have hb (i) : p i ≤ weight I U C i * ∏ q ∈ support I U i, (1 - cap q) := by
    cases i with
    | inl t => exact table_cost hK (hI' t.val t.property) (hI t.val t.property).2
    | inr h =>
      simp only [p,weight,support,Sum.elim_inr,prod_singleton]
      exact singleton_cost (hU h.1.val h.1.property).1 (hU h.1.val h.1.property).2.1
  obtain ⟨y,hy⟩ := exists_ordered_assignment_of_budget uniform_pos (uniform_sum hL)
    hf ho hp hw cap_lt hl hb
  have hv (i) : F i y < 1 := by
    have hs : Clique (compatible (support I U)) {i} := by
      intro j hj k hk hne
      exact (hne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)).elim
    simpa only [sum_singleton] using hy {i} hs
  refine ⟨(decode y).1,(decode y).2,?_,?_⟩
  · intro t ht hm
    have h : table (R t) t y < 1 := hv (.inl ⟨t,ht⟩)
    simp [table,hm] at h
  · intro q hq b hm
    have h : trial (A q b) y < 1 := hv (.inr (⟨q,hq⟩,b))
    simp [trial,hm] at h

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.avoid_large_grids
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront

def Step (D : ℕ) : Prop :=
  0 < D ∧ (∀ n : ℕ, 1 < n → n ≤ 100000 → n*(n-1) ∣ D) ∧
  (∀ n : ℕ, 0 < n → n ≤ 100000 → n ∣ D) ∧
  (∀ q : ℕ, q.Prime → 100000 < q → q.Coprime D)

private theorem factorial_clear {q : ℕ} (hq : q.Prime) (n : ℕ) (hl : n < q) :
    q.Coprime (Nat.factorial n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hl)).mul_right
      (ih (by omega))

private theorem step_of_cutoff (N : ℕ) : ∃ D : ℕ,
    0 < D ∧ (∀ n : ℕ, 1 < n → n ≤ N → n*(n-1) ∣ D) ∧
    (∀ n : ℕ, 0 < n → n ≤ N → n ∣ D) ∧
    (∀ q : ℕ, q.Prime → N < q → q.Coprime D) := by
  refine ⟨(Nat.factorial N)^2,pow_pos (Nat.factorial_pos _) _,?_,?_,?_⟩
  · intro n hn h
    rw [pow_two]
    exact mul_dvd_mul (Nat.dvd_factorial (by omega) h)
      (Nat.dvd_factorial (by omega) (by omega))
  · intro n hn h
    exact (Nat.dvd_factorial hn h).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  · intro q hq h
    exact (factorial_clear hq _ h).pow_right 2

theorem step_exists : ∃ D, Step D := step_of_cutoff 100000

theorem small_miss {P : Finset ℕ} (hp : OddPrimes P) (r : ℕ → ℕ) :
    ∃ a g : ℕ, 0 < g ∧ g ≤ 3 ∧
      ∀ p ∈ P, p ≤ 100000 → ¬ (2 ^ a + 2 ^ (a+g) ≡ r p [MOD p^2]) := by
  classical
  let S := P.filter fun p => p ≤ 100000
  have hs : OddPrimes S := fun p h => hp p (mem_filter.mp h).1
  have hn : ¬ ∀ i : ℕ, ∃ p ∈ S, 2^i + 2^(i+oddGap (r 3)) ≡ r p [MOD p^2] := by
    intro hc
    obtain ⟨c,he⟩ := diagonal_erase_three (r:=r) hs 0 hc
    obtain ⟨W,hW,hl,hp'⟩ := cover_further_wieferich
      (fun p h => hs p (mem_erase.mp h).2) he
    obtain ⟨p,ph⟩ := card_pos.mp (show 0 < W.card by omega)
    exact not_le.mpr (hp' p ph).2 (mem_filter.mp (mem_erase.mp (hW ph)).2).2
  obtain ⟨a,ha⟩ := not_forall.mp hn
  refine ⟨a,oddGap (r 3),?_,?_,fun p h h' he => ha ⟨p,mem_filter.mpr ⟨h,h'⟩,he⟩⟩
  all_goals unfold oddGap; split <;> omega

theorem shift_same {p d a b i j i' j' : ℕ} (hp : p.Prime) (ho : Odd p)
    (hi : i ≡ i' [MOD squareOrder p]) (hj : j ≡ j' [MOD squareOrder p]) :
    2^(a+d*i)+2^(b+d*j) ≡ 2^(a+d*i')+2^(b+d*j') [MOD p^2] :=
  ((pow_two_modEq_iff hp ho _ _).mpr ((hi.mul_left d).add_left a)).add
    ((pow_two_modEq_iff hp ho _ _).mpr ((hj.mul_left d).add_left b))

theorem step_preserves {d p a b : ℕ} (hd : Step d) (hp : p.Prime) (ho : Odd p)
    (hs : p ≤ 100000) (i j : ℕ) :
    2^(a+d*i)+2^(b+d*j) ≡ 2^a+2^b [MOD p^2] := by
  have hv := (squareOrder_dvd hp ho).trans (hd.2.1 p hp.one_lt hs)
  exact ((pow_two_modEq_iff hp ho _ _).mpr
    (Nat.add_modEq_left_iff.mpr (hv.trans (dvd_mul_right _ _)))).add
      ((pow_two_modEq_iff hp ho _ _).mpr
      (Nat.add_modEq_left_iff.mpr (hv.trans (dvd_mul_right _ _))))

def extra (r : ℕ → ℕ) (a b d q : ℕ) : Bool → ℕ → ℕ → Prop
  | false, i, j => a+d*i ≡ b+d*j [MOD q]
  | true, i, j => ¬ Wieferich q ∧ 2^(a+d*i)+2^(b+d*j) ≡ r q [MOD q^2]

theorem extra_local {d q : ℕ} (hd : Step d) (hq : q.Prime) (hl : 100000 < q)
    (r : ℕ → ℕ) (a b : ℕ) (v : Bool) : LocalTest q (extra r a b d q v) := by
  intro i j s t hi hj
  have hc := hd.2.2.2 q hq hl
  have hj' := ((hj.of_dvd (dvd_mul_right _ _)).mul_left d).add_left b
  have ho := hq.odd_of_ne_two (by omega)
  cases v with
  | false =>
    constructor
    · intro hh
      have hi' := (hh.mul_left d).add_left a
      exact ⟨fun h => hi'.symm.trans ((Nat.ModEq.trans h hj')),
        fun h => hi'.trans (Nat.ModEq.trans h hj'.symm)⟩
    · intro h h'
      apply Nat.ModEq.cancel_left_of_coprime hc
      exact Nat.ModEq.add_left_cancel' a
        ((Nat.ModEq.trans h hj').trans (Nat.ModEq.symm h'))
  | true =>
    have hv := squareOrder_dvd hq ho
    have hj'' := hj.of_dvd hv
    constructor
    · intro hh
      have hs := (Nat.modEq_and_modEq_iff_modEq_mul (coprime_prev hq)).mp ⟨hh,hi⟩
      have he := shift_same (a:=a) (b:=b) (d:=d) hq ho (hs.of_dvd hv) hj''
      exact ⟨fun h => ⟨h.1,he.symm.trans h.2⟩,fun h => ⟨h.1,he.trans h.2⟩⟩
    · intro h h'
      have hv' : q ∣ squareOrder q := by_contra fun hn => h.1 ((wieferich_iff hq ho).mpr hn)
      have hb := (pow_two_modEq_iff hq ho _ _).mpr ((hj''.mul_left d).add_left b)
      have ha := (pow_two_modEq_iff hq ho _ _).mp (hb.add_right_cancel (h.2.trans h'.2.symm))
      exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' a (ha.of_dvd hv'))

private theorem large_divisor {k : ℕ} (hk : 3 < k) :
    ∃ n, n ∣ k ∧ 3 < n ∧ (n ≤ 100000 ∨ n.Prime) := by
  obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  by_cases hp' : 3 < p
  · exact ⟨p,⟨m,hm⟩,hp',Or.inr hp⟩
  have hm' : m ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hm
    omega
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd hm'
  rw [hm]
  by_cases hq'' : 3 < q
  · exact ⟨q,hq'.trans (dvd_mul_left _ _),hq'',Or.inr hq⟩
  refine ⟨p*q,mul_dvd_mul_left _ hq',?_,Or.inl ?_⟩
  · exact lt_of_lt_of_le (by decide : 3 < 2*2) (Nat.mul_le_mul hp.two_le hq.two_le)
  · exact (Nat.mul_le_mul (le_of_not_gt hp') (le_of_not_gt hq'')).trans (by decide)

theorem zero_excluded {d p a g i j : ℕ} (hd : Step d)
    (hp : p.Prime) (ho : Odd p) (hg : 0 < g) (hg' : g ≤ 3) (hl : 8 ≤ squareOrder p)
    (ha : ∀ q ∈ (squareOrder p).primeFactors, 100000 < q →
      ¬ (a+d*i ≡ a+g+d*j [MOD q])) :
    ¬ (2^(a+d*i)+2^(a+g+d*j) ≡ 0 [MOD p^2]) := by
  intro he
  obtain ⟨k,hk,hm⟩ := pair_zero_half_period hp ho he
  obtain ⟨n,hn,hn',hn''⟩ := large_divisor (show 3 < k by omega)
  have hv : a+d*i ≡ a+g+d*j [MOD n] :=
    (Nat.modEq_add_modulus_iff.mp (hm.of_dvd (dvd_mul_left k 2))).of_dvd hn
  by_cases hs : n ≤ 100000
  · have hv' := hd.2.2.1 n (by omega) hs
    have hi : a+d*i ≡ a [MOD n] := Nat.add_modEq_left_iff.mpr (hv'.trans (dvd_mul_right _ _))
    have hj : a+g+d*j ≡ a+g [MOD n] := Nat.add_modEq_left_iff.mpr (hv'.trans (dvd_mul_right _ _))
    exact Nat.not_dvd_of_pos_of_lt hg (by omega : g < n)
      (Nat.left_modEq_add_iff.mp (hi.symm.trans (hv.trans hj)))
  · refine ha n (Nat.mem_primeFactors.mpr ⟨hn''.resolve_left hs,?_,by omega⟩)
      (lt_of_not_ge hs) hv
    rw [hk]
    exact hn.trans (dvd_mul_left _ _)

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.step_exists
#print axioms Erdos11.OrderFront.small_miss
#print axioms Erdos11.OrderFront.shift_same
#print axioms Erdos11.OrderFront.step_preserves
#print axioms Erdos11.OrderFront.extra_local
#print axioms Erdos11.OrderFront.zero_excluded
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront

def labels (P : Finset ℕ) (r : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (moreW P).filter fun p => squareOrder p = t ∧ ¬ r p ≡ 0 [MOD p^2]

def unitCount (P : Finset ℕ) (r : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ p ∈ labels P r t, (pairHits t p (r p)).card

def shifted (a b d t p r : ℕ) : Finset (ℕ × ℕ) :=
  (range t ×ˢ range t).filter fun z =>
    2^(a+d*z.1) + 2^(b+d*z.2) ≡ r [MOD p^2]

def grids (P : Finset ℕ) (r : ℕ → ℕ) (a b d t : ℕ) : Finset (ℕ × ℕ) :=
  (labels P r t).biUnion fun p => shifted a b d t p (r p)

theorem extra_prime {p : ℕ} {P : Finset ℕ} (h : p ∈ moreW P) :
    p ∈ P ∧ Wieferich p := by
  classical
  exact mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2

private theorem quotient_eq {d t a i j : ℕ} (hd : 0 < d)
    (hm : (a+d*i)%t = (a+d*j)%t)
    (he : (a%t+d*i)/t = (a%t+d*j)/t) : i = j := by
  have h₁ := Nat.mod_add_div (a%t+d*i) t
  have h₂ := Nat.mod_add_div (a%t+d*j) t
  rw [Nat.mod_add_mod,hm,he] at h₁
  rw [Nat.mod_add_mod] at h₂
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (h₁.symm.trans h₂))

private theorem quotient_bound {a d t i : ℕ} (ht : 0 < t) (hi : i ∈ range t) :
    (a%t+d*i)/t ∈ range (d+1) := by
  rw [mem_range,Nat.div_lt_iff_lt_mul ht,add_mul,one_mul,add_comm (d*t)]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mod_lt a ht)
    (Nat.mul_le_mul_left d (mem_range.mp hi).le)

theorem shifted_bound {d p t : ℕ} (hd : 0 < d) (hp : p.Prime) (ho : Odd p)
    (he : squareOrder p = t) (a b r : ℕ) :
    (shifted a b d t p r).card ≤ (d+1)^2 * (pairHits t p r).card := by
  subst t
  let t := squareOrder p
  have ht : 0 < t := squareOrder_pos hp ho
  have h : (shifted a b d t p r).card ≤
      (pairHits t p r ×ˢ range (d+1) ×ˢ range (d+1)).card := by
    refine card_le_card_of_injOn
      (fun z => (((a+d*z.1)%t,(b+d*z.2)%t),(a%t+d*z.1)/t,(b%t+d*z.2)/t)) ?_ ?_
    · intro z hz
      obtain ⟨hm,hz'⟩ := mem_filter.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hm
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ ht),mem_range.mpr (Nat.mod_lt _ ht)⟩,?_⟩,
        mem_product.mpr ⟨quotient_bound ht hi,quotient_bound ht hj⟩⟩
      exact (((pow_two_modEq_iff hp ho _ _).mpr (Nat.mod_modEq _ _)).add
        ((pow_two_modEq_iff hp ho _ _).mpr (Nat.mod_modEq _ _))).trans hz'
    · intro z _ w _ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (quotient_eq hd e.1.1 e.2.1) (quotient_eq hd e.1.2 e.2.2)
  rw [card_product,card_product,card_range,← pow_two,mul_comm] at h
  exact h

theorem grids_bound {d : ℕ} (hd : 0 < d) (P : Finset ℕ) (r : ℕ → ℕ) (a b t : ℕ) :
    (grids P r a b d t).card ≤ (d+1)^2 * unitCount P r t := by
  unfold grids unitCount
  rw [mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun p h => ?_)
  obtain ⟨ph,he,_⟩ := mem_filter.mp h
  obtain ⟨hp,ho,_⟩ := (extra_prime ph).2
  exact shifted_bound hd hp ho he a b (r p)

theorem grids_hit {P : Finset ℕ} {p a b d i j : ℕ} {r : ℕ → ℕ} (ph : p ∈ moreW P)
    (hn : ¬ r p ≡ 0 [MOD p^2])
    (he : 2^(a+d*i)+2^(b+d*j) ≡ r p [MOD p^2]) :
    (i % squareOrder p,j % squareOrder p) ∈ grids P r a b d (squareOrder p) := by
  obtain ⟨hp,ho,_⟩ := (extra_prime ph).2
  have ht := squareOrder_pos hp ho
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ph,rfl,hn⟩,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht),mem_range.mpr (Nat.mod_lt _ ht)⟩,
      (shift_same hp ho (Nat.mod_modEq i _) (Nat.mod_modEq j _)).trans he⟩⟩

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.extra_prime
#print axioms Erdos11.OrderFront.shifted_bound
#print axioms Erdos11.OrderFront.grids_bound
#print axioms Erdos11.OrderFront.grids_hit
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront

def auxiliaries (P : Finset ℕ) : Finset ℕ :=
  (P ∪ (moreW P).biUnion fun p => (squareOrder p).primeFactors).filter fun q => 100000 < q

theorem auxiliaries_prime {P : Finset ℕ} (hp : OddPrimes P) {q : ℕ}
    (h : q ∈ auxiliaries P) : q.Prime ∧ 100000 < q := by
  obtain ⟨hm,hl⟩ := mem_filter.mp h
  refine ⟨?_,hl⟩
  rcases mem_union.mp hm with h'|h'
  · exact (hp q h').1
  · obtain ⟨p,_,hq⟩ := mem_biUnion.mp h'
    exact Nat.prime_of_mem_primeFactors hq

private theorem lift_bound {P : Finset ℕ} {r : ℕ → ℕ} {K : ℝ} {t d : ℕ}
    (hd : 0 < d) (ht : 1 < t)
    (h : (1+4*Real.log t) * unitCount P r t ≤ K*t) (a b : ℕ) :
    (grids P r a b d t).card * (1+4*Real.log t) ≤ ((d:ℝ)+1)^2 * K*t := by
  have hl := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have h' : ((grids P r a b d t).card : ℝ) ≤ ((d:ℝ)+1)^2 * unitCount P r t := by
    exact_mod_cast grids_bound hd P r a b t
  refine (mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ 1+4*Real.log t)).trans ?_
  rw [mul_assoc,mul_comm (unitCount P r t : ℝ),mul_assoc _ K]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

set_option maxHeartbeats 800000 in
theorem cover_order_pressure (K : ℝ) (hK : 0 < K) :
    ∃ T : ℕ, 8 ≤ T ∧ ∀ (P : Finset ℕ) (r : ℕ → ℕ), OddPrimes P →
      SquareCover (fun ij : ℕ × ℕ => 2^ij.1+2^ij.2) P r →
      (∃ p ∈ moreW P, squareOrder p < T) ∨
      ∃ t ≥ T, K*t < (1+4*Real.log t) * unitCount P r t := by
  classical
  obtain ⟨d,hd⟩ := step_exists
  obtain ⟨T,hT⟩ := avoid_large_grids (((d:ℝ)+1)^2*K) (by positivity)
  refine ⟨max 8 T,le_max_left _ _,?_⟩
  intro P r hp hc
  by_contra! hn
  obtain ⟨a,g,hg,hg',hs⟩ := small_miss hp r
  let b := a+g
  let I := (moreW P).image squareOrder
  have hI (t : ℕ) (ht : t ∈ I) :
      T ≤ t ∧ (grids P r a b d t).card * (1+4*Real.log t) ≤ ((d:ℝ)+1)^2*K*t := by
    obtain ⟨p,ph,rfl⟩ := mem_image.mp ht
    have hl := hn.1 p ph
    exact ⟨(le_max_right 8 T).trans hl,lift_bound hd.1 (by omega) (hn.2 _ hl) _ _⟩
  have hU (q : ℕ) (hq : q ∈ auxiliaries P) :
      q.Prime ∧ 100000 < q ∧ ∀ v, LocalTest q (extra r a b d q v) := by
    obtain ⟨hq',hl⟩ := auxiliaries_prime hp hq
    exact ⟨hq',hl,extra_local hd hq' hl r a b⟩
  obtain ⟨i,j,hij,haux⟩ := hT I (auxiliaries P) (grids P r a b d) (extra r a b d) hI hU
  obtain ⟨p,ph,he⟩ := hc (a+d*i,b+d*j)
  change 2^(a+d*i) + 2^(b+d*j) ≡ r p [MOD p^2] at he
  obtain ⟨hp',ho⟩ := hp p ph
  by_cases hsmall : p ≤ 100000
  · exact hs p ph hsmall ((step_preserves hd hp' ho hsmall i j).symm.trans he)
  have hx := lt_of_not_ge hsmall
  have hu : p ∈ auxiliaries P := mem_filter.mpr ⟨mem_union_left _ ph,hx⟩
  have hw : Wieferich p := by
    by_contra h
    exact haux p hu true ⟨h,he⟩
  have hm : p ∈ moreW P := mem_erase.mpr ⟨by omega,mem_erase.mpr
    ⟨by omega,mem_filter.mpr ⟨ph,hw⟩⟩⟩
  by_cases hz : r p ≡ 0 [MOD p^2]
  · refine zero_excluded hd hp' ho hg hg' ((le_max_left _ _).trans (hn.1 p hm))
      ?_ (he.trans hz)
    intro q hq hq'
    exact haux q (mem_filter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨p,hm,hq⟩),hq'⟩) false
  · exact hij (squareOrder p) (mem_image.mpr ⟨p,hm,rfl⟩) (grids_hit hm hz he)

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.auxiliaries_prime
#print axioms Erdos11.OrderFront.cover_order_pressure
end

@[expose] public section
noncomputable section
open Finset
namespace Erdos11.OrderFront

theorem labels_bound (P : Finset ℕ) (r : ℕ → ℕ) {t : ℕ} (ht : 1 < t) :
    (1+4*Real.log t) * (labels P r t).card ≤ 3*t := by
  let W := labels P r t
  have hw (p : ℕ) (h : p ∈ W) : Wieferich p ∧ squareOrder p = t :=
    ⟨(extra_prime (mem_filter.mp h).1).2,(mem_filter.mp h).2.1⟩
  have hd (p : ℕ) (h : p ∈ W) : p^2 ∣ 2^t-1 := by
    have h' := hw p h
    rw [← Nat.modEq_iff_dvd' (Nat.two_pow_pos _)]
    have he := (pow_two_modEq_iff h'.1.1 h'.1.2.1 t 0).mpr
      (Nat.modEq_zero_iff_dvd.mpr (dvd_of_eq h'.2))
    rw [pow_zero] at he
    exact he.symm
  have hpos : 0 < 2^t-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega : t ≠ 0))
  have hb : (t^2)^W.card ≤ 2^t := by
    calc
      (t^2)^W.card = ∏ _ ∈ W, t^2 := by rw [prod_const]
      _ ≤ ∏ p ∈ W, p^2 := by
        refine prod_le_prod fun p h => Nat.pow_le_pow_left ?_ _
        rw [← (hw p h).2]
        exact (wieferich_squareOrder_le (hw p h).1).trans (Nat.sub_le _ _)
      _ ≤ 2^t-1 := Nat.le_of_dvd hpos (prime_sq_product W (fun p h => (hw p h).1.1) hd)
      _ ≤ _ := Nat.sub_le _ _
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have h2 : (0:ℝ) < 2 := by norm_num
  have hx := Real.log_le_log (by positivity : (0:ℝ) < ((t:ℝ)^2)^W.card)
    (show ((t:ℝ)^2)^W.card ≤ (2:ℝ)^t by exact_mod_cast hb)
  rw [Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_ofNat] at hx
  have hlow := mul_le_mul_of_nonneg_left (Real.log_le_log h2 ht') (Nat.cast_nonneg W.card)
  have ha : (W.card:ℝ) * 2 ≤ t := by
    refine le_of_mul_le_mul_right ?_ (Real.log_pos (by norm_num : (1:ℝ) < 2))
    linarith only [hx,hlow]
  have hhigh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2) (Nat.cast_nonneg t)
  change (1+4*Real.log t) * W.card ≤ 3*t
  linarith only [ha,hx,hhigh,ht']

private theorem collision_bound {p t h r : ℕ} (hw : Wieferich p)
    (hr : ¬ r ≡ 0 [MOD p^2]) (he : squareOrder p = t) (hh : 0 < h) (ht : h^3 ≤ t) :
    (h:ℝ) * (pairHits t p r).card ≤ 3*t := by
  subst t
  have hb := pairHits_stepanov hw hr (dvd_refl _) hh ht
  have hc := hb.trans (Nat.mul_le_mul_right _ (Nat.sub_le (3*h) 1))
  have hv : h * (pairHits (squareOrder p) p r).card ≤ 3 * squareOrder p := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hh (squareOrder_pos hw.1 hw.2.1))
    convert hc using 1 <;> ring
  exact_mod_cast hv

set_option maxHeartbeats 800000 in
theorem cover_repeated_order (K : ℝ) (hK : 0 < K) :
    ∃ T : ℕ, 8 ≤ T ∧ ∀ (P : Finset ℕ) (r : ℕ → ℕ), OddPrimes P →
      SquareCover (fun ij : ℕ × ℕ => 2^ij.1+2^ij.2) P r →
      (∃ p ∈ moreW P, squareOrder p < T) ∨
      ∃ t ≥ T, ∃ W ⊆ moreW P,
        (∀ p ∈ W, squareOrder p = t ∧ ¬ r p ≡ 0 [MOD p^2] ∧ K < (pairHits t p (r p)).card) ∧
        3*K*t < (1+4*Real.log t) * ∑ p ∈ W, ((pairHits t p (r p)).card : ℝ) ∧
        ∀ h : ℕ, 0 < h → h^3 ≤ t → K*h < (1+4*Real.log t) * W.card := by
  classical
  obtain ⟨T,hl,hT⟩ := cover_order_pressure (6*K) (by positivity)
  refine ⟨T,hl,?_⟩
  intro P r hp hc
  rcases hT P r hp hc with hs|⟨t,ht,hcount⟩
  · exact Or.inl hs
  let F (p : ℕ) : ℝ := (pairHits t p (r p)).card
  let W := (labels P r t).filter fun p => K < F p
  let V := (labels P r t).filter fun p => ¬ K < F p
  have ht' : 1 < t := by omega
  have ht'' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlog := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht')
  have hg : 0 < 1+4*Real.log t := by positivity
  have hw (p : ℕ) (h : p ∈ W) := mem_filter.mp (mem_filter.mp h).1
  have hv : ∑ p ∈ V, F p ≤ (labels P r t).card * K := by
    calc
      ∑ p ∈ V, F p ≤ ∑ _ ∈ V, K :=
        sum_le_sum fun p h => le_of_not_gt (mem_filter.mp h).2
      _ = V.card * K := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hK.le
  have hu : (1+4*Real.log t) * ∑ p ∈ V, F p ≤ 3*t*K := by
    refine (mul_le_mul_of_nonneg_left hv hg.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (labels_bound P r ht') hK.le
  have he : (unitCount P r t : ℝ) = (∑ p ∈ W, F p) + ∑ p ∈ V, F p := by
    rw [unitCount,Nat.cast_sum]
    exact (sum_filter_add_sum_filter_not _ (fun p => K < F p) F).symm
  rw [he,mul_add] at hcount
  have hm : 3*K*t < (1+4*Real.log t) * ∑ p ∈ W, F p := by linarith only [hu,hcount]
  refine Or.inr ⟨t,ht,W,fun p h => (hw p h).1,
    fun p h => ⟨(hw p h).2.1,(hw p h).2.2,(mem_filter.mp h).2⟩,hm,?_⟩
  intro h hh hht
  have hs : (h:ℝ) * ∑ p ∈ W, F p ≤ W.card * (3*(t:ℝ)) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p ph =>
      collision_bound (extra_prime (hw p ph).1).2 (hw p ph).2.2 (hw p ph).2.1 hh hht
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  refine lt_of_mul_lt_mul_right ?_ (by positivity : (0:ℝ) ≤ 3*t)
  calc
    K*h * (3*(t:ℝ)) = h * (3*K*t) := by ring
    _ < h * ((1+4*Real.log t) * ∑ p ∈ W, F p) := mul_lt_mul_of_pos_left hm hh'
    _ = (1+4*Real.log t) * (h * ∑ p ∈ W, F p) := by ring
    _ ≤ (1+4*Real.log t) * (W.card * (3*(t:ℝ))) := mul_le_mul_of_nonneg_left hs hg.le
    _ = _ := by ring

end Erdos11.OrderFront
end

#print axioms Erdos11.OrderFront.labels_bound
#print axioms Erdos11.OrderFront.cover_repeated_order
end
