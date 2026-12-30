module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import PrimeRows

@[expose] public section

open Finset
open scoped ArithmeticFunction.Moebius
namespace Erdos11.Progression

private theorem gcd_mobius (d l : ℕ) (hl : 0 < l) :
    (∑ y ∈ l.divisorsAntidiagonal, (μ y.1 : ℚ) * d.gcd y.2) =
      if l ∣ d then (l.totient : ℚ) else 0 := by
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => if n ∣ d then (n.totient : ℚ) else 0)
    (g := fun n => (d.gcd n : ℚ))).mp ?_ l hl
  intro n hn
  have h : n.divisors.filter (· ∣ d) = (d.gcd n).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hn.ne' (Nat.gcd_dvd_right d n)]
    ext x
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hn.ne', ne_eq,
      not_false_eq_true, and_true]
    tauto
  rw [← sum_filter, h, ← Nat.cast_sum, Nat.sum_totient]

private theorem mobius_orthogonal (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (∑ x ∈ k.divisorsAntidiagonal, ∑ y ∈ l.divisorsAntidiagonal,
      (μ x.1 : ℚ) * (μ y.1 : ℚ) * x.2.gcd y.2) =
      if k = l then (l.totient : ℚ) else 0 := by
  simp_rw [mul_assoc, ← mul_sum, gcd_mobius _ l hl]
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => if n = l then (l.totient : ℚ) else 0)
    (g := fun n => if l ∣ n then (l.totient : ℚ) else 0)).mp ?_ k hk
  intro n hn
  simp [Nat.mem_divisors, hn.ne']

private def coeff (k : ℕ) (x : ℕ × ℕ) : ℚ := (μ k : ℚ) * (μ x.1 : ℚ) * x.2 / k

private theorem coeff_abs (k : ℕ) {x : ℕ × ℕ} (hx : x ∈ k.divisorsAntidiagonal) :
    |coeff k x| ≤ 1 := by
  have hk := (Nat.mem_divisorsAntidiagonal.mp hx).2
  have h1 : |(μ k : ℚ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : |(μ x.1 : ℚ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h3 : (x.2 : ℚ) ≤ k := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk)
      (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
  unfold coeff
  rw [abs_div, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast,
    div_le_iff₀ (by positivity : (0:ℚ) < k), one_mul]
  exact (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_right (abs_nonneg _) h2).trans h1)).trans h3

private theorem coeff_orthogonal (k l : ℕ) (hk : Squarefree k) (hl : Squarefree l) :
    (∑ x ∈ k.divisorsAntidiagonal, ∑ y ∈ l.divisorsAntidiagonal,
      coeff k x * coeff l y / x.2.lcm y.2) =
      if k = l then (l.totient : ℚ) / (l : ℚ)^2 else 0 := by
  calc
    _ = ((μ k : ℚ) * μ l / (k*l : ℚ)) *
        (∑ x ∈ k.divisorsAntidiagonal, ∑ y ∈ l.divisorsAntidiagonal,
          (μ x.1 : ℚ) * (μ y.1 : ℚ) * x.2.gcd y.2) := by
      simp only [mul_sum]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have hx' := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx)
      have hy' := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hy)
      have h0 : (x.2.lcm y.2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hx' hy').ne'
      have h : (x.2.gcd y.2 : ℚ) * x.2.lcm y.2 = (x.2 : ℚ) * y.2 := by
        exact_mod_cast Nat.gcd_mul_lcm x.2 y.2
      unfold coeff
      rw [div_eq_iff h0, mul_assoc _ ((μ x.1 : ℚ) * μ y.1 * _), mul_assoc _ (x.2.gcd y.2 : ℚ), h]
      ring
    _ = _ := by
      rw [mobius_orthogonal k l (Nat.pos_of_ne_zero hk.ne_zero) (Nat.pos_of_ne_zero hl.ne_zero)]
      split_ifs with h
      · subst k
        have hμ : (μ l : ℚ)^2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hl
        rw [← sq, hμ]
        ring
      · rw [mul_zero]

private def ramanujan (k n : ℕ) : ℚ :=
  ∑ x ∈ k.divisorsAntidiagonal, if x.2 ∣ n then coeff k x else 0

private theorem ramanujan_prime {k q : ℕ} (hk : Squarefree k) (hq : q.Prime) (hlt : k < q) :
    ramanujan k q = 1 / (k : ℚ) := by
  unfold ramanujan
  rw [sum_eq_single_of_mem (k,1) (by simp [hk.ne_zero])]
  · have hμ : (μ k : ℚ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hk
    simp [coeff, ← sq, hμ]
  intro x hx h
  apply ite_eq_right
  intro hd
  rcases (Nat.dvd_prime hq).mp hd with h1 | h1
  · have h2 := (Nat.mem_divisorsAntidiagonal.mp hx).1
    rw [h1, mul_one] at h2
    exact h (Prod.ext h2 h1)
  · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk.ne_zero)
      (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
    omega

private def progression (N t a : ℕ) := (range N).filter (fun n => n ≡ a [MOD t])

private theorem progression_card (N t a : ℕ) (ht : 0 < t) :
    |((progression N t a).card : ℚ) - (N : ℚ)/t| ≤ 1 := by
  have h0 : N/t ≤ (progression N t a).card := by
    rw [← card_range (N/t)]
    apply card_le_card_of_injOn (fun i => a%t + t*i)
    · intro i hi
      have hi' := mem_range.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
      · have h := Nat.mul_le_mul_left t (show i+1 ≤ N/t from hi')
        rw [Nat.mul_succ] at h
        have h' := Nat.mul_div_le N t
        have := Nat.mod_lt a ht
        change a%t + t*i < N
        omega
      · simp [Nat.ModEq]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left ht (Nat.add_left_cancel h)
  have h1 : (progression N t a).card ≤ N/t+1 := by
    rw [← card_range (N/t+1)]
    apply card_le_card_of_injOn (fun i => i/t)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj h
      have hi' : i%t = a%t := (mem_filter.mp hi).2
      have hj' : j%t = a%t := (mem_filter.mp hj).2
      change i/t = j/t at h
      rw [← Nat.mod_add_div i t, hi', h, ← hj', Nat.mod_add_div]
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hlo : (↑(N/t) : ℚ) ≤ (N : ℚ)/t := by
    rw [le_div_iff₀ ht']
    exact_mod_cast Nat.div_mul_le_self N t
  have hhi : (N : ℚ)/t ≤ (↑(N/t) : ℚ) + 1 := by
    rw [div_le_iff₀ ht']
    have h : N ≤ (N/t+1)*t := by
      rw [Nat.succ_mul, Nat.mul_comm (N/t)]
      have := Nat.mod_lt N ht
      have := Nat.mod_add_div N t
      omega
    exact_mod_cast h
  have h0' : (↑(N/t) : ℚ) ≤ (progression N t a).card := by exact_mod_cast h0
  have h1' : ((progression N t a).card : ℚ) ≤ (↑(N/t) : ℚ) + 1 := by exact_mod_cast h1
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,h0',h1']

private theorem progression_dvd (N t a d : ℕ) (ht : 0 < t) (hd : 0 < d) (hc : t.Coprime d) :
    |(((progression N t a).filter (d ∣ ·)).card : ℚ) - (N : ℚ)/t/d| ≤ 1 := by
  have h : (progression N t a).filter (d ∣ ·) =
      progression N (t*d) (Nat.chineseRemainder hc a 0) := by
    ext n
    simp only [progression, mem_filter, ← Nat.modEq_zero_iff_dvd, and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2
    · intro h
      exact ⟨(h.of_dvd (dvd_mul_right t d)).trans (Nat.chineseRemainder hc a 0).prop.1,
        (h.of_dvd (dvd_mul_left d t)).trans (Nat.chineseRemainder hc a 0).prop.2⟩
  rw [h, div_div, ← Nat.cast_mul]
  exact progression_card _ _ _ (Nat.mul_pos ht hd)

private theorem pair_summand (N t a k l : ℕ) (ht : 0 < t) (hk : t.Coprime k) (hl : t.Coprime l)
    {x y : ℕ × ℕ} (hx : x ∈ k.divisorsAntidiagonal) (hy : y ∈ l.divisorsAntidiagonal) :
    (∑ n ∈ progression N t a, (if x.2 ∣ n then coeff k x else 0) *
      (if y.2 ∣ n then coeff l y else 0)) ≤
        (N : ℚ) / t * (coeff k x * coeff l y / x.2.lcm y.2) + 1 := by
  let d := x.2.lcm y.2
  let A := ((progression N t a).filter (d ∣ ·)).card
  have hd : 0 < d := Nat.lcm_pos
    (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx))
    (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hy))
  have hc : t.Coprime d := by
    apply Nat.Coprime.of_dvd_right _ (hk.mul_right hl)
    exact Nat.lcm_dvd_iff.mpr
      ⟨(Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).trans
        (dvd_mul_right k l),
        (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hy)).trans
        (dvd_mul_left l k)⟩
  have hmain : |(A : ℚ) - (N : ℚ)/t/d| ≤ 1 := progression_dvd N t a d ht hd hc
  have herr : ((A : ℚ) - (N : ℚ)/t/d) * coeff k x * coeff l y ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (coeff_abs l hy)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (coeff_abs k hx)).trans hmain)
  simp only [ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ← ite_and, ← Nat.lcm_dvd_iff,
    ← sum_filter, sum_const, nsmul_eq_mul]
  change (A : ℚ) * (coeff k x * coeff l y) ≤ (N : ℚ) / t * (coeff k x * coeff l y / d) + 1
  rw [← sub_le_iff_le_add']
  convert herr using 1
  ring

private theorem card_anti_le (k : ℕ) : k.divisorsAntidiagonal.card ≤ k := by
  rw [← Nat.map_div_right_divisors, card_map]
  exact Nat.card_divisors_le_self k

private theorem pair_bound (N t a k l : ℕ) (ht : 0 < t) (hk : t.Coprime k) (hl : t.Coprime l)
    (hsk : Squarefree k) (hsl : Squarefree l) :
    (∑ n ∈ progression N t a, ramanujan k n * ramanujan l n) ≤
      (N : ℚ) / t * (if k = l then (l.totient : ℚ) / (l : ℚ)^2 else 0) + (k : ℚ)*l := by
  simp only [ramanujan, sum_mul]
  simp only [mul_sum]
  rw [← sum_comm_cycle]
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy =>
      pair_summand N t a k l ht hk hl hx hy).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    coeff_orthogonal k l hsk hsl]
  exact add_le_add le_rfl (by exact_mod_cast Nat.mul_le_mul (card_anti_le k) (card_anti_le l))

private def harmonicMass (S : Finset ℕ) : ℚ := ∑ n ∈ S, 1/(n : ℚ)

private def rough (z : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Ioc 0 z).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)

private def moduli (z t : ℕ) : Finset ℕ := (rough z t.primeFactors).filter Squarefree

private theorem harmonicMass_cover {α : Type} (A : Finset ℕ) (B : Finset α) (f : α → ℕ)
    (h : A ⊆ B.image f) :
    harmonicMass A ≤ ∑ x ∈ B, 1/(f x : ℚ) := by
  exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans
    (sum_image_le_of_nonneg (fun _ _ => by positivity))

private theorem rough_filter_dvd (z p : ℕ) (s : Finset ℕ) :
    harmonicMass ((rough z s).filter (p ∣ ·)) ≤ (p : ℚ)⁻¹ * harmonicMass (rough z s) := by
  calc
    _ ≤ ∑ n ∈ rough z s, 1/((p*n : ℕ) : ℚ) := by
      apply harmonicMass_cover _ _ (fun n => p*n)
      intro n hn
      obtain ⟨hn,hpn⟩ := mem_filter.mp hn
      obtain ⟨h1,h2⟩ := mem_filter.mp hn
      obtain ⟨hn0,hnz⟩ := mem_Ioc.mp h1
      obtain ⟨m,rfl⟩ := hpn
      refine mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
      · exact (Nat.pos_of_mul_pos_left hn0)
      · exact (Nat.le_of_dvd hn0 (dvd_mul_left m p)).trans hnz
      · intro q hq hd
        exact h2 q hq (dvd_mul_of_dvd_right hd p)
    _ = _ := by simp [harmonicMass, mul_sum, mul_comm]

private theorem rough_mass (z : ℕ) (s : Finset ℕ) :
    (∏ p ∈ s, (1 - (p : ℚ)⁻¹)) * harmonicMass (Ioc 0 z) ≤ harmonicMass (rough z s) := by
  induction s using Finset.induction_on with
  | empty => simp [rough]
  | @insert p s hp ih =>
    have hp' : 0 ≤ 1 - (p : ℚ)⁻¹ := by
      rcases Nat.eq_zero_or_pos p with h|h
      · simp [h]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast h))
    have h : rough z (insert p s) = (rough z s).filter (fun n => ¬ p ∣ n) := by
      ext n
      simp [rough, and_assoc, and_comm, and_left_comm]
    have hsplit := sum_filter_add_sum_filter_not (rough z s) (p ∣ ·) (fun n => 1/(n : ℚ))
    change harmonicMass _ + harmonicMass _ = harmonicMass _ at hsplit
    rw [prod_insert hp, mul_assoc, h]
    refine (mul_le_mul_of_nonneg_left ih hp').trans ?_
    linarith only [hsplit, rough_filter_dvd z p s]

private theorem rough_totient (z t : ℕ) :
    (t.totient : ℚ) * harmonicMass (Ioc 0 z) ≤ t * harmonicMass (rough z t.primeFactors) := by
  rw [Nat.totient_eq_mul_prod_factors, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rough_mass z _) (by positivity)

private theorem inverse_square_mass (z : ℕ) :
    (∑ b ∈ Ioc 0 z, 1/(b : ℚ)^2) ≤ 2 := by
  have h (n : ℕ) : (∑ b ∈ Ioc 0 (n+1), 1/(b : ℚ)^2) ≤ 2 - 1/((n:ℚ)+1) := by
    induction n with
    | zero =>
      rw [Nat.Ioc_succ_singleton, sum_singleton]
      norm_num
    | succ n ih =>
      rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le (n+1)), sum_insert (by simp)]
      push_cast
      have hstep : 1 / ((n : ℚ)+1+1)^2 ≤ 1/((n:ℚ)+1)-1/((n:ℚ)+1+1) := by
        have h0 : 0 < (n:ℚ)+1 := by positivity
        have h1 : 0 < (n:ℚ)+1+1 := by positivity
        rw [div_sub_div _ _ h0.ne' h1.ne', one_mul, mul_one, add_sub_cancel_left, sq]
        exact one_div_le_one_div_of_le (mul_pos h0 h1)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h1.le)
      linarith only [ih,hstep]
  cases z with
  | zero => simp
  | succ z => exact (h z).trans (sub_le_self _ (by positivity))

private theorem squarefree_cover (z t : ℕ) :
    rough z t.primeFactors ⊆ (Ioc 0 z ×ˢ moduli z t).image (fun x => x.1^2*x.2) := by
  intro n hn
  obtain ⟨h1,h2⟩ := mem_filter.mp hn
  obtain ⟨hn0,hnz⟩ := mem_Ioc.mp h1
  obtain ⟨a,b,ha0,hb0,heq,ha⟩ := Nat.sq_mul_squarefree_of_pos hn0
  have hb : b ∣ n := by
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self b (by decide : 2 ≠ 0)) _
  have ha' : a ∣ n := by rw [← heq]; exact dvd_mul_left a (b^2)
  have hrough : a ∈ rough z t.primeFactors := by
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha0,(Nat.le_of_dvd hn0 ha').trans hnz⟩,?_⟩
    intro p hp hd
    exact h2 p hp (hd.trans ha')
  have hmod : a ∈ moduli z t := mem_filter.mpr ⟨hrough,ha⟩
  have hbz : b ∈ Ioc 0 z := mem_Ioc.mpr ⟨hb0,(Nat.le_of_dvd hn0 hb).trans hnz⟩
  exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hbz,hmod⟩,heq⟩

private theorem squarefree_mass (z t : ℕ) :
    harmonicMass (rough z t.primeFactors) ≤ 2 * harmonicMass (moduli z t) := by
  refine (harmonicMass_cover _ _ (fun x : ℕ × ℕ => x.1^2*x.2) (squarefree_cover z t)).trans ?_
  have h : 0 ≤ harmonicMass (moduli z t) := by
    unfold harmonicMass
    exact sum_nonneg fun _ _ => by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (inverse_square_mass z) h)
  unfold harmonicMass
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [div_mul_div_comm, one_mul, Nat.cast_mul, Nat.cast_pow]

private theorem dyadic_mass (n : ℕ) :
    (n : ℚ) + 1 ≤ 2 * harmonicMass (Ioc 0 (2^n)) := by
  induction n with
  | zero =>
    rw [pow_zero, harmonicMass, show Ioc (0:ℕ) 1 = {1} from Nat.Ioc_succ_singleton 0, sum_singleton]
    norm_num
  | succ n ih =>
    have h0 : 0 < 2^n := Nat.two_pow_pos n
    have h1 : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hcard : (Ioc (2^n) (2^(n+1))).card = 2^n := by
      rw [Nat.card_Ioc, pow_succ]; omega
    have h2 : (1:ℚ)/2 ≤ harmonicMass (Ioc (2^n) (2^(n+1))) := by
      calc
        _ = ∑ _ ∈ Ioc (2^n) (2^(n+1)), 1 / ((2^(n+1):ℕ):ℚ) := by
          rw [sum_const, nsmul_eq_mul, hcard]
          push_cast
          rw [pow_succ]
          field_simp
        _ ≤ _ := sum_le_sum fun b hb => by
          have h := mem_Ioc.mp hb
          exact one_div_le_one_div_of_le
            (by exact_mod_cast h0.trans h.1) (by exact_mod_cast h.2)
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) h1, harmonicMass,
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Nat.cast_succ]
    unfold harmonicMass at ih h2
    linarith only [ih, h2]

private theorem mem_moduli {z t k : ℕ} (ht : 0 < t) (hk : k ∈ moduli z t) :
    0 < k ∧ k ≤ z ∧ t.Coprime k ∧ Squarefree k := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hk
  obtain ⟨h3,h4⟩ := mem_filter.mp h1
  obtain ⟨h5,h6⟩ := mem_Ioc.mp h3
  exact ⟨h5,h6,Nat.coprime_of_dvd (fun p hp hd =>
    h4 p (Nat.mem_primeFactors.mpr ⟨hp,hd,ht.ne'⟩)),h2⟩

private theorem card_moduli (z t : ℕ) : (moduli z t).card ≤ z := by
  simpa [Nat.card_Ioc] using (card_le_card
    (show moduli z t ⊆ Ioc 0 z from (filter_subset _ _).trans (filter_subset _ _)))

private theorem one_le_mass (z t : ℕ) (hz : 0 < z) : 1 ≤ harmonicMass (moduli z t) := by
  have h1 : 1 ∈ moduli z t := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.one_pos,hz⟩,?_⟩,squarefree_one⟩
    intro p hp hd
    exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hd)
  calc
    (1 : ℚ) = 1 / ((1 : ℕ) : ℚ) := by simp
    _ ≤ _ := single_le_sum (f := fun n : ℕ => 1 / (n : ℚ)) (fun _ _ => by positivity) h1

private theorem log_mass (L t : ℕ) :
    (L.log2 : ℚ) * t.totient ≤ 32 * t * harmonicMass (moduli (2^(L.log2/8)) t) := by
  let n := L.log2/8
  have h : (L.log2 : ℚ) ≤ 8 * ((n : ℚ) + 1) := by
    exact_mod_cast (show L.log2 ≤ 8 * (n + 1) by dsimp [n]; omega)
  have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) t.totient)
  have h'' := mul_le_mul_of_nonneg_right (dyadic_mass n) (Nat.cast_nonneg (α := ℚ) t.totient)
  have h''' := mul_le_mul_of_nonneg_left (squarefree_mass (2^n) t) (Nat.cast_nonneg (α := ℚ) t)
  change _ ≤ 32 * t * harmonicMass (moduli (2^n) t)
  linarith only [h',h'',h''', rough_totient (2^n) t]

private theorem correlation (N t a z k l : ℕ) (ht : 0 < t)
    (hk : k ∈ moduli z t) (hl : l ∈ moduli z t) :
    (∑ n ∈ progression N t a, ramanujan k n * ramanujan l n) ≤
      (N : ℚ)/t * (if k = l then 1/(l : ℚ) else 0) + (z : ℚ)^2 := by
  obtain ⟨_,hkz,hck,hsk⟩ := mem_moduli ht hk
  obtain ⟨hl0,hlz,hcl,hsl⟩ := mem_moduli ht hl
  refine (pair_bound N t a k l ht hck hcl hsk hsl).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_)
  · split_ifs
    · calc
        _ ≤ (l : ℚ) / (l : ℚ)^2 := by gcongr; exact Nat.totient_le l
        _ = _ := by field_simp
    · exact le_rfl
  · rw [sq]
    exact_mod_cast Nat.mul_le_mul hkz hlz

private theorem moment (N t a z : ℕ) (ht : 0 < t) :
    (∑ n ∈ progression N t a, (∑ k ∈ moduli z t, ramanujan k n)^2) ≤
      (N : ℚ)/t * harmonicMass (moduli z t) + (z : ℚ)^4 := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [← sum_comm_cycle]
  refine (sum_le_sum fun k hk => sum_le_sum fun l hl => correlation N t a z k l ht hk hl).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add (le_of_eq (congrArg ((N : ℚ)/t * ·) ?_)) ?_
  · exact sum_congr rfl fun k hk =>
      sum_ite_eq_of_mem (moduli z t) k (fun l => 1/(l : ℚ)) hk
  · have h : ((moduli z t).card : ℚ) ≤ z := by exact_mod_cast card_moduli z t
    calc
      _ ≤ (z : ℚ)*(z*((z : ℚ)^2)) := by gcongr
      _ = _ := by ring

private theorem sifted_card (N t a z : ℕ) (ht : 0 < t) (hz : 0 < z) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ z < q ∧ q < N ∧ q ≡ a [MOD t]) :
    (Q.card : ℚ) * harmonicMass (moduli z t) ≤ (N : ℚ)/t + (z : ℚ)^4 := by
  let S := harmonicMass (moduli z t)
  have hs : 1 ≤ S := one_le_mass z t hz
  have hsub : Q ⊆ progression N t a := by
    intro q hq
    obtain ⟨_,_,h,h'⟩ := hQ q hq
    exact mem_filter.mpr ⟨mem_range.mpr h,h'⟩
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hs)
  calc
    _ = ∑ _ ∈ Q, S^2 := by rw [sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ = ∑ q ∈ Q, (∑ k ∈ moduli z t, ramanujan k q)^2 := by
      refine sum_congr rfl fun q hq => congrArg (·^2) ?_
      obtain ⟨hp,hzq,_⟩ := hQ q hq
      exact sum_congr rfl fun k hk => by
        obtain ⟨_,h,_,hsq⟩ := mem_moduli ht hk
        exact (ramanujan_prime hsq hp (h.trans_lt hzq)).symm
    _ ≤ ∑ n ∈ progression N t a, (∑ k ∈ moduli z t, ramanujan k n)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (N : ℚ)/t * S + (z : ℚ)^4 := moment N t a z ht
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs)

end Erdos11.Progression

namespace Erdos11
open Progression

theorem primes_in_progression (L t a : ℕ) (hL : 256 ≤ L) (ht : 0 < t) (htL : t^2 ≤ L)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ L < 64*q ∧ q ≤ L ∧ q ≡ a [MOD t]) :
    Q.card * L.log2 * Nat.totient t ≤ 96*L := by
  let z := 2^(L.log2/8)
  have hz : 0 < z := Nat.two_pow_pos _
  have hL0 : L ≠ 0 := by omega
  have hlog : 8 ≤ L.log2 := (Nat.le_log2 hL0).mpr hL
  have hzL : 64*z ≤ L := by
    change 2^6 * 2^(L.log2/8) ≤ L
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (Nat.log2_self_le hL0)
  have hz4 : t*z^4 ≤ L := by
    have hz8 : z^8 ≤ L := by
      dsimp [z]
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (Nat.log2_self_le hL0)
    have h : (t*z^4)^2 ≤ L^2 := by
      rw [mul_pow, ← pow_mul, sq L]
      exact Nat.mul_le_mul htL hz8
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  have hA := sifted_card (L+1) t a z ht hz Q fun q hq => by
    obtain ⟨hp,hlo,hhi,ha⟩ := hQ q hq
    exact ⟨hp,by omega,by omega,ha⟩
  have hB : (Q.card : ℚ) * harmonicMass (moduli z t) * t ≤ 3 * L := by
    refine (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg t)).trans ?_
    rw [add_mul, div_mul_cancel₀ _ (by positivity : (t : ℚ) ≠ 0), Nat.cast_add, Nat.cast_one]
    have h : (t : ℚ) * (z : ℚ)^4 ≤ L := by exact_mod_cast hz4
    have h' : (1 : ℚ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    linarith only [h,h']
  have hC := mul_le_mul_of_nonneg_left (log_mass L t) (Nat.cast_nonneg (α := ℚ) Q.card)
  change _ ≤ _ * (32 * t * harmonicMass (moduli z t)) at hC
  have hD : (Q.card : ℚ) * L.log2 * Nat.totient t ≤ 96*L := by
    linarith only [hB,hC]
  exact_mod_cast hD

end Erdos11

#print axioms Erdos11.primes_in_progression
end

@[expose] public section

open Finset
open scoped Classical
namespace Erdos11.PrimeRows

variable {p H L n r t i q : ℕ} {Q P : Finset ℕ}

def gapResidue (t : ℕ) (z : ℕ × ℕ) : ℕ := z.2 + t - z.1

noncomputable def primitivePairs (p r : ℕ) : Finset (ℕ × ℕ) :=
  (pairHits (squareOrder p) p r).filter fun z => (gapResidue (squareOrder p) z).Coprime (squareOrder p)

theorem primitivePairs_le (p r : ℕ) :
    (primitivePairs p r).card ≤ (pairHits (squareOrder p) p r).card :=
  card_filter_le _ _

private theorem gapResidue_mod (ht : 0 < t) (i q : ℕ) :
    gapResidue t (i%t, (i+q)%t) ≡ q [MOD t] := by
  have ha := Nat.add_modulus_modEq_iff.mpr (Nat.mod_modEq (i+q) t)
  have hb : i%t ≤ (i+q)%t + t := by have := Nat.mod_lt i ht; omega
  simpa only [gapResidue,Nat.add_sub_cancel_left] using
    Nat.ModEq.sub hb (Nat.le_add_right i q) ha (Nat.mod_modEq i t)

private theorem gap_gt_period (hL : 4096 ≤ L) (htL : t^2 ≤ L) (hq : L < 64*q) : t < q := by
  have h : 64*t ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq L]
    exact Nat.mul_le_mul hL htL
  omega

private theorem mem_primitive (hp : p.Prime) (ho : Odd p)
    (hq : q.Prime) (htq : squareOrder p < q)
    (hi : 2^i + 2^(i+q) ≡ r [MOD p^2]) :
    (i%squareOrder p, (i+q)%squareOrder p) ∈ primitivePairs p r := by
  have ht := squareOrder_pos hp ho
  have hm (a : ℕ) := (pow_two_modEq_iff hp ho _ _).mpr (Nat.mod_modEq a (squareOrder p))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht),
    mem_range.mpr (Nat.mod_lt _ ht)⟩, ((hm i).add (hm (i+q))).trans hi⟩, ?_⟩
  exact (gapResidue_mod ht i q).gcd_eq.trans
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht htq))

private theorem periodic_bound (hL : 4096 ≤ L) (hp : p.Prime) (ho : Odd p)
    (htL : (squareOrder p)^2 ≤ L) (hQ : ∀ q ∈ Q, q.Prime ∧ L < 64*q ∧ q ≤ L)
    (S : ℕ → Finset ℕ) (hS : ∀ q ∈ Q, ∀ i ∈ S q, i < H ∧ 2^i + 2^(i+q) ≡ r [MOD p^2]) :
    (∑ q ∈ Q, (S q).card) * L.log2 * (squareOrder p).totient * squareOrder p ≤
      96*L*(H+squareOrder p)*(primitivePairs p r).card := by
  let t := squareOrder p
  have ht : 0 < t := squareOrder_pos hp ho
  let A := Q.sigma S
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun z => (z.2%t,(z.2+z.1)%t)
  have hm (z) (hz : z ∈ A) : f z ∈ primitivePairs p r := by
    obtain ⟨hq,hi⟩ := mem_sigma.mp hz
    obtain ⟨hpr,hq',_⟩ := hQ _ hq
    exact mem_primitive hp ho hpr (gap_gt_period hL htL hq') (hS _ hq _ hi).2
  have hf (u : ℕ × ℕ) : (A.filter fun z => f z = u).card * L.log2 * t.totient * t ≤
      96*L*(H+t) := by
    let B := Q.filter fun q => q ≡ gapResidue t u [MOD t]
    have hb : B.card * L.log2 * t.totient ≤ 96*L := by
      apply primes_in_progression L t (gapResidue t u) (by omega) ht htL
      intro q h
      obtain ⟨qh,hq⟩ := mem_filter.mp h
      obtain ⟨hpr,hl,hu⟩ := hQ q qh
      exact ⟨hpr,hl,hu,hq⟩
    have hc : (A.filter fun z => f z = u).card ≤ (B ×ˢ range (H/t+1)).card := by
      apply card_le_card_of_injOn (fun z => (z.1, z.2/t))
      · intro z hz
        obtain ⟨zh,hu⟩ := mem_filter.mp hz
        obtain ⟨hq,hi⟩ := mem_sigma.mp zh
        refine mem_product.mpr ⟨mem_filter.mpr ⟨hq,?_⟩,mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (hS _ hq _ hi).1.le))⟩
        rw [← hu]
        exact (gapResidue_mod ht _ _).symm
      intro a ha b bh he
      have he' : a.2%t = b.2%t := congrArg Prod.fst
        ((mem_filter.mp ha).2.trans (mem_filter.mp bh).2.symm)
      have hd : a.2/t = b.2/t := congrArg Prod.snd he
      have hi : a.2 = b.2 := by
        rw [← Nat.mod_add_div a.2 t,he',hd,Nat.mod_add_div]
      exact Sigma.ext (congrArg Prod.fst he) (heq_of_eq hi)
    rw [card_product,card_range] at hc
    have hd : (H/t+1)*t ≤ H+t := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self H t) t
    calc
      _ ≤ B.card * (H/t+1) * L.log2 * t.totient * t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
      _ = B.card * L.log2 * t.totient * ((H/t+1)*t) := by ring
      _ ≤ _ := Nat.mul_le_mul hb hd
  have ha := sum_card_fiberwise_eq_card_filter A (primitivePairs p r) f
  rw [filter_true_of_mem hm] at ha
  rw [← card_sigma,← ha,sum_mul,sum_mul,sum_mul]
  refine (sum_le_sum (fun u _ => hf u)).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]

theorem prime_rows_periodic (hL : 4096 ≤ L) (hn : Odd n) (hp : p.Prime) (ho : Odd p)
    (htL : (squareOrder p)^2 ≤ L) (hQ : ∀ q ∈ Q, q.Prime ∧ L < 64*q ∧ q ≤ L) (H : ℕ) :
    (∑ q ∈ Q, (row H p n q).card) * L.log2 * (squareOrder p).totient * squareOrder p ≤
      96*L*(H+squareOrder p)*(primitivePairs p (pairTarget n p)).card := by
  apply periodic_bound hL hp ho htL hQ
  intro q _ i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [row_shift] at he
  refine ⟨mem_range.mp hi,?_⟩
  have h2 : Odd (p^2) := ho.pow
  apply Nat.ModEq.cancel_left_of_coprime h2.coprime_two_right
  rw [pairTarget,Nat.mul_div_cancel' (hn.add_odd h2).two_dvd,mul_add,← pow_succ',← pow_succ']
  exact Nat.modEq_add_modulus_iff.mpr he

theorem prime_rows_small (hL : 36864 ≤ L) (hn : Odd n) (hp : p.Prime) (ho : Odd p)
    (htL : (squareOrder p)^2 ≤ L) (hQ : ∀ q ∈ Q, q.Prime ∧ L < 64*q ∧ q ≤ L) :
    (∑ q ∈ Q, (row (L/64) p n q).card) * L.log2 * (squareOrder p).totient * squareOrder p ≤
      2*L^2*(primitivePairs p (pairTarget n p)).card := by
  have ht : 192*squareOrder p ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,sq L]
    exact Nat.mul_le_mul hL htL
  refine (prime_rows_periodic (by omega) hn hp ho htL hQ (L/64)).trans
    (Nat.mul_le_mul_right _ ?_)
  calc
    _ = L*(96*(L/64+squareOrder p)) := by ring
    _ ≤ L*(2*L) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

noncomputable def primitiveMass (n p : ℕ) : ℚ :=
  ((primitivePairs p (pairTarget n p)).card : ℚ) /
    ((squareOrder p).totient * (squareOrder p : ℚ))

theorem prime_rows_mass (hL : 36864 ≤ L) (hn : Odd n) (hp : p.Prime) (ho : Odd p)
    (htL : (squareOrder p)^2 ≤ L) (hQ : ∀ q ∈ Q, q.Prime ∧ L < 64*q ∧ q ≤ L) :
    ((∑ q ∈ Q, (row (L/64) p n q).card : ℕ) : ℚ) * L.log2 ≤
      2*(L:ℚ)^2*primitiveMass n p := by
  have ht := squareOrder_pos hp ho
  have ht' := Nat.totient_pos.mpr ht
  rw [primitiveMass, ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_assoc]
  exact_mod_cast prime_rows_small hL hn hp ho htL hQ

theorem prime_rows_sum (hL : 36864 ≤ L) (hn : Odd n) (hp : OddPrimes P)
    (htL : ∀ p ∈ P, (squareOrder p)^2 ≤ L)
    (hQ : ∀ q ∈ Q, q.Prime ∧ L < 64*q ∧ q ≤ L) :
    ((∑ q ∈ Q, ∑ p ∈ P, (row (L/64) p n q).card : ℕ) : ℚ) * L.log2 ≤
      2*(L:ℚ)^2*(∑ p ∈ P, primitiveMass n p) := by
  rw [sum_comm, Nat.cast_sum, sum_mul, mul_sum]
  exact sum_le_sum fun p ph => prime_rows_mass hL hn (hp _ ph).1 (hp _ ph).2 (htL _ ph) hQ

theorem primitivePairs_cube (hw : Wieferich p) (hr : ¬ p ∣ r) :
    (primitivePairs p r).card^3 ≤ 1000*(squareOrder p)^2 := by
  apply (Nat.pow_le_pow_left (primitivePairs_le _ _) _).trans
  exact wieferich_pairHits_cube hw (fun h => hr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    (Nat.modEq_zero_iff_dvd.mp h)))

theorem primitiveMass_cube (hn : Odd n) (hw : Wieferich p) (hu : ¬p ∣ n) :
    (primitiveMass n p)^3 * ((squareOrder p).totient:ℚ)^3 * squareOrder p ≤ 1000 := by
  have ht := squareOrder_pos hw.1 hw.2.1
  have ht' := Nat.totient_pos.mpr ht
  have h : ((primitivePairs p (pairTarget n p)).card:ℚ)^3 ≤ 1000*(squareOrder p:ℚ)^2 := by
    exact_mod_cast primitivePairs_cube hw (pairTarget_unit hn hw.2.1 hu)
  unfold primitiveMass
  field_simp
  linarith only [h]

#print axioms Erdos11.PrimeRows.prime_rows_periodic
#print axioms Erdos11.PrimeRows.prime_rows_small
#print axioms Erdos11.PrimeRows.prime_rows_sum
#print axioms Erdos11.PrimeRows.primitiveMass_cube

end Erdos11.PrimeRows
end

@[expose] public section

open Finset
open scoped Classical
namespace Erdos11.PrimeRows

variable {p n L D j t : ℕ} {Q P : Finset ℕ}

private theorem product_ratio (A : Finset ℕ) (ha : ∀ p ∈ A, 2 ≤ p) :
    (∏ p ∈ A, p) ≤ (A.card+1)*(∏ p ∈ A, (p-1)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert p s hs ih =>
    have hn : p ∉ s := fun h => (hs p h).false
    have hp : 2 ≤ p := ha _ (mem_insert_self ..)
    have ha' (q) (qh : q ∈ s) : 2 ≤ q := ha _ (mem_insert_of_mem qh)
    have h : s ⊆ Ico 2 p := fun q qh => mem_Ico.mpr ⟨ha' q qh,hs q qh⟩
    have hc := card_le_card h
    rw [Nat.card_Ico] at hc
    have hu : s.card+1 ≤ p-1 := by omega
    have hm : p*(s.card+1) ≤ (s.card+1+1)*(p-1) := by
      calc
        _ = ((p-1)+1)*(s.card+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
        _ = (s.card+1)*(p-1) + (s.card+1) := by ring
        _ ≤ (s.card+1)*(p-1) + (p-1) := Nat.add_le_add_left hu _
        _ = _ := by ring
    rw [prod_insert hn,prod_insert hn,card_insert_of_notMem hn]
    refine (Nat.mul_le_mul_left p (ih ha')).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ hm

theorem totient_log_bound (t : ℕ) : t ≤ (t.log2+1)*t.totient := by
  by_cases ht : t = 0
  · simp [ht]
  let A := t.primeFactors
  have ha (p) (ph : p ∈ A) : 2 ≤ p := (Nat.prime_of_mem_primeFactors ph).two_le
  have hc : A.card ≤ t.log2 := by
    apply (Nat.le_log2 ht).mpr
    calc
      _ = ∏ _ ∈ A, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ A, p := prod_le_prod ha
      _ ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (Nat.prod_primeFactors_dvd t)
  have hb : 0 < ∏ p ∈ A, (p-1) := prod_pos fun p ph => Nat.sub_pos_of_lt (ha p ph)
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = t.totient * ∏ p ∈ A, p := (Nat.totient_mul_prod_primeFactors t).symm
    _ ≤ t.totient * ((A.card+1)*∏ p ∈ A, (p-1)) := Nat.mul_le_mul_left _ (product_ratio A ha)
    _ ≤ t.totient * ((t.log2+1)*∏ p ∈ A, (p-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hc))
    _ = _ := by ring

noncomputable def orderBand (p : ℕ) : ℕ := (squareOrder p).log2/3

theorem orderBand_bounds (ht : 0 < squareOrder p) :
    8^orderBand p ≤ squareOrder p ∧ squareOrder p < 8^(orderBand p+1) := by
  rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_mul]
  constructor
  · exact (Nat.le_log2 ht.ne').mp (by unfold orderBand; omega)
  exact Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold orderBand; omega))

private theorem primitivePairs_band (hw : Wieferich p) (hu : ¬p ∣ n) :
    (primitivePairs p n).card * (2^orderBand p) ≤ 3*squareOrder p := by
  let x := 2^orderBand p
  have hx : 0 < x := Nat.two_pow_pos _
  have ht := squareOrder_pos hw.1 hw.2.1
  have hxt : x^3 ≤ squareOrder p := by
    rw [show x = 2^orderBand p by rfl,pow_right_comm]
    exact (orderBand_bounds ht).1
  have hr : ¬n ≡ 0 [MOD p^2] := fun h => hu ((dvd_pow_self p (by decide : 2 ≠ 0)).trans
    (Nat.modEq_zero_iff_dvd.mp h))
  have h := pairHits_stepanov hw hr (dvd_refl _) hx hxt
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hx ht)
  calc
    _ = (primitivePairs p n).card * (x^2*squareOrder p) := by unfold x; ring
    _ ≤ (pairHits (squareOrder p) p n).card * (x^2*squareOrder p) :=
      Nat.mul_le_mul_right _ (primitivePairs_le ..)
    _ ≤ (3*x-1)*(squareOrder p)^2 := h
    _ ≤ (3*x)*(squareOrder p)^2 := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ = _ := by ring

theorem primitiveMass_band (hn : Odd n) (hw : Wieferich p) (hu : ¬p ∣ n) :
    primitiveMass n p * 16^orderBand p ≤ 9*((orderBand p:ℚ)+1) := by
  have ht := squareOrder_pos hw.1 hw.2.1
  have ht' := Nat.totient_pos.mpr ht
  have h := primitivePairs_band hw (pairTarget_unit hn hw.2.1 hu)
  have hφ : squareOrder p ≤ (3*(orderBand p+1))*(squareOrder p).totient :=
    (totient_log_bound _).trans (Nat.mul_le_mul_right _ (by unfold orderBand; omega))
  have hc : (primitivePairs p (pairTarget n p)).card * 16^orderBand p ≤
      9*(orderBand p+1)*((squareOrder p).totient*squareOrder p) := by
    rw [show (16:ℕ) = 2*8 by decide,mul_pow,← mul_assoc]
    refine (Nat.mul_le_mul h ((orderBand_bounds ht).1.trans hφ)).trans ?_
    exact le_of_eq (by ring)
  rw [primitiveMass,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast hc

private theorem mass_fiber (f : ℕ → ℚ) (hc : 1 ≤ (D:ℚ)*(∑ p ∈ P, f p)) :
    ∃ j : ℕ, 1 < (D:ℚ)*((j:ℚ)+1)*(j+2)*(∑ p ∈ P with orderBand p = j, f p) := by
  let N := P.sup orderBand + 1
  let g := fun j : ℕ => (1:ℚ)/((j:ℚ)+1)
  have hs (p) (ph : p ∈ P) : orderBand p ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup ph))
  rw [← sum_fiberwise_of_maps_to hs f, mul_sum] at hc
  by_contra! he
  have hh (j : ℕ) : (D:ℚ)*(∑ p ∈ P with orderBand p = j, f p) ≤ g j - g (j+1) := by
    have hj := he j
    unfold g
    push_cast
    rw [show (j:ℚ)+1+1 = j+2 by ring]
    field_simp
    linarith only [hj]
  have ht := hc.trans (sum_le_sum (fun j _ => hh j))
  rw [sum_range_sub'] at ht
  have hz : 0 < g N := by unfold g; positivity
  have hz' : g 0 = 1 := by simp [g]
  linarith only [ht,hz,hz']

theorem weighted_band_concentration (f : ℕ → ℚ)
    (hp : ∀ p ∈ P, 0 < squareOrder p)
    (hf : ∀ p ∈ P, f p * 16^orderBand p ≤ 9*((orderBand p:ℚ)+1))
    (hc : 1 ≤ (D:ℚ)*(∑ p ∈ P, f p)) :
    ∃ j : ℕ, ∃ V ⊆ P, (∀ p ∈ V, 8^j ≤ squareOrder p ∧ squareOrder p < 8^(j+1)) ∧
      16^j < 9*D*(j+1)^2*(j+2)*V.card := by
  obtain ⟨j,hj⟩ := mass_fiber _ hc
  let V := P.filter fun p => orderBand p = j
  have hv (p) (ph : p ∈ V) : f p * 16^j ≤ 9*((j:ℚ)+1) := by
    obtain ⟨ph,h⟩ := mem_filter.mp ph
    rw [← h]
    exact hf p ph
  refine ⟨j,V,filter_subset ..,?_,?_⟩
  · intro p ph
    obtain ⟨ph,h⟩ := mem_filter.mp ph
    rw [← h]
    exact orderBand_bounds (hp p ph)
  have hb := sum_le_sum hv
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hb
  have h : (16:ℚ)^j < 9*D*((j:ℚ)+1)^2*(j+2)*V.card := by
    calc
      _ = 1 * (16:ℚ)^j := (one_mul _).symm
      _ < (D:ℚ)*(j+1:ℚ)*(j+2)*((∑ p ∈ V, f p)*16^j) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hj (by positivity)
      _ ≤ (D:ℚ)*(j+1:ℚ)*(j+2)*(V.card * (9*((j:ℚ)+1))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  exact_mod_cast h

theorem primitiveMass_concentration (hn : Odd n)
    (hp : ∀ p ∈ P, Wieferich p ∧ ¬p ∣ n)
    (hc : 1 ≤ (D:ℚ)*(∑ p ∈ P, primitiveMass n p)) :
    ∃ j : ℕ, ∃ V ⊆ P, (∀ p ∈ V, 8^j ≤ squareOrder p ∧ squareOrder p < 8^(j+1)) ∧
      16^j < 9*D*(j+1)^2*(j+2)*V.card :=
  weighted_band_concentration (primitiveMass n)
    (fun p ph => squareOrder_pos (hp p ph).1.1 (hp p ph).1.2.1)
    (fun p ph => primitiveMass_band hn (hp p ph).1 (hp p ph).2) hc

theorem prime_rows_concentration (hL : 36864 ≤ L) (hn : Odd n)
    (hp : ∀ p ∈ P, Wieferich p ∧ ¬p ∣ n)
    (htL : ∀ p ∈ P, (squareOrder p)^2 ≤ L)
    (hQ : ∀ q ∈ Q, q.Prime ∧ L < 64*q ∧ q ≤ L)
    (hc : L^2 ≤ D * (∑ q ∈ Q, ∑ p ∈ P, (row (L/64) p n q).card) * L.log2) :
    ∃ j : ℕ, ∃ V ⊆ P, (∀ p ∈ V, 8^j ≤ squareOrder p ∧ squareOrder p < 8^(j+1)) ∧
      16^j < 18*D*(j+1)^2*(j+2)*V.card := by
  have hop : OddPrimes P := fun p ph => ⟨(hp p ph).1.1,(hp p ph).1.2.1⟩
  have hg := prime_rows_sum hL hn hop htL hQ
  have hx : 1 ≤ ((2*D:ℕ):ℚ)*(∑ p ∈ P, primitiveMass n p) := by
    have hl : 0 < L := by omega
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℚ)^2 by positivity)
    rw [mul_one]
    push_cast
    calc
      _ ≤ (D:ℚ)*(((∑ q ∈ Q, ∑ p ∈ P, (row (L/64) p n q).card : ℕ):ℚ)*L.log2) := by
        rw [← mul_assoc]
        exact_mod_cast hc
      _ ≤ (D:ℚ)*(2*(L:ℚ)^2*(∑ p ∈ P, primitiveMass n p)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  obtain ⟨j,V,hv,hb,hh⟩ := primitiveMass_concentration hn hp hx
  exact ⟨j,V,hv,hb,hh.trans_le (le_of_eq (by ring))⟩

#print axioms Erdos11.PrimeRows.totient_log_bound
#print axioms Erdos11.PrimeRows.primitiveMass_band
#print axioms Erdos11.PrimeRows.primitiveMass_concentration
#print axioms Erdos11.PrimeRows.prime_rows_concentration

end Erdos11.PrimeRows
end
#print axioms Erdos11.PrimeRows.primitivePairs_le
#print axioms Erdos11.PrimeRows.prime_rows_mass
#print axioms Erdos11.PrimeRows.primitivePairs_cube
#print axioms Erdos11.PrimeRows.orderBand_bounds
#print axioms Erdos11.PrimeRows.weighted_band_concentration
