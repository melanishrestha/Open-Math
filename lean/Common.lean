module
public import ReverseWeight

/-!
# Two common-neighbour identities for a finite additive group

Densities on the vertices can be real. The set of shifts is unweighted.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {G : Type*} [Fintype G] [AddCommGroup G]

def diffWeight (P : G → ℝ) (z : G) : ℝ :=
  ∑ x, P x * P (x - z)

def sharedWeight (H : Finset G) (P : G → ℝ) (s t : G) : ℝ :=
  ∑ h ∈ H, P (s-h) * P (t-h)

theorem diffWeight_gram (P : G → ℝ) (a b : G) :
    diffWeight P (a-b) = ∑ y, P (y+a) * P (y+b) := by
  symm
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun y ↦ ?_
  change P (y+a) * P (y+b) = P (y+a) * P (y+a-(a-b))
  rw [add_sub_assoc, sub_sub_cancel]

theorem diffWeight_eval (P f : G → ℝ) :
    ∑ z, diffWeight P z * f z = ∑ a, ∑ b, P a * P b * f (a-b) := by
  simp only [diffWeight, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun x ↦ ?_
  simp

private theorem transpose_product {A B : Type*} (a : Finset A) (b : Finset B)
    (f : A → B → ℝ) :
    ∑ s ∈ a, ∑ t ∈ a, (∑ h ∈ b, f s h * f t h)^2 =
    ∑ h ∈ b, ∑ k ∈ b, (∑ s ∈ a, f s h * f s k)^2 := by
  simp only [sq, sum_mul, mul_sum]
  simp_rw [← sum_product' b b, ← sum_product' a a]
  rw [sum_comm]
  refine sum_congr rfl fun hk _ ↦ sum_congr rfl fun st _ ↦ ?_
  ring

theorem sharedWeight_square (H : Finset G) (P : G → ℝ) :
    ∑ s, ∑ t, sharedWeight H P s t ^ 2 =
      ∑ a ∈ H, ∑ b ∈ H, diffWeight P (a-b) ^ 2 := by
  have h := transpose_product univ H (fun s a ↦ P (s-a))
  unfold sharedWeight
  refine h.trans ?_
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun y ↦ ?_
  change P y * P (y - (a-b)) = P (y+b-a) * P (y+b-b)
  rw [add_sub_cancel_right, mul_comm, sub_sub_eq_add_sub]

private theorem gram_score (P f : G → ℝ) :
    ∑ a, ∑ b, f a * f b * diffWeight P (a-b) =
      ∑ y, (∑ a, f a * P (y+a))^2 := by
  simp_rw [diffWeight_gram]
  simp only [sq, sum_mul, mul_sum]
  rw [← sum_product', sum_comm]
  simp_rw [sum_product]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

private theorem common_score (H : Finset G) (P S : G → ℝ) :
    ∑ s, ∑ t, S s * S t * sharedWeight H P s t * diffWeight P (s-t) =
    ∑ h ∈ H, ∑ y, (∑ a, S (a+h) * P a * P (y+a))^2 := by
  simp only [sharedWeight, mul_sum, sum_mul]
  rw [← sum_product', sum_comm]
  simp_rw [sum_product]
  refine sum_congr rfl fun h _ ↦ ?_
  symm
  rw [← gram_score P (fun a ↦ S (a+h) * P a)]
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun a ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun b ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_sub_add_right_eq_sub]
  ring

/-- The fixed-difference lower bound. No division is needed, even for empty H. -/
theorem sharedWeight_lower (H : Finset G) (P S : G → ℝ) (d : ℝ)
    (hp : ∀ a, 0 ≤ P a) (hd : 0 ≤ d)
    (hn : ∀ a, P a ≠ 0 → d ≤ ∑ h ∈ H, S (a+h)) :
    d^2 * (∑ z, diffWeight P z ^ 2) ≤
    (H.card:ℝ) * ∑ s, ∑ t, S s * S t * sharedWeight H P s t * diffWeight P (s-t) := by
  have he : ∑ z, diffWeight P z ^ 2 = ∑ y, (∑ a, P a * P (y+a))^2 := by
    rw [← gram_score P P, ← diffWeight_eval]
    simp only [sq]
  rw [he, common_score, sum_comm (s := H), mul_sum, mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  let F (h : G) := ∑ a, S (a+h) * P a * P (y+a)
  have hlow : d * (∑ a, P a * P (y+a)) ≤ ∑ h ∈ H, F h := by
    unfold F
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← sum_mul, ← sum_mul, ← mul_assoc]
    by_cases h : P a = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hn a h) (hp a)) (hp _)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hd (sum_nonneg fun a _ ↦
    mul_nonneg (hp a) (hp _))) hlow 2).trans ?_
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq H (fun _ ↦ 1) F

/-- The complete reversed count expressed via an indicator of the shift set. -/
theorem sharedWeight_reverse [DecidableEq G] (P : Finset G) (H : G → ℝ) :
    ∑ s, ∑ t, sharedWeight P H s t ^ 2 =
      ∑ z, diffWeight (fun a ↦ if a ∈ P then 1 else 0) z * diffWeight H z ^ 2 := by
  rw [sharedWeight_square, diffWeight_eval]
  simp [ite_mul]


/-- Final elimination of the limiting exponents in the signed triple argument.
The triangle and incidence estimates enter explicitly as hypotheses. -/
theorem signed_image_exponents (a δ μ m u q e : ℝ)
    (hδ : 0 ≤ δ) (ha : δ ≤ a)
    (htri : 13/9 ≤ μ →
      1+2*μ-δ ≤ 4/3 + max (15/2) ((11+3*μ-3*δ)/2) /3)
    (hm : m = 2-u) (hu : u+2*m/3 ≤ μ)
    (hq : q ≤ max (μ-1/3+14/3-2*δ/3) (max (5-δ) (11/2)))
    (he : e ≤ max (13/3+δ+4*a) (11/12+δ/2+3*a+2*m))
    (hc : 2/3+8*m/3-2*δ-2*a ≤ (e+q)/2) :
    1/162 ≤ a := by
  by_contra! h
  have hμ : μ ≤ 13/9 + δ/3 := by
    by_cases ht : 13/9 ≤ μ
    · specialize htri ht
      rw [max_eq_right (by linarith : (15:ℝ)/2 ≤ (11+3*μ-3*δ)/2)] at htri
      linarith
    · linarith
  have hm' : 5/3-δ ≤ m := by linarith
  have hq' : q ≤ 52/9-δ/3 := by
    refine le_trans hq (max_le ?_ (max_le ?_ ?_)) <;> linarith
  rcases le_max_iff.mp he with hhi|hlo <;> linarith


end Erdos11
end

#print axioms Erdos11.diffWeight_gram
#print axioms Erdos11.diffWeight_eval
#print axioms Erdos11.sharedWeight_square
#print axioms Erdos11.sharedWeight_lower
#print axioms Erdos11.sharedWeight_reverse
#print axioms Erdos11.signed_image_exponents
