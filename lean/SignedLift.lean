module
public import Common

/-!
# Lifting both endpoints of a signed pair difference

All finite sums use counting measure on an additive abelian group.
The last results concern limiting real exponents under explicit bounds.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Weighted pairs giving a sum when `neg = false` or a difference when `neg = true`. -/
def signedPairWeight (neg : Bool) (D : G → ℝ) (v : G) : ℝ :=
  ∑ a, D a * D (if neg then a - v else v - a)

/-- The sum of two ordered differences. -/
def quadWeight (D : G → ℝ) (x : G) : ℝ :=
  ∑ z, diffWeight D z * diffWeight D (x - z)

/-- The sign disappears after differencing two copies, including at zero. -/
theorem signedPairWeight_diff (neg : Bool) (D : G → ℝ) (x : G) :
    diffWeight (signedPairWeight neg D) x = quadWeight D x := by
  unfold quadWeight
  rw [diffWeight_eval D (fun z ↦ diffWeight D (x - z))]
  simp only [diffWeight, signedPairWeight, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  cases neg
  · refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun v ↦ ?_
    change D a * D (v - a) * (D b * D (v - x - b)) =
      D a * D b * (D (v - a) * D (v - a - (x - (a - b))))
    rw [show v - a - (x - (a - b)) = v - x - b by abel]
    ring
  · refine Fintype.sum_equiv (Equiv.subLeft (b + x)) _ _ fun v ↦ ?_
    change D a * D (a - v) * (D b * D (b - (v - x))) =
      D a * D b * (D (b + x - v) * D (b + x - v - (x - (a - b))))
    rw [show b - (v - x) = b + x - v by abel,
      show b + x - v - (x - (a - b)) = a - v by abel]
    ring

private theorem diffWeight_nonneg {D : G → ℝ} (hd : ∀ a, 0 ≤ D a) (x : G) :
    0 ≤ diffWeight D x :=
  sum_nonneg fun a _ ↦ mul_nonneg (hd a) (hd _)

private theorem quadWeight_nonneg {D : G → ℝ} (hd : ∀ a, 0 ≤ D a) (x : G) :
    0 ≤ quadWeight D x :=
  sum_nonneg fun z _ ↦ mul_nonneg (diffWeight_nonneg hd z) (diffWeight_nonneg hd _)

/-- Both endpoints are lifted independently from a weighted lower level.
The auxiliary majorant can equal the original density. -/
theorem signed_pair_lift (neg : Bool) (D H P : G → ℝ) (h : ℝ)
    (hd : ∀ a, 0 ≤ D a) (hdh : ∀ a, D a ≤ H a)
    (hp : ∀ v, 0 ≤ P v) (hh : 0 ≤ h)
    (hlevel : ∀ v, h * P v ≤ signedPairWeight neg D v) (x : G) :
    h ^ 2 * diffWeight P x ≤ diffWeight (signedPairWeight neg D) x ∧
    diffWeight (signedPairWeight neg D) x = quadWeight D x ∧
    quadWeight D x ≤ quadWeight H x := by
  refine ⟨?_, signedPairWeight_diff neg D x, ?_⟩
  · unfold diffWeight
    rw [mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    rw [sq, mul_mul_mul_comm]
    exact mul_le_mul (hlevel v) (hlevel _) (mul_nonneg hh (hp _))
      ((mul_nonneg hh (hp v)).trans (hlevel v))
  · have hdiff (z : G) : diffWeight D z ≤ diffWeight H z :=
      sum_le_sum fun a _ ↦ mul_le_mul (hdh a) (hdh _) (hd _) ((hd a).trans (hdh a))
    exact sum_le_sum fun z _ ↦ mul_le_mul (hdiff z) (hdiff _) (diffWeight_nonneg hd _)
      ((diffWeight_nonneg hd z).trans (hdiff z))

private theorem cubic_holder {ι : Type*} [Fintype ι] (r q : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, r i ^ 2 * q i) ^ 3 ≤ (∑ i, r i ^ 3) ^ 2 * ∑ i, q i ^ 3 := by
  let A := ∑ i, r i ^ 2 * q i
  let B := ∑ i, q i ^ 2 * r i
  let R := ∑ i, r i ^ 3
  let Q := ∑ i, q i ^ 3
  have hA : 0 ≤ A := sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hq i)
  change A ^ 3 ≤ R ^ 2 * Q
  rcases hA.eq_or_lt with hz | hpos
  · rw [← hz, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ ↦ pow_nonneg (hq i) _)
  have h₁ : A ^ 2 ≤ R * B := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ ↦ pow_nonneg (hr i) 3) (fun i _ ↦ mul_nonneg (sq_nonneg _) (hr i)) ?_
    intro i _
    exact le_of_eq (by ring)
  have h₂ : B ^ 2 ≤ Q * A := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ ↦ pow_nonneg (hq i) 3) (fun i _ ↦ mul_nonneg (sq_nonneg _) (hq i)) ?_
    intro i _
    exact le_of_eq (by ring)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    A ^ 3 * A = (A ^ 2) ^ 2 := by ring
    _ ≤ (R * B) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = R ^ 2 * B ^ 2 := mul_pow _ _ _
    _ ≤ R ^ 2 * (Q * A) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = R ^ 2 * Q * A := (mul_assoc _ _ _).symm

/-- The lifted unrestricted square count, cubed to avoid roots and division. -/
theorem signed_sharedWeight_cube [DecidableEq G] (neg : Bool) (D H : G → ℝ)
    (P : Finset G) (h : ℝ) (hd : ∀ a, 0 ≤ D a) (hdh : ∀ a, D a ≤ H a)
    (hh : 0 ≤ h) (hlevel : ∀ v ∈ P, h ≤ signedPairWeight neg D v) :
    (h ^ 2 * ∑ s, ∑ t, sharedWeight P H s t ^ 2) ^ 3 ≤
    (∑ x, diffWeight H x ^ 3) ^ 2 * ∑ x, quadWeight H x ^ 3 := by
  let p := fun a ↦ if a ∈ P then (1 : ℝ) else 0
  have hp : ∀ a, 0 ≤ p a := fun a ↦ by unfold p; split <;> norm_num
  have hlev (v : G) : h * p v ≤ signedPairWeight neg D v := by
    by_cases hv : v ∈ P
    · simpa [p, hv] using hlevel v hv
    · simp only [p, ite_eq_right hv, mul_zero]
      exact sum_nonneg fun a _ ↦ mul_nonneg (hd a) (hd _)
  have hH (a : G) : 0 ≤ H a := (hd a).trans (hdh a)
  refine le_trans ?_ (cubic_holder _ _ (diffWeight_nonneg hH) (quadWeight_nonneg hH))
  apply pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [sharedWeight_reverse, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  obtain ⟨hl, he, hu⟩ := signed_pair_lift neg D H p h hd hdh hp hh hlev x
  rw [← mul_assoc, mul_comm _ (diffWeight H x ^ 2)]
  exact mul_le_mul_of_nonneg_left (hl.trans (he.le.trans hu)) (sq_nonneg _)

/-- The two alternatives after combining the lifted lower bound (4) with
the energy estimate (F), the collision estimate (13) and the size bound (E). -/
theorem signed_family_branches (a δ e m k t l E q : ℝ)
    (hm : 5/3 - δ - 3*k + 2*t ≤ m)
    (hE : E ≤ max (13/3 + δ + 4*(a+e) + 12*l) (11/12 + δ/2 + 3*(a+e) + 2*m + 6*l))
    (hq : q ≤ 52/9 - δ/3)
    (hrev : 16/9 + 2*m - 2*k - 5*δ/3 - 2*a - 8*l ≤ (E+q)/2) :
    1/18 ≤ 4*δ + 4*a + 2*e + 14*l + 8*k - 4*t ∨
    7/72 ≤ 11*δ/4 + 7*a/2 + 3*e/2 + 11*l + 5*k - 2*t := by
  rcases le_max_iff.mp hE with hhi | hlo
  · left
    linarith only [hm, hhi, hq, hrev]
  · right
    linarith only [hm, hlo, hq, hrev]

/-- The all-family bound for limiting exponents with density loss `c`.
The loss `e` remains `a + 2*c - δ` even in the dense specialization. -/
theorem signed_family_exponents (a c δ e m k t l E q : ℝ)
    (he : e = a + 2*c - δ) (he0 : 0 ≤ e)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (hl : 0 ≤ l) (hc : k + l ≤ c)
    (hm : 5/3 - δ - 3*k + 2*t ≤ m)
    (hE : E ≤ max (13/3 + δ + 4*(a+e) + 12*l) (11/12 + δ/2 + 3*(a+e) + 2*m + 6*l))
    (hq : q ≤ 52/9 - δ/3)
    (hrev : 16/9 + 2*m - 2*k - 5*δ/3 - 2*a - 8*l ≤ (E+q)/2) :
    1/144 - 11*c/4 ≤ a := by
  rcases signed_family_branches a δ e m k t l E q hm hE hq hrev with hhi | hlo
  · have h : 1/18 ≤ 8*a + 22*c := by linarith
    linarith only [h]
  · have h : 7/72 ≤ 25*a/4 + 33*c/2 := by linarith
    linarith only [h, hk, hl, hc]

/-- A version starting before simplification of the triangle, collision and
reversed-count bounds. The triangle uses its large-level case only if needed. -/
theorem signed_family_from_triangle (a c δ e μ m u k t l E q : ℝ)
    (hδ : 0 ≤ δ) (he : e = a + 2*c - δ) (he0 : 0 ≤ e)
    (htri : 13/9 ≤ μ →
      1 + 2*μ - δ ≤ 4/3 + max (15/2) ((11 + 3*μ - 3*δ)/2) / 3)
    (hkdef : k = 2 - u - m) (hu : u + 2*(m+t)/3 ≤ μ)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (hl : 0 ≤ l) (hc : k + l ≤ c)
    (hE : E ≤ max (13/3 + δ + 4*(a+e) + 12*l) (11/12 + δ/2 + 3*(a+e) + 2*m + 6*l))
    (hq : q ≤ max (μ - 1/3 + 14/3 - 2*δ/3) (max (5-δ) (11/2)))
    (hrev : 2*(m + 4 - δ - 2*l) - (2 + (23/3 - δ)/3 - 2*u) -
      11/3 - 2*l + 2*(m - 1 - a - l) ≤ (E+q)/2) :
    1/144 - 11*c/4 ≤ a := by
  by_contra! h
  have hs : δ < 1/144 := by linarith only [h, he, he0, hk, hl, hc]
  have hμ : μ ≤ 13/9 + δ/3 := by
    by_cases hlarge : 13/9 ≤ μ
    · specialize htri hlarge
      rw [max_eq_right (by linarith only [hlarge, hs] :
        (15:ℝ)/2 ≤ (11 + 3*μ - 3*δ)/2)] at htri
      linarith only [htri]
    · linarith only [hlarge, hδ]
  have hm : 5/3 - δ - 3*k + 2*t ≤ m := by linarith only [hkdef, hu, hμ]
  have hq' : q ≤ 52/9 - δ/3 := by
    refine hq.trans (max_le ?_ (max_le ?_ ?_)) <;> linarith only [hμ, hδ, hs]
  apply h.not_ge
  apply signed_family_exponents a c δ e m k t l E q he he0 hk ht hl hc hm hE hq'
  linarith only [hkdef, hrev]

end Erdos11
end

#print axioms Erdos11.signedPairWeight_diff
#print axioms Erdos11.signed_pair_lift
#print axioms Erdos11.signed_sharedWeight_cube
#print axioms Erdos11.signed_family_branches
#print axioms Erdos11.signed_family_exponents
#print axioms Erdos11.signed_family_from_triangle
