module
public import CliqueProjection

/-!
# Four weighted vertices

This is the lower bound in the ratio argument. All ordered tuples, including
those with repeated entries, may be used. A zero diagonal removes repeats.
-/

@[expose] public section
noncomputable section
namespace Erdos11

open Finset
variable {ι α : Type*}

private def pairMass (s : Finset ι) (h : ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, a i * a j * h i j

private def Projections (s : Finset ι) (h : ι → ι → ℝ) (w : ℝ) : Prop :=
  ∀ a : ι → ℝ, (∀ i ∈ s, 0 ≤ a i) →
    w * (∑ i ∈ s, a i) ^ 2 ≤ pairMass s h a + ∑ i ∈ s, a i ^ 2

private theorem commonExtension (s : Finset ι) (h : ι → ι → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hp : Projections s h w)
    (t : Finset α) (u : α → ℝ) (a : α → ι → ℝ) (B : ℝ)
    (hu : ∀ k ∈ t, 0 ≤ u k)
    (ha : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ a k i)
    (hb : ∀ k ∈ t, ∀ i ∈ s, a k i ≤ B) :
    w * (∑ k ∈ t, u k * ∑ i ∈ s, a k i) ^ 2 ≤ (∑ k ∈ t, u k) *
      ((∑ k ∈ t, u k * pairMass s h (a k)) +
       B * ∑ k ∈ t, u k * ∑ i ∈ s, a k i) := by
  let r := fun k ↦ ∑ i ∈ s, a k i
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul t
    (r := fun k ↦ u k * r k) (g := fun k ↦ u k * (r k)^2) hu
    (fun k hk ↦ mul_nonneg (hu k hk) (sq_nonneg _)) (fun k _ ↦ by exact le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left hc hw).trans ?_
  rw [mul_left_comm w]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hu)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k hk ↦ ?_
  have hdiag : ∑ i ∈ s, (a k i)^2 ≤ B * r k := by
    unfold r
    rw [mul_sum]
    exact sum_le_sum fun i hi ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb k hk i hi) (ha k hk i hi)
  have hl : w * (r k)^2 ≤ pairMass s h (a k) + B * r k :=
    (hp (a k) (ha k hk)).trans (add_le_add le_rfl hdiag)
  rw [mul_left_comm w, mul_left_comm B, ← mul_add]
  exact mul_le_mul_of_nonneg_left hl (hu k hk)

private def c₂ (s : Finset ι) (h : ι → ι → ℝ) : ℝ := ∑ i ∈ s, ∑ j ∈ s, h i j
private def c₃ (s : Finset ι) (h : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, h i j * ∑ k ∈ s, h i k * h j k

/-- Sum of products of all six edge weights over ordered quadruples. -/
def fourCliqueMass (s : Finset ι) (h : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, h i j * ∑ k ∈ s, ∑ l ∈ s,
    (h i k * h j k) * (h i l * h j l) * h k l

private theorem recurrence (s : Finset ι) (h : ι → ι → ℝ) (w D : ℝ)
    (hw : 0 ≤ w) (hp : Projections s h w)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, h i j ≤ D) :
    w * (s.card : ℝ)^2 ≤ c₂ s h + s.card ∧
    w * (c₂ s h)^2 ≤ s.card * (c₃ s h + D * c₂ s h) ∧
    w * (c₃ s h)^2 ≤ c₂ s h * (fourCliqueMass s h + D^2 * c₃ s h) := by
  refine ⟨?_,?_,?_⟩
  · simpa [pairMass,c₂] using hp (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  · have h1 := commonExtension s h w hw hp s (fun _ ↦ 1) h D
      (fun _ _ ↦ zero_le_one) hh hd
    have he : ∑ k ∈ s, pairMass s h (h k) = c₃ s h := by
      unfold c₃ pairMass
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    simpa only [one_mul,he,sum_const,nsmul_eq_mul,mul_one,c₂] using h1
  · have h1 := commonExtension s h w hw hp (s ×ˢ s) (fun k ↦ h k.1 k.2)
      (fun k i ↦ h k.1 i * h k.2 i) (D^2)
      (fun k hk ↦ hh k.1 (mem_product.mp hk).1 k.2 (mem_product.mp hk).2)
      (fun k hk i hi ↦ mul_nonneg (hh _ (mem_product.mp hk).1 i hi)
        (hh _ (mem_product.mp hk).2 i hi))
      (fun k hk i hi ↦ by
        rw [sq]
        exact mul_le_mul (hd _ (mem_product.mp hk).1 i hi)
          (hd _ (mem_product.mp hk).2 i hi) (hh _ (mem_product.mp hk).2 i hi)
          ((hh _ (mem_product.mp hk).1 i hi).trans (hd _ (mem_product.mp hk).1 i hi)))
    simpa only [sum_product, pairMass,c₃,c₂,fourCliqueMass] using h1


private theorem clique_scalar {w D M x y z : ℝ}
    (hw : 0 ≤ w) (hM : 0 < M) (hD : 0 ≤ D) (hx : x ≤ D * M ^ 2)
    (h2 : w * M ^ 2 ≤ x + M)
    (h3 : w * x ^ 2 ≤ M * (y + D * x))
    (h4 : w * y ^ 2 ≤ x * (z + D ^ 2 * y)) :
    w * M ≤ 2 ∨ M * w ^ 3 ≤ 16 * D ^ 2 ∨ M ^ 4 * w ^ 6 ≤ 4 * z := by
  rcases le_or_gt (w * M) 2 with h|h
  · exact Or.inl h
  right
  rcases le_or_gt (M * w ^ 3) (16 * D ^ 2) with e|e
  · exact Or.inl e
  right
  have hw' : 0 < w := by
    by_contra! t
    have := mul_nonpos_of_nonpos_of_nonneg t hM.le
    linarith
  have hd : w ≤ 2 * D := by
    apply le_of_mul_le_mul_right _ (pow_pos hM 2)
    nlinarith only [h2, hx, mul_lt_mul_of_pos_right h hM]
  have e2 : 8 * D < M * w ^ 2 := by
    apply lt_of_mul_lt_mul_right _ hw
    nlinarith only [e, mul_le_mul_of_nonneg_left hd hD]
  have e1 : 4 < M * w := by
    apply lt_of_mul_lt_mul_right _ hw
    nlinarith only [e2, hd]
  have X : 3 / 4 * M ^ 2 * w ≤ x := by
    nlinarith only [h2,mul_lt_mul_of_pos_right e1 hM]
  have xp : 0 < x :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (pow_pos hM _)) hw') X
  have Y : 5 / 8 * M * w ^ 2 * x ≤ y := by
    apply le_of_mul_le_mul_left _ hM
    nlinarith only [h3,mul_le_mul_of_nonneg_right X (mul_nonneg hw xp.le),
      mul_lt_mul_of_pos_right e2 (mul_pos hM xp)]
  have yp : 0 < y :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num) hM) (pow_pos hw' _)) xp) Y
  have Z : 9 / 16 * M * w ^ 3 * y ≤ z := by
    apply le_of_mul_le_mul_left _ xp
    nlinarith only [h4,mul_le_mul_of_nonneg_right Y (mul_nonneg hw yp.le),
      mul_lt_mul_of_pos_right e (mul_pos xp yp)]
  have X' := mul_le_mul_of_nonneg_left X
    (mul_nonneg (mul_nonneg hM.le hM.le) (pow_nonneg hw 5))
  have Y' := mul_le_mul_of_nonneg_left Y (mul_nonneg hM.le (pow_nonneg hw 3))
  nlinarith only [Z,X',Y',mul_nonneg (pow_nonneg hM.le 4) (pow_nonneg hw 6)]

/-- A rank alternative for weights satisfying the projection inequality. -/
theorem four_clique_rank (s : Finset ι) (hs : s.Nonempty) (h : ι → ι → ℝ)
    (w D : ℝ) (hw : 0 ≤ w)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j)
    (hd : ∀ i ∈ s, ∀ j ∈ s, h i j ≤ D)
    (hp : ∀ a : ι → ℝ, (∀ i ∈ s, 0 ≤ a i) →
      w * (∑ i ∈ s, a i) ^ 2 ≤
        (∑ i ∈ s, ∑ j ∈ s, a i * a j * h i j) + ∑ i ∈ s, a i ^ 2) :
    w * s.card ≤ 2 ∨ s.card * w ^ 3 ≤ 16 * D ^ 2 ∨
    (s.card : ℝ) ^ 4 * w ^ 6 ≤ 4 * fourCliqueMass s h := by
  have hm : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hi : 0 ≤ D := by
    obtain ⟨i,hi⟩ := hs
    exact (hh i hi i hi).trans (hd i hi i hi)
  have hcap : c₂ s h ≤ D * s.card ^ 2 := by
    calc
      _ ≤ ∑ _ ∈ s, ∑ _ ∈ s, D :=
        sum_le_sum fun i hi ↦ sum_le_sum (hd i hi)
      _ = _ := by rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]; ring
  obtain ⟨h2,h3,h4⟩ := recurrence s h w D hw hp hh hd
  exact clique_scalar hw hm hi hcap h2 h3 h4

/-- A family of unit-bounded vectors with large projections onto a common
direction forces a large fourth count unless one of two size bounds holds. -/
theorem four_clique_projections {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (u : E) (h : ι → ι → ℝ)
    (hu : ‖u‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hh : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ h i j)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖inner 𝕜 (v i) (v j)‖ ≤ h i j)
    (w D : ℝ) (hw : 0 ≤ w) (hd : ∀ i ∈ s, ∀ j ∈ s, h i j ≤ D)
    (hp : ∀ i ∈ s, w ≤ ‖inner 𝕜 (v i) u‖ ^ 2) :
    w * s.card ≤ 2 ∨ s.card * w ^ 3 ≤ 16 * D ^ 2 ∨
    (s.card : ℝ) ^ 4 * w ^ 6 ≤ 4 * fourCliqueMass s h :=
  four_clique_rank s hs h w D hw hh hd (weighted_projection s v u h hu hv hh hc w hp)

end Erdos11

#print axioms Erdos11.four_clique_rank
#print axioms Erdos11.four_clique_projections
