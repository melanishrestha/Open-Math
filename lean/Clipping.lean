module
public import LowLabel

/-!
# Clipping the losses of the first family

After division by the high avoidance polynomial, an individual charge is
a vertex weight times a deletion ratio. A compatible pair receives a
coefficient at most one by deletion_comparison. The two charge vectors
may be functions of two independent parts of the conditioning data.
-/

@[expose] public section
noncomputable section
namespace Erdos11

open Finset
variable {A B U V : Type*}

/-- The normalized polynomial for two families, before subtracting
the labels incompatible with every other low label. -/
def crossBound (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (x : A → ℝ) (y : B → ℝ) : ℝ :=
  1 - ∑ i ∈ s, x i - ∑ j ∈ t, y j +
    ∑ i ∈ s, ∑ j ∈ t, x i * y j * k i j

private theorem cross_swap (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (x : A → ℝ) (y : B → ℝ) :
    crossBound s t k x y = crossBound t s (fun j i ↦ k i j) y x := by
  unfold crossBound
  rw [sum_comm (s := s) (t := t)]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

private theorem cross_line (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (x : A → ℝ) (y : B → ℝ) :
    crossBound s t k x y = 1 - ∑ j ∈ t, y j -
      ∑ i ∈ s, x i * (1 - ∑ j ∈ t, y j * k i j) := by
  simp only [crossBound, mul_sub, mul_one, mul_sum, sum_sub_distrib, mul_assoc]
  ring

private theorem cross_left (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ t, k i j ≤ 1)
    {x X : A → ℝ} (y : B → ℝ) (h : ∀ i ∈ s, x i ≤ X i)
    (hy : ∀ j ∈ t, 0 ≤ y j) (hY : ∑ j ∈ t, y j ≤ 1) :
    crossBound s t k X y ≤ crossBound s t k x y := by
  rw [cross_line, cross_line s t k x]
  apply sub_le_sub_left
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (h i hi) ?_
  apply sub_nonneg.mpr
  refine le_trans (sum_le_sum ?_) hY
  exact fun j hj ↦ mul_le_of_le_one_right (hy j hj) (hk i hi j hj)

private theorem cross_zero (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ t, k i j ≤ 1)
    (x : A → ℝ) (y : B → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ j ∈ t, 0 ≤ y j) (hX : ∑ i ∈ s, x i = 1) :
    crossBound s t k x y ≤ 0 := by
  rw [cross_swap, cross_line, hX, sub_self]
  apply sub_nonpos.mpr
  refine sum_nonneg fun j hj ↦ mul_nonneg (hy j hj) (sub_nonneg.mpr ?_)
  refine le_trans (sum_le_sum ?_) hX.le
  exact fun i hi ↦ mul_le_of_le_one_right (hx i hi) (hk i hi j hj)


private theorem cross_mean (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (u : Finset U) (p : U → ℝ) (hp : ∑ a ∈ u, p a = 1)
    (x : U → A → ℝ) (y : B → ℝ) :
    crossBound s t k (fun i ↦ ∑ a ∈ u, p a * x a i) y =
      ∑ a ∈ u, p a * crossBound s t k (x a) y := by
  let d := 1 - ∑ j ∈ t, y j
  let r := fun i ↦ 1 - ∑ j ∈ t, y j * k i j
  have e (z : A → ℝ) : crossBound s t k z y = d - ∑ i ∈ s, z i * r i :=
    cross_line s t k z y
  simp only [e, mul_sub, sum_sub_distrib]
  rw [← sum_mul, hp, one_mul]
  congr 1
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem cross_independent (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (u : Finset U) (v : Finset V) (p : U → ℝ) (r : V → ℝ)
    (hp : ∑ a ∈ u, p a = 1) (hr : ∑ b ∈ v, r b = 1)
    (x : U → A → ℝ) (y : V → B → ℝ) :
    crossBound s t k (fun i ↦ ∑ a ∈ u, p a * x a i)
        (fun j ↦ ∑ b ∈ v, r b * y b j) =
      ∑ a ∈ u, p a * ∑ b ∈ v, r b * crossBound s t k (x a) (y b) := by
  rw [cross_mean s t k u p hp]
  refine sum_congr rfl fun a _ ↦ congrArg (p a * ·) ?_
  rw [cross_swap, cross_mean _ _ _ v r hr]
  exact sum_congr rfl fun b _ ↦ congrArg (r b * ·) (cross_swap s t k _ _).symm


/-- Recover the two-family polynomial after averaging independent
conditioning parameters. Only a pointwise bound for first-family load
less than one is needed. The right side may include the nonnegative
loss of any vertices incompatible with both families. -/
theorem clipped_cross_bound (s : Finset A) (t : Finset B) (k : A → B → ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ t, k i j ≤ 1)
    (u : Finset U) (v : Finset V) (p : U → ℝ) (r : V → ℝ)
    (hp : ∑ a ∈ u, p a = 1) (hr : ∑ b ∈ v, r b = 1)
    (hp0 : ∀ a ∈ u, 0 ≤ p a) (hr0 : ∀ b ∈ v, 0 ≤ r b)
    (x : U → A → ℝ) (y : V → B → ℝ)
    (hx : ∀ a ∈ u, ∀ i ∈ s, 0 ≤ x a i)
    (hy : ∀ b ∈ v, ∀ j ∈ t, 0 ≤ y b j)
    (X : A → ℝ) (Y : B → ℝ)
    (hX : ∀ i ∈ s, ∑ a ∈ u, p a * x a i ≤ X i)
    (hY : ∀ j ∈ t, ∑ b ∈ v, r b * y b j ≤ Y j)
    (hXt : ∑ i ∈ s, X i ≤ 1) (hYt : ∑ j ∈ t, Y j ≤ 1)
    (z : U → V → ℝ)
    (hz : ∀ a ∈ u, ∀ b ∈ v, 0 ≤ z a b)
    (small : ∀ a ∈ u, ∑ i ∈ s, x a i < 1 → ∀ b ∈ v,
      crossBound s t k (x a) (y b) ≤ z a b) :
    crossBound s t k X Y ≤ ∑ a ∈ u, p a * ∑ b ∈ v, r b * z a b := by
  let d (a : U) := ∑ i ∈ s, x a i
  let f (a : U) (i : A) := x a i / max 1 (d a)
  have one (a : U) : 1 ≤ max 1 (d a) := le_max_left _ _
  have fp (a : U) (ha : a ∈ u) (i : A) (hi : i ∈ s) :
      0 ≤ f a i :=
    div_nonneg (hx a ha i hi) (zero_le_one.trans (one a))
  have hF (i : A) (hi : i ∈ s) : ∑ a ∈ u, p a * f a i ≤ X i := by
    refine le_trans (sum_le_sum ?_) (hX i hi)
    exact fun a ha ↦ mul_le_mul_of_nonneg_left
      (div_le_self (hx a ha i hi) (one a)) (hp0 a ha)
  have Xp (i : A) (hi : i ∈ s) : 0 ≤ X i :=
    le_trans (sum_nonneg fun a ha ↦ mul_nonneg (hp0 a ha) (hx a ha i hi)) (hX i hi)
  let G (j : B) := ∑ b ∈ v, r b * y b j
  have gp (j : B) (hj : j ∈ t) : 0 ≤ G j :=
    sum_nonneg fun b hb ↦ mul_nonneg (hr0 b hb) (hy b hb j hj)
  have hG : ∑ j ∈ t, G j ≤ 1 := (sum_le_sum hY).trans hYt
  have h1 : crossBound s t k X Y ≤ crossBound s t k X G := by
    rw [cross_swap, cross_swap s t k X G]
    exact cross_left _ _ _ (fun j hj i hi ↦ hk i hi j hj) X hY Xp hXt
  refine le_trans (h1.trans (cross_left s t k hk G hF gp hG)) ?_
  unfold G
  rw [cross_independent s t k u v p r hp hr]
  refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left ?_ (hr0 b hb)) (hp0 a ha)
  by_cases low : d a < 1
  · have fe : f a = x a := by
      funext i
      simp [f, max_eq_left low.le]
    rw [fe]
    exact small a ha low b hb
  · have dh : 1 ≤ d a := not_lt.mp low
    have hf : ∑ i ∈ s, f a i = 1 := by
      simp only [f, max_eq_right dh, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ (zero_lt_one.trans_le dh).ne'
    exact (cross_zero _ _ _ hk (f a) (y b) (fp a ha) (hy b hb) hf).trans (hz a ha b hb)

end Erdos11
end

#print axioms Erdos11.cross_independent
#print axioms Erdos11.clipped_cross_bound
