module
public import PairMoment

/-!
# Reversal and collisions

Each output has two scores s and d. Suppose that the score s of a record
and the score s of its reversal sum to d. We bound the number of records
in terms of collisions of outputs and a convolution of square roots.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Multiplicity of a value in a finite list indexed by a type. -/
def multiplicityOf (s : I → J) (x : J) : ℝ := #{u | s u = x}

omit [Fintype J] in
private theorem mp_pos (s : I → J) (u : I) : 0 < multiplicityOf s (s u) := by
  unfold multiplicityOf
  rw [Nat.cast_pos]
  exact card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem multiplicity_sum (s : I → J) (f : J → ℝ) :
    ∑ j, multiplicityOf s j * f j = ∑ u, f (s u) := by
  rw [← sum_fiberwise univ s (fun u ↦ f (s u))]
  refine sum_congr rfl fun j _ ↦ ?_
  calc
    _ = ∑ _u ∈ univ.filter (fun u ↦ s u = j), f j := by
      simp [multiplicityOf]
    _ = _ := sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2]

theorem root_multiplicity_sum (s : I → J) :
    ∑ j, √(multiplicityOf s j) ≤ Fintype.card I := by
  have h := multiplicity_sum s (fun _ ↦ 1)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h
  rw [← h]
  refine sum_le_sum fun j _ ↦ ?_
  unfold multiplicityOf
  generalize #{u | s u = j} = m
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.cast_succ, Real.sqrt_le_iff]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]

variable {N : ℕ} [NeZero N]

private def ratioRoot (s : I → ZMod N) (x d : ZMod N) : ℝ :=
  √(√(multiplicityOf s (d-x)) / √(multiplicityOf s x))

omit [NeZero N] in
private theorem ratioRoot_sq (s : I → ZMod N) (x d : ZMod N) :
    multiplicityOf s x * (ratioRoot s x d)^2 =
      √(multiplicityOf s x) * √(multiplicityOf s (d-x)) := by
  unfold ratioRoot
  rw [Real.sq_sqrt (by positivity)]
  have hh : 0 ≤ multiplicityOf s x := by unfold multiplicityOf; positivity
  by_cases hx : √(multiplicityOf s x) = 0
  · rw [hx, zero_mul, div_zero, mul_zero]
  · calc
      _ = √(multiplicityOf s x) ^ 2 *
          (√(multiplicityOf s (d-x)) / √(multiplicityOf s x)) := by rw [Real.sq_sqrt hh]
      _ = _ := by field_simp

omit [NeZero N] in
private theorem ratioRoot_add (s : I → ZMod N) (u v : I) :
    2 ≤ ratioRoot s (s u) (s u+s v) + ratioRoot s (s v) (s v+s u) := by
  unfold ratioRoot
  rw [add_sub_cancel_left, add_sub_cancel_left]
  have hu := mp_pos s u
  have hv := mp_pos s v
  have h : ∀ a : ℝ, 0 < a → 2 ≤ a + a⁻¹ := by
    intro a ha
    rw [add_comm a, ← sub_le_iff_le_add, ← one_div, le_div_iff₀ ha]
    nlinarith [sq_nonneg (a-1)]
  rw [← inv_div (√(multiplicityOf s (s v))) (√(multiplicityOf s (s u))), Real.sqrt_inv]
  apply h
  positivity

omit [DecidableEq J] in
private theorem ratioRoot_total (s : I → ZMod N) (d : J → ZMod N) :
    ∑ z : I × J, ratioRoot s (s z.1) (d z.2) ^ 2 =
      ∑ x, ∑ y, √(multiplicityOf s x) * √(multiplicityOf s y) * multiplicityOf d (x+y) := by
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ = ∑ v, ∑ x, √(multiplicityOf s x) * √(multiplicityOf s (d v-x)) := by
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← multiplicity_sum s (fun x ↦ ratioRoot s x (d v) ^ 2)]
      exact sum_congr rfl fun x _ ↦ ratioRoot_sq _ _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← multiplicity_sum d (fun z ↦ √(multiplicityOf s x) * √(multiplicityOf s (z-x)))]
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
      intro z
      change _ = √(multiplicityOf s x) * √(multiplicityOf s (z-x)) * multiplicityOf d (x+(z-x))
      rw [show x + (z-x) = z by abel, mul_comm (multiplicityOf d z)]


variable {W : Type*} [Fintype W] [DecidableEq I]

/-- The second moment of recorded output multiplicities times a square-root
convolution bounds the square of the number of records. -/
theorem reversal_weight_bound (s : I → ZMod N) (d : J → ZMod N)
    (out : W → I × J) (rev : W ≃ W)
    (hrev : ∀ w, rev (rev w) = w)
    (h : ∀ w, s (out w).1 + s (out (rev w)).1 = d (out w).2) :
    (Fintype.card W : ℝ) ^ 2 ≤
      (∑ z, multiplicityOf out z ^ 2) *
        ∑ x, ∑ y, √(multiplicityOf s x) * √(multiplicityOf s y) * multiplicityOf d (x+y) := by
  let g : I × J → ℝ := fun z ↦ ratioRoot s (s z.1) (d z.2)
  have hge : (Fintype.card W : ℝ) ≤ ∑ z, multiplicityOf out z * g z := by
    rw [multiplicity_sum]
    have hl : ∑ _ : W, (2 : ℝ) ≤ ∑ w, (g (out w) + g (out (rev w))) := by
      refine sum_le_sum fun w _ ↦ ?_
      dsimp only [g]
      rw [← h w, ← h (rev w), hrev w]
      exact ratioRoot_add _ _ _
    have he : ∑ w, g (out w) = ∑ w, g (out (rev w)) :=
      Fintype.sum_equiv rev.symm _ _ (fun w ↦ by rw [rev.apply_symm_apply])
    rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← he] at hl
    linarith only [hl]
  rw [← ratioRoot_total]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hge 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (multiplicityOf out) g)

end Erdos11
end

#print axioms Erdos11.multiplicity_sum
#print axioms Erdos11.root_multiplicity_sum
#print axioms Erdos11.reversal_weight_bound
