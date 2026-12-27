module
public import ReverseFourier
public import ReverseWeight

/-!
# Fourier bound for three-edge walks

Record the first edge sum, final vertex and middle edge sum. On reversal
the first two records yield complementary differences. We obtain a single
finite inequality using the nonconstant transforms of the middle sum list.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {I J W : Type*} [Fintype I] [Fintype J] [Fintype W]
variable [DecidableEq I] [DecidableEq J] {N : ℕ} [NeZero N]

/-- The sharp reversal comparison for a finite pair of output labels.
B bounds unnormalized sums on the second list. -/
theorem reversal_fourier_bound (s : I → ZMod N) (d : J → ZMod N)
    (out : W → I × J) (rev : W ≃ W)
    (hrev : ∀ w, rev (rev w) = w)
    (h : ∀ w, s (out w).1 + s (out (rev w)).1 = d (out w).2)
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf d) i‖ ≤ B) :
    (N : ℝ) * (Fintype.card W : ℝ) ^ 2 ≤
      (∑ z, multiplicityOf out z ^ 2) *
        (Fintype.card J * (Fintype.card I : ℝ)^2 + B * (N * Fintype.card I)) := by
  let g := fun x ↦ √(multiplicityOf s x)
  have hsum : ∑ x, g x ^ 2 = Fintype.card I := by
    have h₁ := multiplicity_sum s (fun _ ↦ 1)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h₁
    rw [← h₁]
    exact sum_congr rfl fun _ _ ↦ Real.sq_sqrt (by unfold multiplicityOf; positivity)
  have hcard : ∑ x, multiplicityOf d x = Fintype.card J := by
    simpa using multiplicity_sum d (fun _ ↦ 1)
  have hmain := cyclic_diagonal_bound (multiplicityOf d) g
    (fun _ ↦ by unfold multiplicityOf; positivity) (fun _ ↦ Real.sqrt_nonneg _) B hb hB
  rw [hcard, hsum] at hmain
  refine (mul_le_mul_of_nonneg_left (reversal_weight_bound s d out rev hrev h)
    (Nat.cast_nonneg N)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hmain.trans ?_) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (root_multiplicity_sum s) 2)
    (Nat.cast_nonneg _)) _

/-- For walks (a,y,t,b), take last = b, pen = t, first = a+y and mid = y+t.
The walk set can contain repetitions and vertices with equal values. -/
theorem three_edge_bound (v : I → ZMod N) (c : J → ZMod N)
    (last pen : W → I) (first mid : W → J) (rev : W ≃ W)
    (hrev : ∀ w, rev (rev w) = w)
    (hf : ∀ w, c (first w) = v (last (rev w)) + v (pen (rev w)))
    (hm : ∀ w, c (mid w) = v (pen (rev w)) + v (pen w))
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf c) i‖ ≤ B) :
    (N : ℝ) * (Fintype.card W : ℝ) ^ 2 ≤
      (∑ z, multiplicityOf (fun w ↦ ((first w, last w), mid w)) z ^ 2) *
        (Fintype.card J * (Fintype.card (J × I) : ℝ)^2 +
          B * (N * Fintype.card (J × I))) := by
  refine reversal_fourier_bound (fun z ↦ c z.1 - v z.2) c
    (fun w ↦ ((first w, last w), mid w)) rev hrev ?_ B hb hB
  intro w
  change (c (first w) - v (last w)) + (c (first (rev w)) - v (last (rev w))) = c (mid w)
  rw [hf w, hf (rev w), hrev w, hm w]
  abel

end Erdos11
end

#print axioms Erdos11.reversal_fourier_bound
#print axioms Erdos11.three_edge_bound
