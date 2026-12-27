import ThreeWalk
open Erdos11 Finset
namespace FiniteKeys
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
abbrev Edge := Bool × Bool
def opposite : Edge ≃ Edge where
  toFun e := (!e.1, e.2)
  invFun e := (!e.1, e.2)
  left_inv := by rintro ⟨b,k⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,k⟩; cases b <;> rfl

def countQ {W K : Type} [Fintype W] [Fintype K] [DecidableEq K] (k : W → K) : ℕ :=
  ∑ z, (#{w | k w = z}) ^ 2

theorem countQ_is_moment {W K : Type} [Fintype W] [Fintype K] [DecidableEq K] (k : W → K) :
    (countQ k : ℝ) = ∑ z, multiplicityOf k z ^ 2 := by
  simp only [countQ, multiplicityOf, Nat.cast_sum, Nat.cast_pow]

-- Two tagged singleton parts, with two parallel edges. All vertex and list values are 0.
abbrev Vertex := Unit ⊕ Unit
def part (e : Edge) : Vertex := if e.1 then .inr () else .inl ()
def label (e : Edge) : Bool := e.2
def same (_ : Edge) : Bool := false

theorem two_parts :
    Fintype.card (ThreeWalk part opposite) = 16 ∧
    countQ (walkOutput part opposite label) = 32 ∧
    countQ (walkOutput part opposite same) = 128 := by
  decide +kernel

theorem two_parts_moment :
    (∑ z, multiplicityOf (walkOutput part opposite label) z ^ 2) = 32 ∧
    (∑ z, multiplicityOf (walkOutput part opposite same) z ^ 2) = 128 := by
  rw [← countQ_is_moment, ← countQ_is_moment, two_parts.2.1, two_parts.2.2]
  norm_num

theorem two_parts_bound :
    (1 : ℝ) * (Fintype.card Edge : ℝ) ^ 6 ≤
      (Fintype.card Vertex : ℝ) ^ 4 *
      ((∑ z, multiplicityOf (walkOutput part opposite label) z ^ 2) *
        (Fintype.card Bool * (Fintype.card (Bool × Vertex) : ℝ)^2 +
          0 * (1 * Fintype.card (Bool × Vertex)))) := by
  simpa only [Nat.cast_one] using
    edge_collision_bound part opposite (fun e ↦ opposite.symm_apply_apply e) label
      (fun _ ↦ (0 : ZMod 1)) (fun _ ↦ 0) (by simp) 0 le_rfl
      (fun i h ↦ False.elim (h (Subsingleton.elim i _)))

-- For these counts at modulus 9 the raw cap 2 works. Substitution of 1 fails.
theorem raw_cap_required :
    (9 : ℕ) * 16 ^ 2 ≤ 32 * (2 * 4 ^ 2 + 2 * (9 * 4)) ∧
    (9 : ℕ) * 16 ^ 2 > 32 * (2 * 4 ^ 2 + 1 * (9 * 4)) ∧
    (9 : ℕ) * 4 ^ 6 > 2 ^ 4 * (32 * (2 * 4 ^ 2 + 1 * (9 * 4))) := by
  decide

-- One center, two leaves, one undirected edge to each. Again every value is zero.
abbrev Star := Unit ⊕ Bool
def star (e : Edge) : Star := if e.1 then .inr e.2 else .inl ()
def starLab (e : Edge) : Bool := e.1 && e.2
def along (w : ThreeWalk star opposite) : (Bool × Star) × Bool :=
  ((starLab (opposite w.2.1), star (opposite w.2.2)), starLab w.1)

theorem star_counts :
    Fintype.card (ThreeWalk star opposite) = 8 ∧
    countQ (walkOutput star opposite starLab) = 20 ∧ countQ along = 12 := by
  decide +kernel

#print axioms raw_cap_required
#print axioms two_parts
#print axioms two_parts_moment
#print axioms two_parts_bound
#print axioms star_counts
end FiniteKeys
