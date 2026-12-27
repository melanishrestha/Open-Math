import ThreeWalk
open Erdos11 Finset

-- One oriented copy in each direction for every pair of allowed vertices.
example {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] (v : I → ZMod (p^2))
    (c : I × I → ZMod (p^2)) (hc : ∀ i j, c (i,j) = v i + v j)
    (B : ℝ) (hb : 0 ≤ B)
    (hB : ∀ i, i ≠ 0 → ‖cyclicSum (multiplicityOf c) i‖ ≤ B) :
    (↑(p^2 : ℕ) : ℝ) * (Fintype.card (I × I) : ℝ)^6 ≤
      (Fintype.card I : ℝ)^4 *
      ((∑ z, multiplicityOf (walkOutput Prod.fst (Equiv.prodComm I I) id) z ^ 2) *
        (Fintype.card (I × I) * (Fintype.card ((I × I) × I) : ℝ)^2 +
          B * (↑(p^2 : ℕ) * Fintype.card ((I × I) × I)))) := by
  exact edge_collision_bound Prod.fst (Equiv.prodComm I I) (fun _ ↦ rfl)
    id v c (fun i ↦ hc i.1 i.2) B hb hB

-- If two vertices have the same value, both copies still affect the score counts.
example (N : ℕ) [NeZero N] (x : ZMod N) :
    multiplicityOf (fun _ : Bool ↦ x) x = 2 := by
  simp [multiplicityOf]

example {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (src : E → V) (flip : E ≃ E) :
    (Fintype.card E : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 2 *
       Fintype.card (ThreeWalk src flip) := by
  rw [three_walk_count]
  exact three_edge_degree_lower src flip
