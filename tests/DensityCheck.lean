import Diagonal
open Erdos11 Filter Finset Topology
namespace DensityCheck
/-- Reconstruct an ordinary one-power frequency from the counted witnesses. -/
theorem single :
    Tendsto (frequency (fun n => Odd n ∧ ¬∃ s j : ℕ, Squarefree s ∧ n = s + 2^j))
      atTop (𝓝 0) ↔ ¬∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧
      ∃ c : ℕ → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD orderOf (2 : ZMod (p^2))] :=
  density_one_power_iff

theorem pairs :
    Tendsto (frequency (fun n => Odd n ∧
        ¬∃ s a b : ℕ, Squarefree s ∧ n = s + 2^a + 2^b)) atTop (𝓝 0) ↔
      ¬∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧
        ∃ r : ℕ → ℕ, ∀ ij : ℕ × ℕ, ∃ p ∈ P,
          2^(ij.1) + 2^(ij.2) ≡ r p [MOD p^2] :=
  density_two_powers_iff

theorem prescribed :
    Tendsto (frequency (fun n => Odd n ∧
      ∀ i s : ℕ, Squarefree s →
        n ≠ s + (2^(i+1) + 2^(i+1+(if 3 ∣ n ∧ ¬9 ∣ n then 3 else 1)))))
      atTop (𝓝 0) ↔
      ¬∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧ 3 ∉ P ∧
        ∃ c : ℕ → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD orderOf (2 : ZMod (p^2))] :=
  diagonal_density_iff

theorem all_shifts (A : Set ℕ) :
    ∃ z : ℝ, Tendsto (frequency (fun n => Odd n ∧
      ∀ i : A, ∀ k, Squarefree k → n ≠ k + i.val)) atTop (𝓝 z) :=
  ⟨_,failure_density (fun i : A => i.val)⟩

theorem no_periodic_residue (A : Set ℕ) :
    Tendsto (frequency (fun n => Odd n ∧ Avoids (fun i : A => i.val) n ∧
      ¬∃ d : ℕ, 0 < d ∧ ∀ t, Odd (n+d*t) ∧ Avoids (fun i : A => i.val) (n+d*t)))
      atTop (𝓝 0) :=
  (sparse_iff_tendsto_zero _).mp (sparse_nonperiodic (fun i : A => i.val))

theorem conditional_cardinality (h : ∀ S : Finset ℕ, (∀ p ∈ S,
    Wieferich p ∧ 100000 < p) → S.card ≤ 313) :
    Tendsto (frequency diagonalFailure) atTop (𝓝 0) := by
  by_contra hb
  obtain ⟨S,hS,hs⟩ := diagonal_density_fiber hb
  exact (h S hs).not_gt hS
end DensityCheck
#print axioms DensityCheck.single
#print axioms DensityCheck.pairs
#print axioms DensityCheck.prescribed
#print axioms DensityCheck.all_shifts
#print axioms DensityCheck.no_periodic_residue
#print axioms DensityCheck.conditional_cardinality
