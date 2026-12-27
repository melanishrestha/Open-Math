import Joint
open Filter Erdos11 Finset
namespace PatternsCheck

abbrev hit (n s : ℕ) := ∃ m : ℕ, Squarefree m ∧ n = m + s
abbrev pattern (A B : Finset ℕ) (n : ℕ) :=
  Odd n ∧ (∀ s ∈ A, hit n s) ∧ ∀ s ∈ B, ¬ hit n s
abbrev ok (A : Finset ℕ) :=
  ∀ p : ℕ, Nat.Prime p → ∃ r : ℕ, Odd r ∧ ∀ s ∈ A, ¬ r ≡ s [MOD p^2]

variable (A B : Finset ℕ)

example (hd : Disjoint A B) (ha : ok A) (N : ℕ) :
    let y := 4 * A.card + 2
    ∃ a d : ℕ, N < a ∧ 0 < d ∧ ∀ C : ℕ, a + d*y < C →
      ∃ I ⊆ range (y*C), y*C ≤ 2*I.card ∧
        ∀ i ∈ I, pattern A B (a+d*i) := pattern_many hd ha N

example : (∃ᶠ n : ℕ in atTop, pattern A B n) ↔ Disjoint A B ∧ ok A :=
  shift_pattern_iff A B
example {n : ℕ} (h : pattern A B n) :
    ∃ᶠ m : ℕ in atTop, pattern A B m := shift_pattern_frequently h
example (g : ℕ → Prop) : ∃ᶠ n : ℕ in atTop,
    Odd n ∧ ∀ i ∈ A, (hit n (2^i) ↔ g i) := binary_pattern_frequently A g
example (k : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧ hit n 2 ∧ hit n 3 ∧
    ∀ s ≤ k, hit n s → s = 2 ∨ s = 3 := two_successes (Or.inl ⟨1,rfl⟩) k

example : ¬ ∃ᶠ n : ℕ in atTop, pattern {1,3} B n := by
  intro hf
  obtain ⟨r,ho,h⟩ := ((shift_pattern_iff {1,3} B).mp hf).2 2 Nat.prime_two
  have a := h 1 (by simp)
  have b := h 3 (by simp)
  simp only [Nat.ModEq, Nat.odd_iff] at a b ho
  omega

abbrev minima (n J M : ℕ) :=
  IsLeast {j : ℕ | ∃ m : ℕ, Squarefree m ∧ n = m + 2^j} J ∧
  IsLeast {k : ℕ | ∃ a b : ℕ, max a b = k ∧ ∃ m : ℕ,
    Squarefree m ∧ n = m + (2^a + 2^b)} M

example (n J M : ℕ) (h : minima n J M) :
    J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := joint_minima_necessary h
example (J M : ℕ) : (∃ᶠ n : ℕ in atTop, Odd n ∧ minima n J M) ↔
    J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := joint_minima_iff J M
example (M : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧ minima n 0 M :=
  (joint_minima_iff 0 M).mpr (Or.inl rfl)
example : ∃ᶠ n : ℕ in atTop, Odd n ∧ minima n 2026 11 :=
  (joint_minima_iff 2026 11).mpr (by decide)
example : ¬ ∃ᶠ n : ℕ in atTop, Odd n ∧ minima n 2 0 := by
  rw [show (fun n => Odd n ∧ minima n 2 0) = (fun n => Odd n ∧ jointMinima n 2 0) from rfl,
    joint_minima_iff]
  decide

end PatternsCheck
