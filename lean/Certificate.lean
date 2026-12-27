module
public import Erdos11
import Mathlib.Tactic.NormNum.Prime

namespace Erdos11

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem success : Squarefree (1125957815425617 : ℕ) := by
  change Squarefree (3 * 97 * 559313 * 6917899 : ℕ)
  refine (Nat.squarefree_mul (by decide : Nat.Coprime (3*97*559313) 6917899)).mpr ⟨?_, ?_⟩
  · refine (Nat.squarefree_mul (by decide : Nat.Coprime (3*97) 559313)).mpr ⟨?_, ?_⟩
    · refine (Nat.squarefree_mul (by decide : Nat.Coprime 3 97)).mpr ⟨?_, ?_⟩
      · exact (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree
      · exact (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree
    · exact (Nat.prime_iff.mp (by norm_num : Nat.Prime 559313)).squarefree
  · exact (Nat.prime_iff.mp (by norm_num : Nat.Prime 6917899)).squarefree

private def blocker (i : Fin 10) : ℕ :=
  [2,13,3,41,5,11,7,19,3,83][i.val]'i.isLt

private theorem blocks : ∀ i : Fin 10, (blocker i).Prime ∧
    blocker i * blocker i ∣ (1125957815426641 : ℕ) - 2^i.val := by
  decide +kernel

/-- A single odd input above 2^50 with least exponent 10, including zero in the search. -/
public theorem least_exponent_ten :
    let n : ℕ := 1125957815426641
    Odd n ∧ 2^50 < n ∧ (∃ k : ℕ, Squarefree k ∧ n = k + 2^10) ∧
    ∀ j : ℕ, j < 10 → ¬ ∃ k : ℕ, Squarefree k ∧ n = k + 2^j := by
  dsimp only
  refine ⟨Nat.odd_iff.mpr (by decide), by decide,
    ⟨1125957815425617, success, by decide⟩, ?_⟩
  rintro j hj ⟨k, hk, he⟩
  obtain ⟨hp, hd⟩ := blocks ⟨j, hj⟩
  dsimp only at hd
  rw [show 1125957815426641 - 2^j = k by omega] at hd
  exact Nat.squarefree_iff_prime_squarefree.mp hk _ hp hd

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem success16 : Squarefree (11387974042225030813835845 : ℕ) := by
  change Squarefree (5 * 2657 * 49003 * 51941 * 350767 * 960137 : ℕ)
  repeat' first
    | apply (Nat.squarefree_mul (by decide)).mpr
    | constructor
    | exact (Nat.prime_iff.mp (by norm_num)).squarefree

private def blocker16 (i : Fin 16) : ℕ :=
  [2,3,13,7,19,11,37,3,5,41,17,43,31,3,29,23][i.val]'i.isLt

private theorem blocks16 : ∀ i : Fin 16, (blocker16 i).Prime ∧
    blocker16 i * blocker16 i ∣ (11387974042225030813901381 : ℕ) - 2^i.val := by
  decide +kernel

/-- A single odd input above 2^50 with least exponent 16, including zero in the search. -/
public theorem least_exponent_sixteen :
    let n : ℕ := 11387974042225030813901381
    Odd n ∧ 2^50 < n ∧ (∃ k : ℕ, Squarefree k ∧ n = k + 2^16) ∧
    ∀ j : ℕ, j < 16 → ¬ ∃ k : ℕ, Squarefree k ∧ n = k + 2^j := by
  dsimp only
  refine ⟨Nat.odd_iff.mpr (by decide), by decide,
    ⟨11387974042225030813835845, success16, by decide⟩, ?_⟩
  rintro j hj ⟨k, hk, he⟩
  obtain ⟨hp, hd⟩ := blocks16 ⟨j, hj⟩
  dsimp only at hd
  rw [show 11387974042225030813901381 - 2^j = k by omega] at hd
  exact Nat.squarefree_iff_prime_squarefree.mp hk _ hp hd

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem success12 : Squarefree (1142409838060681 : ℕ) := by
  change Squarefree (45673 * 68917 * 362941 : ℕ)
  repeat' first
    | apply (Nat.squarefree_mul (by decide +kernel)).mpr
    | constructor
    | exact (Nat.prime_iff.mp (by norm_num)).squarefree

private def blocker12 (i : Fin 12) : ℕ :=
  [2,5,71,3,109,19,17,11,13,3,7,47][i.val]'i.isLt

private theorem blocks12 : ∀ i : Fin 12, (blocker12 i).Prime ∧
    blocker12 i * blocker12 i ∣ (1142409838064777 : ℕ) - 2^i.val := by
  decide +kernel

/-- A single odd input above 2^50 with least exponent 12, including zero in the search. -/
public theorem least_exponent_twelve :
    let n : ℕ := 1142409838064777
    Odd n ∧ 2^50 < n ∧ n < 2^51 ∧ (∃ k : ℕ, Squarefree k ∧ n = k + 2^12) ∧
    ∀ j : ℕ, j < 12 → ¬ ∃ k : ℕ, Squarefree k ∧ n = k + 2^j := by
  dsimp only
  refine ⟨Nat.odd_iff.mpr (by decide +kernel), by decide +kernel, by decide +kernel,
    ⟨1142409838060681, success12, by decide +kernel⟩, ?_⟩
  rintro j hj ⟨k, hk, he⟩
  obtain ⟨hp, hd⟩ := blocks12 ⟨j, hj⟩
  dsimp only at hd
  rw [show 1142409838064777 - 2^j = k by omega] at hd
  exact Nat.squarefree_iff_prime_squarefree.mp hk _ hp hd

end Erdos11

#print axioms Erdos11.least_exponent_ten
#print axioms Erdos11.least_exponent_sixteen
#print axioms Erdos11.least_exponent_twelve
