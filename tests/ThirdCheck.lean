import Erdos11
import Third
open Erdos11
open Filter

example (H : erdos_11) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ k a b l : ℕ, 0 < k ∧ Squarefree k ∧
    1 ≤ a ∧ a < b ∧ b ≤ 57 ∧ l ≠ a ∧ l ≠ b ∧ n = k + 2^a + 2^b + 2^l := by
  refine (eventually_three H).mono ?_
  intro n hn ho
  obtain ⟨k,a,b,l,hk,ha,hab,hb,hla,hlb,he⟩ := hn ho
  exact ⟨k,a,b,l, Nat.pos_of_ne_zero hk.ne_zero,hk,ha,hab,hb,hla,hlb,he⟩

example (n : ℕ) (hn : Odd n) (B : ℕ) (hB : B + 2^57 + 2 ≤ n)
    (H : ∀ m : ℕ, Odd m → B ≤ m → m < n → n ≤ m + 2^57 + 2 →
        ∃ k l : ℕ, Squarefree k ∧ 1 ≤ l ∧ m = k + 2^l) :
    ∃ k a b l : ℕ, 0 < k ∧ Squarefree k ∧ 1 ≤ a ∧ a < b ∧ b ≤ 57 ∧
    1 ≤ l ∧ l ≠ a ∧ l ≠ b ∧ n = k + 2^a + 2^b + 2^l := by
  obtain ⟨k,a,b,l,hk,_,ha,hab,hb,hl,hla,hlb,he⟩ :=
    three_transfer (d:=1) (by decide) hn hB H
  exact ⟨k,a,b,l,Nat.pos_of_ne_zero hk.ne_zero,hk,ha,hab,hb,hl,hla,hlb,he⟩
