import HighBits
open Erdos11

example : ShortRange 50 ↔ HercherBound := Iff.rfl
example (h : HercherBound) (n : ℕ) (hn : Odd n) (lo : 7 ≤ n) (hi : n < 2^51) :
    ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ b < (n-2).log2 ∧ (n-2).log2 ≤ 50 ∧
    n = k + 2^(n-2).log2 + 2^b :=
  distinct_of_short (T := 50) h hn lo hi

example (h : ∀ m, Odd m → 1 < m → Erdos11.One m) (n : ℕ) (ho : Odd n) (hl : 7 ≤ n) :
    ∃ k a b : ℕ, Squarefree k ∧ b < a ∧ n = k + 2^a + 2^b := by
  obtain ⟨k,a,b,hk,_,hba,_,he⟩ := distinct_transfer (T:=n.log2) (d:=0) (by decide)
    (fun m hm ht _ => by
      obtain ⟨k,b,hk,he⟩ := h m hm ht
      exact ⟨k,b,hk,Nat.zero_le _,he⟩) ho hl Nat.lt_log2_self
  exact ⟨k,a,b,hk,hba,he⟩

example (h : HercherBound) (n : ℕ) (hn : Odd n) (hl : 2^50+3 ≤ n+2^14) (hi : n < 2^86) :
    ∃ (k : ℕ) (S : Finset ℕ), Squarefree k ∧ S.card = 37 ∧
      (∀ j ∈ S, 1 ≤ j ∧ j < 86) ∧ (S.filter (fun i => i ≤ 13)).card = 1 ∧
      n = k + ∑ i ∈ S, 2^i := prescribed_distinct (T:=50) (r:=36) h (by decide) hn hl hi
