module

public import Transfer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Exactly prescribed numbers of distinct powers

A short positive one-power bound yields exact-cardinality representations
well beyond the original dyadic interval.
-/

@[expose] public section
namespace Erdos11

open Finset

private theorem band_select {T : ℕ} (H : ShortRange T)
    (h r n : ℕ) (hr : r+14 ≤ T) (hl : r+14 ≤ h) (hu : h ≤ T+r)
    (hn : Odd n) (lo : 2^(r+14)+3 ≤ n + 2^14)
    (hi : n + 2^(h-r) < 2^h + 2^T) :
    ∃ (k b : ℕ) (S : Finset ℕ), Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧
      S.card = r ∧ (∀ j ∈ S, 14 ≤ j ∧ j < h) ∧ n = k + 2^b + ∑ i ∈ S, 2^i := by
  induction h generalizing r n with
  | zero => omega
  | succ h ih =>
    cases r with
    | zero =>
      rw [Nat.sub_zero] at hi
      obtain ⟨k,b,hk,hb,hc,he⟩ := H n hn (by omega) (by omega)
      exact ⟨k,b,∅,hk,hb,hc,card_empty,by simp,by simpa using he⟩
    | succ r =>
      rw [Nat.succ_sub_succ_eq_sub,pow_succ] at hi
      rw [show r+1+14 = r+14+1 by omega,pow_succ] at lo
      by_cases take : 2^h + 2^(r+14)+3 ≤ n + 2^14
      · have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 14 ≤ r+14 by omega)
        have hn' : Odd (n-2^h) := by
          rw [Nat.odd_iff] at hn ⊢
          obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
          rw [hv,pow_succ] at take ⊢
          omega
        obtain ⟨k,b,S,hk,hb,hc,hs,hS,he⟩ := ih r (n-2^h) (by omega) (by omega)
          (by omega) hn' (by omega) (by omega)
        have hm : h ∉ S := fun m => (lt_irrefl _ (hS h m).2)
        refine ⟨k,b,insert h S,hk,hb,hc,by rw [card_insert_of_notMem hm,hs],?_,?_⟩
        · intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · omega
          have := hS j hj
          omega
        · rw [sum_insert hm]
          omega
      · have rle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
          (show r+14+1 ≤ T by omega)
        have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
          (show h-(r+1)+1 ≤ T by omega)
        rw [pow_succ] at rle hle
        have height : r+1+14 ≤ h := by
          by_contra! hlt
          rw [show h = r+14 by omega] at take
          omega
        obtain ⟨k,b,S,hk,hb,hc,hs,hS,he⟩ := ih (r+1) n hr height (by omega) hn
          (by rw [show r+1+14 = r+14+1 by omega,pow_succ]; omega) (by omega)
        refine ⟨k,b,S,hk,hb,hc,hs,?_,he⟩
        intro j hj
        exact ⟨(hS j hj).1,Nat.lt_succ_of_lt (hS j hj).2⟩

/-- For exactly r+1 distinct powers the range grows to 2^(T+r). Exactly
one exponent lies below 14, and all shifts are positive even numbers. -/
theorem prescribed_distinct {T r n : ℕ} (H : ShortRange T) (hr : r+14 ≤ T)
    (hn : Odd n) (lo : 2^(r+14)+3 ≤ n+2^14) (hi : n < 2^(T+r)) :
    ∃ (k : ℕ) (S : Finset ℕ), Squarefree k ∧ S.card = r+1 ∧
      (∀ j ∈ S, 1 ≤ j ∧ j < T+r) ∧ (S.filter (fun i => i ≤ 13)).card = 1 ∧
      n = k + ∑ i ∈ S, 2^i := by
  obtain ⟨k,b,S,hk,hb,hc,hs,hS,he⟩ := band_select H (T+r) r n hr (by omega)
    le_rfl hn lo (by rw [Nat.add_sub_cancel]; omega)
  have hm : b ∉ S := fun m => by have := hS b m; omega
  refine ⟨k,insert b S,hk,by rw [card_insert_of_notMem hm,hs],?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · omega
    have := hS j hj
    omega
  · have eq : (insert b S).filter (fun i => i ≤ 13) = {b} := by
      ext j
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h|h,hj⟩
        · exact h
        have := hS j h
        omega
      · rintro rfl
        exact ⟨Or.inl rfl,hc⟩
    rw [eq,card_singleton]
  rw [sum_insert hm,← add_assoc]
  exact he

end Erdos11

#print axioms Erdos11.prescribed_distinct
