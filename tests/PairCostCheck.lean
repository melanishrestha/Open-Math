import PairCost

open Erdos11 Finset
set_option autoImplicit false

-- The even endpoint attains the uniform cost. The next odd order misses
-- equality by exactly one in the cross multiplication.
example : (182 : ℚ) / 364^2 = 1 / 728 ∧ (183 : ℚ) / 365^2 < 1 / 728 := by
  norm_num

example (t : ℕ) (ht : 364 ≤ t) :
    (↑((t + 1) / 2 : ℕ) : ℚ) / (t : ℚ)^2 ≤ 1 / 728 :=
  pairCost_nonzero_le ht (by omega)

-- Exactly 415 abstract indices suffice. Use all exceptional half-orders
-- and use side 364 for every unmarked index, including repeats.
example :
    ∃ (W Z : Finset ℕ) (t : ℕ → ℕ) (c : ℕ → ℚ),
      W.card = 415 ∧ Z ⊆ W ∧ (∀ p ∈ W, 364 ≤ t p) ∧
      (∀ p ∈ Z, 2 ∣ t p) ∧ Set.InjOn t ↑Z ∧
      (∀ p ∈ Z, c p ≤ 1 / (t p : ℚ)) ∧
      (∀ p ∈ W, p ∉ Z → c p ≤ 1 / 728) ∧
      667 / 1000 < ∑ p ∈ W, c p := by
  let W := Ico (182 : ℕ) 597
  let Z := Ico (182 : ℕ) 364
  let t := fun p => if p ∈ Z then 2 * p else 364
  let c := fun p => if p ∈ Z then (1 : ℚ) / (2 * (p : ℚ)) else 1 / 728
  have hs : Z ⊆ W := by
    intro p hp
    obtain ⟨a, b⟩ := mem_Ico.mp hp
    exact mem_Ico.mpr (by omega)
  have hW : W.card = 415 := by simp [W, Nat.card_Ico]
  have ht (p : ℕ) (_ : p ∈ W) : 364 ≤ t p := by
    by_cases hp : p ∈ Z
    · have hp' := (mem_Ico.mp hp).1
      simp only [t, ite_eq_left hp]
      omega
    · simp [t, hp]
  have he (p : ℕ) (hp : p ∈ Z) : 2 ∣ t p := by simp [t, hp]
  have hi : Set.InjOn t ↑Z := by
    intro p hp q hq h
    simp only [t, ite_eq_left (show p ∈ Z from hp), ite_eq_left (show q ∈ Z from hq)] at h
    omega
  have hz (p : ℕ) (hp : p ∈ Z) : c p ≤ 1 / (t p : ℚ) := by simp [c, t, hp]
  have hn (p : ℕ) (_ : p ∈ W) (hp : p ∉ Z) : c p ≤ 1 / 728 := by simp [c, hp]
  have heq : (∑ p ∈ W, c p) = (415 : ℚ) / 728 +
      ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) := by
    have hf : W.filter (· ∈ Z) = Z := by
      ext p
      exact mem_filter.trans ⟨And.right, fun hp => ⟨hs hp, hp⟩⟩
    calc
      _ = ∑ p ∈ W, ((1 : ℚ) / 728 +
          if p ∈ Z then 1 / (2 * (p : ℚ)) - 1 / 728 else 0) := by
        refine sum_congr rfl fun p _ => ?_
        by_cases h : p ∈ Z <;> simp [c, h]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, hf, sum_const, nsmul_eq_mul, hW,
          ← mul_div_assoc, mul_one, Nat.cast_ofNat]
  have hm : 667 / 1000 < ∑ p ∈ W, c p := by
    rw [heq]
    linarith only [pairCost_excess_bounds.1]
  have hc := pairCost_card hs ht he hi hz hn hm
  exact ⟨W, Z, t, c, le_antisymm hW.le hc, hs, ht, he, hi, hz, hn, hm⟩

-- The marked set may contain both the cutoff itself and larger orders.
example :
    (∑ p ∈ ({364,726,728,730} : Finset ℕ), 1 / (p : ℚ)) ≤ (4 : ℚ) / 728 +
      ∑ k ∈ Ico (182 : ℕ) 364, ((1 : ℚ) / (2 * (k : ℚ)) - 1 / 728) := by
  let W : Finset ℕ := {364,726,728,730}
  have h := pairCost_sum_le (Z := W) (W := W) (t := id) (c := fun p => 1 / (p : ℚ))
    (Subset.refl W) (by decide) (by decide) (fun _ _ _ _ h => h)
    (fun _ _ => le_rfl) (fun _ hp h => (h hp).elim)
  rw [show W.card = 4 by decide, Nat.cast_ofNat] at h
  exact h
