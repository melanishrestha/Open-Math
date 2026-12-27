module

public import DoubleRoot
public import PairField
public import Gap

@[expose] public section

open Finset
namespace Erdos11

/-- Cells ruled out by a specified residue modulo one prime square. -/
noncomputable def pairHits (L p r : ℕ) : Finset (ℕ × ℕ) :=
  {a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ r [MOD p ^ 2]}

/-- First summands of the hits, viewed modulo the prime square. -/
noncomputable def pairValues (L p r : ℕ) : Finset (ZMod (p^2)) :=
  (pairHits L p r).image fun a => (2 : ZMod (p^2)) ^ a.1

variable {L p r : ℕ}

private theorem pairHits_eq {a : ℕ × ℕ} (h : a ∈ pairHits L p r) :
    (2 : ZMod (p^2)) ^ a.1 + 2 ^ a.2 = r := by
  have hh := (mem_filter.mp h).2
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hh
  exact hh

private theorem pow_mod_period (hp : p.Prime) (ho : Odd p) {i j : ℕ} :
    (2 : ZMod (p^2)) ^ i = 2 ^ j ↔ i ≡ j [MOD squareOrder p] := by
  have h := pow_two_modEq_iff hp ho i j
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private theorem index_eq (hp : p.Prime) (ho : Odd p) {i j : ℕ}
    (hx : (2 : ZMod (p^2)) ^ i = 2 ^ j) (hq : i / squareOrder p = j / squareOrder p) :
    i = j := by
  have hm : i % squareOrder p = j % squareOrder p := (pow_mod_period hp ho).mp hx
  have hi := Nat.mod_add_div i (squareOrder p)
  rw [hm, hq] at hi
  exact hi.symm.trans (Nat.mod_add_div _ _)

/-- A hit is determined by its first summand and the two period numbers.
Both coordinates of the exponent grid run from zero to L−1. -/
theorem pairHits_bound (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) (r : ℕ) :
    (pairHits L p r).card * squareOrder p ^ 2 ≤ (pairValues L p r).card * L ^ 2 := by
  let t := squareOrder p
  have ht : 0 < t := squareOrder_pos hp ho
  have hr (a : ℕ) (h : a ∈ range L) : a / t ∈ range (L / t) := by
    rw [mem_range, Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hd]
    exact mem_range.mp h
  have h : (pairHits L p r).card ≤
      (pairValues L p r ×ˢ range (L/t) ×ˢ range (L/t)).card := by
    refine card_le_card_of_injOn
      (fun a => ((2 : ZMod (p^2)) ^ a.1, a.1 / t, a.2 / t)) ?_ ?_
    · intro a ha
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp ha).1
      exact mem_product.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩,
        mem_product.mpr ⟨hr _ hx, hr _ hy⟩⟩
    · intro a ha b hb e
      simp only [Prod.mk.injEq] at e
      have hy : (2 : ZMod (p^2)) ^ a.2 = 2 ^ b.2 := by
        have hs := (pairHits_eq ha).trans (pairHits_eq hb).symm
        rw [e.1] at hs
        exact add_left_cancel hs
      exact Prod.ext (index_eq hp ho e.1 e.2.1) (index_eq hp ho hy e.2.2)
  rw [card_product, card_product, card_range, ← pow_two] at h
  have hu := Nat.mul_le_mul_right (t^2) h
  rw [Nat.mul_assoc, ← mul_pow, Nat.div_mul_cancel hd] at hu
  exact hu

theorem pairValues_le_order (hp : p.Prime) (ho : Odd p) (L r : ℕ) :
    (pairValues L p r).card ≤ squareOrder p := by
  let X := fun i : ℕ => (2 : ZMod (p^2)) ^ i
  have h : pairValues L p r ⊆ (range (squareOrder p)).image X := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨a.1 % squareOrder p,
      mem_range.mpr (Nat.mod_lt _ (squareOrder_pos hp ho)),
      (pow_mod_period hp ho).mpr (Nat.mod_modEq ..)⟩
  exact (card_le_card h).trans (card_image_le.trans (card_range _).le)

theorem pairHits_cost (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) (r : ℕ) :
    ((pairHits L p r).card : ℚ) ≤ (L : ℚ)^2 * (1 / squareOrder p) := by
  have ht := squareOrder_pos hp ho
  have h := (pairHits_bound hp ho hd r).trans
    (Nat.mul_le_mul_right _ (pairValues_le_order hp ho L r))
  rw [pow_two (squareOrder p), ← Nat.mul_assoc, Nat.mul_comm (squareOrder p) (L^2)] at h
  have he := Nat.le_of_mul_le_mul_right h ht
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast ht)]
  exact_mod_cast he

private theorem root_of_pow (p i : ℕ) :
    ((2 : ZMod (p^2)) ^ i) ^ squareOrder p = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, squareOrder, pow_orderOf_eq_one, one_pow]

theorem pairValues_le_half (hw : Wieferich p)
    (hr : ¬ r ≡ 0 [MOD p ^ 2]) (L : ℕ) :
    2 * (pairValues L p r).card ≤ squareOrder p + 1 := by
  by_cases h : (pairHits L p r).Nonempty
  · obtain ⟨a, ha⟩ := h
    have hu := (wieferich_hit_isUnit_or_zero hw (mem_filter.mp ha).2).resolve_right hr
    let : Fact (1 < p^2) := ⟨one_lt_pow₀ hw.1.one_lt (by decide)⟩
    apply shifted_root_bound _ (squareOrder_pos hw.1 hw.2.1)
      (wieferich_squareOrder_succ_ne_zero hw) hu
    · intro x hx y hy hne
      obtain ⟨b, _, rfl⟩ := mem_image.mp hx
      obtain ⟨c, _, rfl⟩ := mem_image.mp hy
      exact wieferich_isUnit_pow_sub_pow hw (fun h => hne ((pow_mod_period hw.1 hw.2.1).mpr h))
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      refine ⟨root_of_pow p b.1, ?_⟩
      rw [← pairHits_eq hb, add_sub_cancel_left]
      exact root_of_pow p b.2
  · simp [pairValues, not_nonempty_iff_eq_empty.mp h]

#print axioms pairHits_bound
#print axioms pairValues_le_order
#print axioms pairHits_cost
#print axioms pairValues_le_half

end Erdos11
