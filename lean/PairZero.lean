module

public import Gap

/-!
# Zero sums of two powers modulo odd prime squares

The exponent difference is half the order modulo the order. Over a square of
complete periods this gives a sharp count, with no solutions for odd order.
-/

@[expose] public section

open Finset
namespace Erdos11

private theorem half_period_of_double {t i j : ℕ} (ht : 0 < t)
    (h : 2 * i ≡ 2 * j [MOD t]) (hne : ¬ i ≡ j [MOD t]) :
    ∃ k, t = 2 * k ∧ i ≡ j + k [MOD 2 * k] := by
  let k := (i + t - j % t) % t
  have hk : i ≡ j + k [MOD t] := by
    have e := (Nat.mod_modEq j t).symm.add (Nat.mod_modEq (i + t - j % t) t)
    have hj := Nat.mod_lt j ht
    rw [Nat.add_sub_of_le (by omega : j % t ≤ i + t)] at e
    exact Nat.add_modulus_modEq_iff.mp e.symm
  have hd : t ∣ 2 * k := by
    have e := (hk.mul_left 2).symm.trans h
    rw [Nat.mul_add] at e
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_left_cancel' (2 * j) (by rwa [Nat.add_zero])
  have hn : k ≠ 0 := fun e => hne (by simpa only [e, Nat.add_zero] using hk)
  have hl : k < t := Nat.mod_lt _ ht
  have he : 2 * k = t := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
  exact ⟨k, he.symm, by rwa [he]⟩

/-- A zero sum forces an even order and the half-period offset. -/
theorem pair_zero_half_period {p i j : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : 2 ^ i + 2 ^ j ≡ 0 [MOD p ^ 2]) :
    ∃ k, squareOrder p = 2 * k ∧ i ≡ j + k [MOD 2 * k] := by
  apply half_period_of_double (squareOrder_pos hp ho)
  · apply (pow_two_modEq_iff hp ho _ _).mp
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_zero] at h
    rw [mul_comm 2 i, mul_comm 2 j, pow_mul, pow_mul,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow (2 ^ i), Nat.cast_pow (2 ^ j),
      eq_neg_of_add_eq_zero_left h, neg_sq]
  · intro he
    have e := (((pow_two_modEq_iff hp ho i j).mpr he).symm.add_right (2 ^ j)).trans h
    rw [← mul_two, ← pow_succ] at e
    have hd : p ∣ 2 ^ (j + 1) :=
      (dvd_pow_self p (by decide : 2 ≠ 0)).trans (Nat.modEq_zero_iff_dvd.mp e)
    exact hp.coprime_iff_not_dvd.mp ho.coprime_two_right (hp.dvd_of_dvd_pow hd)

private theorem pow_half_period {p k : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : squareOrder p = 2 * k) : 2 ^ k + 1 ≡ 0 [MOD p ^ 2] := by
  have hk : 0 < k := by
    have := squareOrder_pos hp ho
    omega
  have hs : (2 ^ k) ^ 2 ≡ 1 ^ 2 [MOD p ^ 2] := by
    rw [← pow_mul, mul_comm k, ← ht, one_pow]
    simpa only [pow_zero] using
      (pow_two_modEq_iff hp ho (squareOrder p) 0).mpr Nat.modulus_modEq_zero
  -- The factors differ by two. The minus factor cannot carry the full square,
  -- since that would give a smaller positive period.
  have hd := hs.symm.dvd'
  rw [Nat.sq_sub_sq] at hd
  have ha : 1 ≤ 2 ^ k := Nat.two_pow_pos _
  have hplus : p ∣ 2 ^ k + 1 := by
    by_contra hn
    have hm := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left hd
    have he : 2 ^ k ≡ 2 ^ 0 [MOD p ^ 2] := by
      rw [pow_zero]
      exact ((Nat.modEq_iff_dvd' ha).mpr hm).symm
    have he' : squareOrder p ∣ k :=
      Nat.modEq_zero_iff_dvd.mp ((pow_two_modEq_iff hp ho k 0).mp he)
    exact Nat.not_dvd_of_pos_of_lt hk (by omega) he'
  have hminus : ¬ p ∣ 2 ^ k - 1 := by
    intro hm
    have e := Nat.dvd_sub hplus hm
    rw [show 2 ^ k + 1 - (2 ^ k - 1) = 2 by omega] at e
    exact hp.coprime_iff_not_dvd.mp ho.coprime_two_right e
  exact Nat.modEq_zero_iff_dvd.mpr
    (((hp.coprime_iff_not_dvd.mpr hminus).pow_left 2).dvd_of_dvd_mul_right hd)

/-- For odd primes the half-period condition is also sufficient. -/
theorem pair_zero_iff_half_period {p i j : ℕ} (hp : p.Prime) (ho : Odd p) :
    2 ^ i + 2 ^ j ≡ 0 [MOD p ^ 2] ↔
      ∃ k, squareOrder p = 2 * k ∧ i ≡ j + k [MOD 2 * k] := by
  refine ⟨pair_zero_half_period hp ho, ?_⟩
  rintro ⟨k, ht, he⟩
  rw [← ht] at he
  apply (((pow_two_modEq_iff hp ho i (j + k)).mpr he).add_right (2 ^ j)).trans
  simpa only [pow_add, mul_add, mul_one, mul_zero] using
    (pow_half_period hp ho ht).mul_left (2 ^ j)

/-- The first coordinate occupies one prescribed residue for each second
coordinate. A square of complete periods has exactly the expected count. -/
theorem pair_residue_card {m L : ℕ} (hd : m ∣ L) (r : ℕ → ℕ) :
    #{a ∈ range L ×ˢ range L | a.1 ≡ r a.2 [MOD m]} * m = L ^ 2 := by
  by_cases hm : m = 0
  · subst m
    simp [zero_dvd_iff.mp hd]
  have ht := Nat.pos_of_ne_zero hm
  have hcard : #{a ∈ range L ×ˢ range L | a.1 ≡ r a.2 [MOD m]} =
      #(range L ×ˢ range (L / m)) := by
    refine card_bij (fun a _ => (a.2, a.1 / m)) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha₁, ha₂⟩ := mem_product.mp (mem_filter.mp ha).1
      refine mem_product.mpr ⟨ha₂, mem_range.mpr ?_⟩
      rw [Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hd]
      exact mem_range.mp ha₁
    · rintro ⟨i, j⟩ hi ⟨u, v⟩ hu he
      obtain ⟨rfl, hq⟩ := Prod.mk.inj he
      have hr : i % m = u % m :=
        (mem_filter.mp hi).2.trans (mem_filter.mp hu).2.symm
      have e := Nat.mod_add_div i m
      change i / m = u / m at hq
      rw [hq, hr] at e
      exact Prod.ext (e.symm.trans (Nat.mod_add_div u m)) rfl
    · rintro ⟨j, q⟩ h
      obtain ⟨hj, hq⟩ := mem_product.mp h
      let i := r j % m + m * q
      have hi : i / m = q := by
        unfold i
        rw [Nat.add_mul_div_left _ _ ht,
          Nat.div_eq_of_lt (Nat.mod_lt _ ht), zero_add]
      refine ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, hj⟩,
        Nat.add_modulus_mul_modEq_iff.mpr (Nat.mod_modEq _ _)⟩, Prod.ext rfl hi⟩
      have hl : i / m < L / m := hi.symm ▸ mem_range.mp hq
      rwa [Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hd] at hl
  rw [hcard, card_product, card_range, card_range, mul_assoc, Nat.div_mul_cancel hd, pow_two]

/-- The half-period offset occupies exactly one class in every row. -/
theorem pair_half_period_card {k L : ℕ} (hd : 2 * k ∣ L) :
    #{a ∈ range L ×ˢ range L | a.1 ≡ a.2 + k [MOD 2 * k]} * (2 * k) = L ^ 2 :=
  pair_residue_card hd (fun j => j + k)

/-- Ordered pairs with zero sum, counted over any number of full periods. -/
theorem pair_zero_card {p L : ℕ} (hp : p.Prime) (ho : Odd p) (hd : squareOrder p ∣ L) :
    #{a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} * squareOrder p =
      if 2 ∣ squareOrder p then L ^ 2 else 0 := by
  by_cases he : 2 ∣ squareOrder p
  · rw [ite_eq_left he]
    obtain ⟨k, hk⟩ := he
    have hs : {a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} =
        {a ∈ range L ×ˢ range L | a.1 ≡ a.2 + k [MOD 2 * k]} := by
      apply filter_congr
      intro a _
      rw [pair_zero_iff_half_period hp ho]
      refine ⟨?_, fun h => ⟨k, hk, h⟩⟩
      rintro ⟨u, hu, h⟩
      rwa [show u = k by omega] at h
    rw [hs, hk]
    exact pair_half_period_card (hk ▸ hd)
  · rw [ite_eq_right he]
    have hs : {a ∈ range L ×ˢ range L | 2 ^ a.1 + 2 ^ a.2 ≡ 0 [MOD p ^ 2]} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨k, hk, _⟩ := pair_zero_half_period hp ho (mem_filter.mp ha).2
      exact he ⟨k, hk⟩
    rw [hs, card_empty, zero_mul]

#print axioms pair_zero_half_period
#print axioms pair_zero_iff_half_period
#print axioms pair_residue_card
#print axioms pair_half_period_card
#print axioms pair_zero_card

end Erdos11
