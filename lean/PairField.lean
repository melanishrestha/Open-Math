module

public import Saturation
import Mathlib.Algebra.CharP.Lemmas

/-!
# Sums and differences of powers of two at a Wieferich prime

The powers of two modulo p² are fixed by raising to the p-th power. This also
holds for their negatives, so reduction modulo p identifies no distinct elements
of this signed set.
-/

@[expose] public section

namespace Erdos11

variable {p i j r : ℕ}

private theorem wieferich_pow_fixed (hw : Wieferich p) (i : ℕ) :
    ((2 : ZMod (p ^ 2)) ^ i) ^ p = 2 ^ i := by
  have he := hw.2.2
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at he
  have h : (2 : ZMod (p ^ 2)) ^ p = 2 := by
    calc
      _ = (2 : ZMod (p ^ 2)) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hw.1.one_lt.le]
      _ = 2 := by rw [pow_succ (2 : ZMod (p ^ 2)), he, one_mul]
  rw [← pow_mul, pow_mul', h]

/-- Two fixed points of the p-th power map modulo p² are equal whenever
their difference is a nonunit. -/
private theorem fixed_eq_of_nonunit_sub (hp : p.Prime) {x y : ZMod (p ^ 2)}
    (hx : x ^ p = x) (hy : y ^ p = y) (h : ¬ IsUnit (x - y)) : x = y := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hd : (p : ZMod (p ^ 2)) ∣ x - y := by
    obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective (x - y)
    rw [← ha, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide), not_not] at h
    rw [← ha]
    exact Nat.cast_dvd_cast h
  have h₁ := (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow (x - y) hp.two_le)
  have h₂ : (p : ZMod (p ^ 2)) ^ 2 ∣ p * (x - y) := by
    rw [sq (p : ZMod (p ^ 2))]
    exact mul_dvd_mul_left _ hd
  have he := hp.dvd_add_pow_sub_pow_of_dvd (x - y) y h₁ h₂
  rwa [sub_add_cancel, hx, hy, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff,
    sub_eq_zero] at he

/-- The order at a Wieferich prime is unchanged upon lifting to its square. -/
theorem wieferich_prime_order_eq (hw : Wieferich p) :
    orderOf (2 : ZMod p) = squareOrder p := by
  let : Fact (1 < p) := ⟨hw.1.one_lt⟩
  let f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  apply Nat.dvd_antisymm
  · have hd : orderOf (f 2) ∣ squareOrder p := orderOf_map_dvd f.toMonoidHom 2
    rwa [map_ofNat] at hd
  · apply orderOf_dvd_of_pow_eq_one
    apply fixed_eq_of_nonunit_sub hw.1 (wieferich_pow_fixed hw _) (one_pow _)
    intro hu
    have hn := (hu.map f).ne_zero
    rw [map_sub, map_pow, map_ofNat, pow_orderOf_eq_one, map_one, sub_self] at hn
    exact hn rfl

/-- Distinct exponent classes give powers whose difference is a unit modulo p². -/
theorem wieferich_isUnit_pow_sub_pow (hw : Wieferich p)
    (hne : ¬ i ≡ j [MOD squareOrder p]) :
    IsUnit ((2 : ZMod (p ^ 2)) ^ i - 2 ^ j) := by
  by_contra h
  apply hne
  apply (pow_two_modEq_iff hw.1 hw.2.1 i j).mp
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact fixed_eq_of_nonunit_sub hw.1 (wieferich_pow_fixed hw i) (wieferich_pow_fixed hw j) h

/-- A sum of two powers cannot hit a nonzero nonunit modulo p². -/
theorem wieferich_hit_isUnit_or_zero (hw : Wieferich p)
    (hit : 2 ^ i + 2 ^ j ≡ r [MOD p ^ 2]) :
    IsUnit (r : ZMod (p ^ 2)) ∨ r ≡ 0 [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hit
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, ← hit, or_iff_not_imp_left,
    add_eq_zero_iff_eq_neg]
  intro h
  apply fixed_eq_of_nonunit_sub hw.1 (wieferich_pow_fixed hw i)
  · rw [hw.2.1.neg_pow, wieferich_pow_fixed hw j]
  · rwa [sub_neg_eq_add]

theorem wieferich_squareOrder_le (hw : Wieferich p) : squareOrder p ≤ p - 1 := by
  rw [← wieferich_prime_order_eq hw]
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hw.1.one_lt) (prime_order_dvd hw.1 hw.2.1)

/-- Even when the order is p − 1, its successor survives modulo p². -/
theorem wieferich_squareOrder_succ_ne_zero (hw : Wieferich p) :
    ((squareOrder p + 1 : ℕ) : ZMod (p ^ 2)) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  apply Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _)
  have hle := Nat.succ_le_succ (wieferich_squareOrder_le hw)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hw.1.pos] at hle
  rw [sq]
  have hlt := Nat.mul_lt_mul_of_pos_left hw.1.one_lt hw.1.pos
  rw [mul_one] at hlt
  exact lt_of_le_of_lt hle hlt

#print axioms wieferich_prime_order_eq
#print axioms wieferich_isUnit_pow_sub_pow
#print axioms wieferich_hit_isUnit_or_zero
#print axioms wieferich_squareOrder_le
#print axioms wieferich_squareOrder_succ_ne_zero

end Erdos11
