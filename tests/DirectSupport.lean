import Support
open Finset Erdos11
namespace ReviewerSupport
theorem direct {P : Finset ℕ} {r : ℕ → ℕ} {k B : ℕ} (hb : gapThreshold B)
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hc : ∀ e : Fin (k+1) → ℕ, ∃ p ∈ P, (∑ i, 2^e i) ≡ r p [MOD p^2])
    (hn : ∀ p ∈ P, ¬ ∀ e : Fin (k+1) → ℕ, ∃ q ∈ P.erase p, (∑ i, 2^e i) ≡ r q [MOD q^2]) :
    ∀ p ∈ P, p^2 < 2^B ∧ p < 2^B := by
  intro p hm
  have ho := squareOrder_pos (hp p hm).1 (hp p hm).2
  have hle := max_order_of_threshold (k := k) (r := r) hb hp ⟨hc,hn⟩ p hm
  have hh : 1 < 2 ^ squareOrder p := Nat.one_lt_pow ho.ne' (by decide)
  have hpow := (pow_two_modEq_iff (hp p hm).1 (hp p hm).2 (squareOrder p) 0).mpr
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  rw [pow_zero] at hpow
  have hd : p^2 ∣ 2^squareOrder p - 1 := (Nat.modEq_iff_dvd' hh.le).mp hpow.symm
  have hp2 : p ≤ p^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right p (hp p hm).1.pos
  have hsize := Nat.le_of_dvd (by omega : 0 < 2^squareOrder p - 1) hd
  have hend := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  omega

#print axioms direct
end ReviewerSupport
