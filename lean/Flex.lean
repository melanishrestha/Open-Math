module

public import OrderCount

/-!
# Erasing the prime 3 from an exponent cover

The two gaps 1 and 3 suffice. They give multipliers 3 and 9, either of
which is a unit at every other odd prime. The target at 3 determines
which multiplier to use.
-/

@[expose] public section

namespace Erdos11
open Finset

/-- The choice between gaps 1 and 3 depends only on the target modulo 9. -/
def oddGap (r : ℕ) : ℕ := if 3 ∣ r ∧ ¬9 ∣ r then 3 else 1

private theorem oddGap_cases (r : ℕ) : oddGap r = 1 ∨ oddGap r = 3 := by
  unfold oddGap
  split <;> simp

private theorem three_avoided (r i : ℕ) :
    ¬(1 + 2 ^ oddGap r) * 2 ^ i ≡ r [MOD 3^2] := by
  unfold oddGap
  split
  · intro h
    rename_i h₃
    exact h₃.2 ((h.dvd_iff (dvd_refl 9)).mp (Nat.dvd_mul_right 9 _))
  · intro h
    rename_i h₃
    apply h₃
    refine ⟨(h.dvd_iff (by decide : 3 ∣ 3^2)).mp (Nat.dvd_mul_right 3 _), ?_⟩
    intro h₉
    have hd : 3 * 3 ∣ 3 * 2 ^ i := (h.dvd_iff (dvd_refl 9)).mpr h₉
    have hf := Nat.prime_three.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd)
    exact (by decide : ¬3 ∣ 2) hf

/-- The obstruction at 3 vanishes along the entire selected diagonal. -/
theorem oddGap_avoids_three (r i : ℕ) :
    ¬2^i + 2^(i + oddGap r) ≡ r [MOD 3^2] := by
  rw [pow_add, mul_comm (2^i), ← one_add_mul]
  exact three_avoided r i

private theorem multiplier_unit (r : ℕ) {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    (p^2).Coprime (1 + 2 ^ oddGap r) := by
  obtain he | he := oddGap_cases r
  · rw [he]
    exact Nat.coprime_pow_primes 2 1 hp Nat.prime_three hne
  · rw [he]
    exact Nat.coprime_pow_primes 2 2 hp Nat.prime_three hne

/-- Convert a family of congruences on one diagonal into a cover after erasing 3.
The shift of all exponents by a fixed natural number is allowed. -/
theorem diagonal_erase_three {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P) (s : ℕ)
    (hc : ∀ i : ℕ, ∃ p ∈ P, 2^(i+s) + 2^(i+s + oddGap (r 3)) ≡ r p [MOD p^2]) :
    ∃ c, ExponentCover (P.erase 3) c := by
  classical
  let f (j : ℕ) := (1 + 2^oddGap (r 3)) * 2^(j+s)
  let c (p : ℕ) := if h : ∃ j : ℕ, f j ≡ r p [MOD p^2] then h.choose else 0
  refine ⟨c, fun j => ?_⟩
  obtain ⟨p, hm, h⟩ := hc j
  have hne : p ≠ 3 := by
    rintro rfl
    exact oddGap_avoids_three (r 3) _ h
  rw [pow_add (2:ℕ) (j+s), mul_comm (2^(j+s)), ← one_add_mul] at h
  have hex : ∃ i : ℕ, f i ≡ r p [MOD p^2] := ⟨j, h⟩
  have hch : f (c p) ≡ r p [MOD p^2] := by
    dsimp only [c]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨p, mem_erase.mpr ⟨hne,hm⟩, ?_⟩
  have hh : 2^(j+s) ≡ 2^(c p+s) [MOD p^2] :=
    Nat.ModEq.cancel_left_of_coprime (multiplier_unit (r 3) (hp p hm).1 hne) (h.trans hch.symm)
  exact Nat.ModEq.add_right_cancel' s ((pow_two_modEq_iff (hp p hm).1 (hp p hm).2 _ _).mp hh)

/-- Any finite two-power cover yields a single-power cover without the prime 3. -/
theorem two_cover_erase_three {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ c, ExponentCover (P.erase 3) c :=
  diagonal_erase_three (r := r) hp 0 (fun i => hc (i, i + oddGap (r 3)))

theorem two_progression_erase_three {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) :
    ∃ P, OddPrimes P ∧ 3 ∉ P ∧ (∀ p ∈ P, p^2 ∣ d) ∧ ∃ c, ExponentCover P c := by
  let P := d.primeFactors.filter (fun p => Odd p ∧ p^2 ∣ d)
  let f (i : ℕ) := 2^(i+1) + 2^(i+1 + oddGap a)
  have hp : OddPrimes P := fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2.1⟩
  have hh := (avoids_progression_iff f a hd).mp (fun t i s hs he =>
    h t ⟨s,i+1,i+1 + oddGap a,hs, by simpa only [f,add_assoc] using he⟩)
  refine ⟨P.erase 3, (fun p hm => hp p (mem_erase.mp hm).2), notMem_erase _ _,
    (fun p hm => (mem_filter.mp (mem_erase.mp hm).2).2.2), ?_⟩
  apply diagonal_erase_three (r := fun _ => a) hp 1
  intro i
  obtain ⟨p,hprime,hdiv,hm⟩ := hh i
  have ho : Odd p := by
    apply hprime.odd_of_ne_two
    rintro rfl
    have hev : 2 ∣ f i := dvd_add (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ha)
      ((hm.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp hev)
  exact ⟨p, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv,
      hd.ne'⟩, ho, hdiv⟩, hm⟩

/-- Adding 3 back to the ordinary-prime sum saves exactly one sixth. -/
theorem gap_without_three {P : Finset ℕ} (hp : OddPrimes P) (hne : 3 ∉ P) (c : ℕ → ℕ) :
    2501 / 3000 - wieferichMass P < gap P c := by
  classical
  let O := P.filter (fun p => ¬ Wieferich p)
  have no : 3 ∉ O := fun h => hne (mem_filter.mp h).1
  have ho : OddPrimes (insert 3 O) := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨Nat.prime_three, by decide⟩
    exact hp _ (mem_filter.mp h).1
  have hw : ∀ p ∈ insert 3 O, ¬ Wieferich p := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · intro h3
      exact (by decide : ¬(2^(3-1) ≡ 1 [MOD 3^2])) h3.2.2
    exact (mem_filter.mp h).2
  have hs : squareOrder 3 = 6 := by
    have eq : orderOf (2 : ZMod (3^2)) ∣ 6 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      decide
    have hm : ∀ i : ℕ, i < 6 → 0 < i → (2 : ZMod (3^2))^i ≠ 1 := by
      intro i hi h0
      have hi' : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases hi' with rfl|rfl|rfl|rfl|rfl <;> decide
    have hpos : 0 < squareOrder 3 := squareOrder_pos Nat.prime_three (by decide)
    apply le_antisymm (Nat.le_of_dvd (by decide) eq)
    exact le_of_not_gt fun ht => hm (squareOrder 3) ht hpos (pow_orderOf_eq_one _)
  have h := ordinary_mass ho hw
  rw [sum_insert no, hs] at h
  rw [show ((6:ℕ) : ℚ) = (6:ℚ) by norm_num] at h
  apply lt_of_lt_of_le _ (missing_weight P c hp)
  unfold wieferichMass
  rw [← sum_filter_add_sum_filter_not P Wieferich]
  dsimp only [O] at h
  linarith

theorem mass_without_three {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hne : 3 ∉ P) (he : ExponentCover P c) :
    2501 / 3000 < wieferichMass P := by
  have h := gap_without_three hp hne c
  rw [gap_eq_zero_of_cover he] at h
  linarith

theorem cover_without_three_further {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hne : 3 ∉ P) (he : ExponentCover P c) :
    ∃ W ⊆ P, 303 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  classical
  let W := P.filter Wieferich
  let T := (W.erase 1093).erase 3511
  have sub : T ⊆ P := fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1
  have hw (p : ℕ) (h : p ∈ T) : Wieferich p ∧ 100000 < p := by
    obtain ⟨h2, h'⟩ := mem_erase.mp h
    obtain ⟨h1, h''⟩ := mem_erase.mp h'
    have hw' : Wieferich p := (mem_filter.mp h'').2
    exact ⟨hw', wieferich_gt hw' h1 h2⟩
  refine ⟨T, sub, ?_, hw⟩
  have h0 := lt_of_lt_of_le (mass_without_three hp hne he) (weight_erase W 1093)
  have h1 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h0
  rw [known_square_orders.2] at h1
  have h2 := count_weight T (fun p h => (hw p h).1)
  by_contra! h
  have hi : (T.card : ℚ) ≤ 302 := by exact_mod_cast (by omega : T.card ≤ 302)
  dsimp only [T] at hi h2
  norm_num at h0 h1 h2
  linarith

/-- The two-gap argument for a finite two-power cover. -/
theorem two_cover_three_hundred_three {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ W ⊆ P, 303 ≤ W.card ∧ ∀ p ∈ W, Wieferich p ∧ 100000 < p := by
  obtain ⟨_,he⟩ := two_cover_erase_three hp hc
  obtain ⟨W,hW,hh⟩ := cover_without_three_further
    (fun p hm => hp p (mem_erase.mp hm).2) (notMem_erase _ _) he
  exact ⟨W, fun _ h => (mem_erase.mp (hW h)).2, hh⟩

/-- This is a bound on the step of an entire progression, not on isolated inputs. -/
theorem two_step_three_thousand {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) :
    10^3030 < d := by
  obtain ⟨P, hp, hne, hdiv, c, he⟩ := two_progression_erase_three hd ha h
  obtain ⟨W, sub, hw, hb⟩ := cover_without_three_further hp hne he
  have hp' : ∀ p ∈ W, p.Prime := fun p ph => (hp p (sub ph)).1
  have hd' : ∀ p ∈ W, p^2 ∣ d := fun p ph => hdiv p (sub ph)
  calc
    _ < ((100001:ℕ)^2)^303 := by decide +kernel
    _ ≤ ((100001:ℕ)^2)^W.card := Nat.pow_le_pow_right (by decide) hw
    _ = ∏ _p ∈ W, (100001:ℕ)^2 := (prod_const _).symm
    _ ≤ ∏ p ∈ W, p^2 := by
      apply prod_le_prod
      intro p ph
      exact Nat.pow_le_pow_left (hb _ ph).2 _
    _ ≤ d := Nat.le_of_dvd hd (prime_sq_product W hp' hd')

#print axioms gap_without_three
#print axioms mass_without_three
#print axioms cover_without_three_further
#print axioms two_cover_three_hundred_three
#print axioms two_step_three_thousand

#print axioms oddGap_avoids_three
#print axioms diagonal_erase_three
#print axioms two_cover_erase_three
#print axioms two_progression_erase_three

end Erdos11
