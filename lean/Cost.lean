module

public import Saturation

/-!
# The cost of covering a whole initial interval of exponents

A system covering exponents 1 through L can be converted into a specified
number of distinct odd exceptions in the block from 2^L to 2^(L+1) if
the product of its prime squares is small enough. The first exponent
after a run can be made free in every incomplete system.
-/

@[expose] public section

open Filter
namespace Erdos11

/-- One class per prime covers a run of L consecutive positive exponents. -/
def RunCover (P : Finset ℕ) (c : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ L → ∃ p ∈ P, j ≡ c p [MOD squareOrder p]

/-- A small product forces an entire progression inside one specified block.
The extra factor four prevents success at exponent zero. -/
theorem exceptions_of_run {P : Finset ℕ} {c : ℕ → ℕ} {L r : ℕ}
    (hp : OddPrimes P) (hc : RunCover P c L) (hr : 1 ≤ r)
    (hs : (4 * ∏ p ∈ P, p ^ 2) * r ≤ 2 ^ L) :
    let d := 4 * ∏ p ∈ P, p ^ 2
    ∃ n : ℕ, 2 ^ L < n ∧ 0 < d ∧ ∀ i < r, n + d*i < 2 ^ (L+1) ∧
      Odd (n + d*i) ∧ ¬One (n + d*i) := by
  let f (i : Fin L) := 2 ^ (i.val + 1)
  have hcover : SquareCover f P (fun p => 2 ^ c p) := by
    intro i
    obtain ⟨p,h,he⟩ := hc (i.val+1) (by omega) i.isLt
    exact ⟨p,h,(pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr he⟩
  let d := 4 * ∏ p ∈ P, p ^ 2
  obtain ⟨a,ha,ha4,H⟩ := square_cover_progression hp hcover
  change a < d at ha
  have hd := Nat.zero_lt_of_lt ha
  have hle : d ≤ 2 ^ L := (Nat.le_mul_of_pos_right d hr).trans hs
  let w := (2 ^ L-a) / d + 1
  let n := a+d*w
  have hn : 2 ^ L < n ∧ n ≤ 2 ^ L + d := by
    have hm := Nat.mod_add_div (2^L-a) d
    have hlt := Nat.mod_lt (2^L-a) hd
    unfold n w
    rw [Nat.mul_add, mul_one]
    omega
  refine ⟨n,hn.1,hd,?_⟩
  intro i hi
  have he : n + d*i = a + d*(w+i) := by rw [Nat.mul_add, ← add_assoc]
  obtain ⟨ho,hf⟩ := H (w+i)
  change Odd (a + d*(w+i)) at ho
  change Avoids f (a + d*(w+i)) at hf
  rw [← he] at ho hf
  have hb : n + d*i < 2 ^ (L+1) := by
    have hdi : d*i+d ≤ 2^L := by
      rw [← Nat.mul_succ]
      exact (Nat.mul_le_mul_left d hi).trans hs
    rw [Nat.odd_iff] at ho
    rw [pow_succ]
    omega
  refine ⟨hb,ho,?_⟩
  rintro ⟨k,j,hk,hk'⟩
  cases j with
  | zero =>
    have h4 : 4 ∣ d := dvd_mul_right ..
    have hm : a + d*(w+i) ≡ a [MOD d] :=
      Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    have he4 := (hm.of_dvd h4).trans ha4
    rw [← he, hk', pow_zero] at he4
    exact Nat.squarefree_iff_prime_squarefree.mp hk 2 Nat.prime_two
      (Nat.right_modEq_add_iff.mp he4.symm)
  | succ j =>
    have hj : j+1 < L+1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
        (lt_of_le_of_lt (Nat.le_add_left _ k) (hk' ▸ hb))
    exact hf ⟨j, by omega⟩ k hk hk'

/-- An affirmative answer to Erdős 11 forces every sufficiently long run
to use a product of prime squares greater than one fourth of 2^L. -/
theorem run_cost_of_erdos_11 (h : erdos_11) :
    ∀ᶠ L : ℕ in atTop, ∀ P c, OddPrimes P → RunCover P c L →
      2 ^ L < 4 * ∏ p ∈ P, p ^ 2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro L hL P c hp hc
  by_contra! hs
  obtain ⟨n,hn,_,H⟩ := exceptions_of_run (r := 1) hp hc le_rfl (by simpa)
  have ho := H 0 (by decide)
  rw [mul_zero, add_zero] at ho
  have : L < 2 ^ L := Nat.lt_two_pow_self
  exact ho.2.2 (hN n (by omega) ho.2.1)

/-- Translate all the classes of an incomplete run so that the immediately
following exponent is uncovered. Neither the primes nor the length change. -/
theorem free_after_run {P : Finset ℕ} {c : ℕ → ℕ} {L : ℕ} (hp : OddPrimes P)
    (hc : RunCover P c L) (hn : ¬ExponentCover P c) :
    ∃ b : ℕ → ℕ, RunCover P b L ∧
      ¬∃ p ∈ P, L+1 ≡ b p [MOD squareOrder p] := by
  classical
  let Hit (j : ℕ) := ∃ p ∈ P, j ≡ c p [MOD squareOrder p]
  have hmiss : ∃ j, 1 ≤ j ∧ ¬Hit j := by
    by_contra! h
    exact hn ((exponent_cover_iff_period hp c).mpr fun i hi _ => h i hi)
  let z := Nat.find hmiss
  have hz := Nat.find_spec hmiss
  change 1 ≤ z ∧ ¬Hit z at hz
  have hzL : L+1 ≤ z := by
    by_contra! h
    exact hz.2 (hc z hz.1 (by omega))
  let k := z - (L+1)
  let b (p : ℕ) := c p + squareOrder p*k - k
  have shift (p : ℕ) (h : p ∈ P) (j : ℕ) :
      j ≡ b p [MOD squareOrder p] ↔ k+j ≡ c p [MOD squareOrder p] := by
    have hk := Nat.le_mul_of_pos_left k (squareOrder_pos (hp p h).1 (hp p h).2)
    have hb : k + b p ≡ c p [MOD squareOrder p] := by
      rw [show k + b p = c p + squareOrder p*k by unfold b; omega]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    exact ⟨fun hj => ((Nat.ModEq.refl k).add hj).trans hb,
      fun hj => Nat.ModEq.add_left_cancel (Nat.ModEq.refl k) (hj.trans hb.symm)⟩
  refine ⟨b, ?_, ?_⟩
  · intro j hj hL
    have hh : Hit (k+j) := by
      by_contra h
      have hz' : z ≤ k+j := Nat.find_min' hmiss ⟨by omega, h⟩
      unfold k at hz'
      omega
    obtain ⟨p,h,he⟩ := hh
    exact ⟨p,h,(shift p h j).mpr he⟩
  · rintro ⟨p,h,he⟩
    have hh := (shift p h _).mp he
    rw [show k + (L + 1) = z by unfold k; omega] at hh
    exact hz.2 ⟨p,h,hh⟩

end Erdos11

#print axioms Erdos11.exceptions_of_run
#print axioms Erdos11.run_cost_of_erdos_11
#print axioms Erdos11.free_after_run
