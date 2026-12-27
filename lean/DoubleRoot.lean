module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

open Polynomial Finset
namespace Erdos11

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
private theorem square_factor_of_derivative {f : R[X]} {x : R}
    (hx : f.eval x = 0) (hd : (derivative f).eval x = 0) :
    (X - C x) ^ 2 ∣ f := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hx)
  have hg : g.eval x = 0 := by
    simpa [derivative_mul] using hd
  rw [pow_two]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr (IsRoot.def.mpr hg))

/-- A double-root bound over a ring. Pairwise unit differences make
the linear factors comaximal even when the coefficient ring has zero divisors. -/
theorem double_root_bound (S : Finset R) (f : R[X]) (hf : f ≠ 0)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsUnit (x - y))
    (hr : ∀ x ∈ S, f.eval x = 0 ∧ (derivative f).eval x = 0) :
    2 * S.card ≤ f.natDegree := by
  have hm : ∀ x ∈ S, ((X - C x) ^ 2).Monic :=
    fun x _ => (monic_X_sub_C x).pow 2
  have hd : ∏ x ∈ S, (X - C x) ^ 2 ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro x hx y hy hxy
      exact (isCoprime_X_sub_C_of_isUnit_sub (hu x hx y hy hxy)).pow
    · intro x hx
      exact square_factor_of_derivative (hr x hx).1 (hr x hx).2
  have h := (monic_prod_of_monic S _ hm).natDegree_le_of_dvd hf hd
  rw [natDegree_prod_of_monic S _ hm] at h
  simpa [(monic_X_sub_C _).natDegree_pow, Nat.mul_comm] using h

/-- Bound the intersection of the t-th roots of unity with their reflection x ↦ r − x.
The coefficient t+1 need only be nonzero, allowing reduction modulo a prime square. -/
theorem shifted_root_bound (S : Finset R) {t : ℕ} (ht : 0 < t)
    (ht' : ((t+1 : ℕ) : R) ≠ 0) {r : R} (hr : IsUnit r)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsUnit (x - y))
    (hs : ∀ x ∈ S, x^t = 1 ∧ (r - x)^t = 1) :
    2 * S.card ≤ t + 1 := by
  let f := X^(t+1) + (C r - X)^(t+1) - C r
  have hd (x : R) :
      (derivative f).eval x = ((t+1 : ℕ) : R) * x^t - ((t+1 : ℕ) : R) * (r - x)^t := by
    simp [f, derivative_pow, sub_eq_add_neg]
  have hf : f ≠ 0 := by
    intro hz
    have h := hd 0
    rw [hz, map_zero, eval_zero, zero_pow ht.ne', mul_zero, sub_zero, zero_sub,
      eq_comm, neg_eq_zero] at h
    exact ht' ((hr.pow t).mul_left_eq_zero.mp h)
  have hdeg : f.natDegree ≤ t + 1 := by
    have h₁ : (C r - X).natDegree ≤ 1 := by
      simpa using natDegree_sub_le (C r) X
    have h₂ : ((C r - X) ^ (t + 1)).natDegree ≤ t + 1 :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (t+1) h₁)
    have h₃ : ((X : R[X])^(t+1)).natDegree ≤ t+1 := by simp
    simpa [f] using natDegree_sub_le_of_le (natDegree_add_le_of_le h₃ h₂)
      (le_of_eq (natDegree_C r))
  apply le_trans _ hdeg
  apply double_root_bound S f hf hu
  intro x hx
  obtain ⟨ha, hb⟩ := hs x hx
  constructor
  · simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, pow_succ, ha, hb, one_mul]
    rw [add_sub_cancel, sub_self]
  · rw [hd, ha, hb, sub_self]

#print axioms double_root_bound
#print axioms shifted_root_bound

end Erdos11
