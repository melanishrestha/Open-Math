module

public import Joint
public import OrderCount

/-!
# A run of failures followed by an equally long run of successes

The successful block makes all the square divisors used to explain
the failures occur at distinct prime bases, including at exponent zero.
-/

@[expose] public section

open Finset Filter
namespace Erdos11

/-- The first r exponents fail, then the next r succeed. -/
def pairedRun (n r : ℕ) : Prop :=
  (∀ j < r, ¬ worksAt n (2^j)) ∧ ∀ j, r ≤ j → j < 2*r → worksAt n (2^j)

theorem paired_run_frequently (r : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ pairedRun n r := by
  apply (binary_pattern_frequently (range (2*r)) (fun i => r ≤ i)).mono
  rintro n ⟨ho,h⟩
  exact ⟨ho, fun i hi he => hi.not_ge ((h i (mem_range.mpr (by omega))).mp he),
    fun j hj hu => (h j (mem_range.mpr hu)).mpr hj⟩

private theorem repeat_forces {n r i j p : ℕ} (hi : i < j) (hj : j < r)
    (ha : 2^i ≡ n [MOD p^2]) (hb : 2^j ≡ n [MOD p^2]) :
    ∃ k : ℕ, r ≤ k ∧ k < 2*r ∧ 2^k ≡ n [MOD p^2] := by
  let d := j-i
  have hd : 0 < d := Nat.sub_pos_of_lt hi
  have hstep (l : ℕ) : 2^(i+d*l) ≡ n [MOD p^2] := by
    induction l with
    | zero => simpa using ha
    | succ l ih =>
      have he := (hb.trans ha.symm).mul_right (2^(d*l))
      rw [← pow_add, ← pow_add] at he
      rw [Nat.mul_succ, show i+(d*l+d) = j + d*l by dsimp [d]; omega]
      exact he.trans ih
  refine ⟨_, ?_, ?_, hstep ((r-i)/d+1)⟩
  · have ht := Nat.mod_add_div (r-i) d
    have hl := Nat.mod_lt (r-i) hd
    rw [Nat.mul_succ]
    omega
  · have ht := Nat.mod_add_div (r-i) d
    have hl : d < r := by dsimp [d]; omega
    rw [Nat.mul_succ]
    omega

/-- A prime square cannot hit two positions below the successful run. -/
theorem run_no_repeat {n r p : ℕ} (hr : pairedRun n r) (hp : p.Prime)
    {i j : Fin r} (hi : 2^i.val ≡ n [MOD p^2]) (hj : 2^j.val ≡ n [MOD p^2]) :
    i = j := by
  have hlt {a b : Fin r} (h : a.val < b.val) (ha : 2^a.val ≡ n [MOD p^2])
      (hb : 2^b.val ≡ n [MOD p^2]) : False := by
    obtain ⟨k,hl,hu,hk⟩ := repeat_forces h b.isLt ha hb
    obtain ⟨s,hs,he⟩ := hr.2 k hl hu
    rw [he, Nat.right_modEq_add_iff, pow_two] at hk
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp hk
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hlt h hi hj).elim
  · exact Fin.ext h
  · exact (hlt h hj hi).elim

private theorem run_witnesses {n r : ℕ} (hr : pairedRun n r) (i : Fin r) :
    ∃ p : ℕ, p.Prime ∧ 2^i.val ≡ n [MOD p^2] := by
  obtain ⟨s,_,he⟩ := hr.2 r le_rfl (by have := i.isLt; omega)
  have hle : 2^i.val ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le).trans
    (he.symm ▸ Nat.le_add_left ..)
  have h : ¬ Squarefree (n - 2^i.val) :=
    fun hs => hr.1 i.val i.isLt ⟨_,hs,(Nat.sub_add_cancel hle).symm⟩
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,hp,(Nat.modEq_iff_dvd' hle).mpr (by rwa [pow_two])⟩

theorem run_distinct_primes {n r : ℕ} (hr : pairedRun n r) :
    ∃ f : Fin r → ℕ, Function.Injective f ∧
      ∀ i : Fin r, (f i).Prime ∧ 2^i.val ≡ n [MOD (f i)^2] := by
  choose f hf using run_witnesses hr
  refine ⟨f, ?_, hf⟩
  intro i j he
  exact run_no_repeat hr (hf i).1 (hf i).2 (he.symm ▸ (hf j).2)

theorem factorial_prime_product (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (P.card+1).factorial ≤ ∏ p ∈ P, p := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : P.Nonempty
    · obtain ⟨m,hm,hmax⟩ := exists_max_image P id h
      have hl : P.card+1 ≤ m := by
        have hs : P ⊆ Icc 2 m := fun p hx => mem_Icc.mpr ⟨(hp p hx).two_le,hmax p hx⟩
        have hb := card_le_card hs
        rw [Nat.card_Icc] at hb
        have := (hp m hm).two_le
        omega
      have hv := ih (P.erase m) (erase_ssubset hm)
        (fun q hq => hp q (mem_erase.mp hq).2)
      have hpos := card_pos.mpr h
      rw [card_erase_of_mem hm, Nat.sub_add_cancel hpos] at hv
      rw [Nat.factorial_succ, ← mul_prod_erase _ (fun p => p) hm]
      exact Nat.mul_le_mul hl hv
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- A progression forcing the first r failures, with even a single
occurrence of the following r successes, needs a large step. -/
theorem run_step {a d r : ℕ} (hd : 0 < d)
    (hf : ∀ t : ℕ, ∀ j < r, ¬ worksAt (a+d*t) (2^j))
    (hs : ∃ t : ℕ, ∀ j, r ≤ j → j < 2*r → worksAt (a+d*t) (2^j)) :
    (r+1).factorial^2 ≤ d := by
  obtain ⟨t,ht⟩ := hs
  have hr : pairedRun (a+d*t) r := ⟨hf t,ht⟩
  have hav : ∀ u : ℕ, Avoids (fun j : Fin r => 2^j.val) (a+d*u) :=
    fun u j k hk he => hf u j.val j.isLt ⟨k,hk,he⟩
  have hw := (avoids_progression_iff _ a hd).mp hav
  choose f hh using hw
  have hhit (j : Fin r) : 2^j.val ≡ a+d*t [MOD (f j)^2] := by
    have he : a+d*t ≡ a [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    exact (hh j).2.2.trans (he.of_dvd (hh j).2.1).symm
  have hinj : Function.Injective f := by
    intro i j he
    exact run_no_repeat hr (hh i).1 (hhit i) (he.symm ▸ hhit j)
  let P := univ.image f
  have hsize : P.card = r := by
    rw [show P = univ.image f from rfl, card_image_of_injOn hinj.injOn,card_univ,Fintype.card_fin]
  have hP (p : ℕ) (hm : p ∈ P) : p.Prime ∧ p^2 ∣ d := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact ⟨(hh j).1,(hh j).2.1⟩
  have hl := factorial_prime_product P (fun p hp => (hP p hp).1)
  rw [hsize] at hl
  have hdiv := prime_sq_product P (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2)
  rw [prod_pow] at hdiv
  exact (Nat.pow_le_pow_left hl 2).trans (Nat.le_of_dvd hd hdiv)

end Erdos11

#print axioms Erdos11.paired_run_frequently
#print axioms Erdos11.run_no_repeat
#print axioms Erdos11.run_distinct_primes
#print axioms Erdos11.factorial_prime_product
#print axioms Erdos11.run_step
