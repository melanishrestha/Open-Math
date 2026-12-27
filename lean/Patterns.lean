module

public import Ordinary

/-!
# Simultaneous squarefree successes and prescribed failures

At odd inputs, two finite disjoint sets of shifts can be prescribed to succeed
and fail, respectively, exactly when the successes have no local obstruction
among the odd numbers. In a suitable progression at least half its indices
suffice in every long enough prefix of the stated lengths.
-/

@[expose] public section

open Finset Filter

namespace Erdos11

/-- A positive squarefree remainder at shift s. -/
def worksAt (n s : ℕ) : Prop := ∃ k : ℕ, Squarefree k ∧ n = k + s

/-- The residues at different primes may be chosen separately. -/
def localShifts (A : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, Odd r ∧ ∀ s ∈ A, ¬ r ≡ s [MOD p^2]

/-- A finite pattern of required and excluded shifts at an odd input. -/
def shiftPattern (A B : Finset ℕ) (n : ℕ) : Prop :=
  Odd n ∧ (∀ s ∈ A, worksAt n s) ∧ (∀ s ∈ B, ¬ worksAt n s)

private theorem one_square_hits (a d s p H : ℕ) (hc : p.Coprime d) :
    ((range H).filter (fun i => a + d*i ≡ s [MOD p^2])).card ≤ H / p^2 + 1 := by
  let A := (range H).filter (fun i => a + d*i ≡ s [MOD p^2])
  have h : A.card ≤ (range (H / p^2 + 1)).card := by
    refine card_le_card_of_injOn (fun i => i / p^2) ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj he
      have hmod := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hrem : i % p^2 = j % p^2 :=
        Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2)
          (Nat.ModEq.add_left_cancel' _ hmod)
      have hd := Nat.mod_add_div i (p^2)
      change i / p^2 = j / p^2 at he
      rw [hrem, he, Nat.mod_add_div] at hd
      exact hd.symm
  rwa [card_range] at h

theorem one_shift_hits (a d s Y C : ℕ) (hy : 0 < Y) (Q : Finset ℕ)
    (hq : Q.card ≤ C) (hp : ∀ p ∈ Q, Y < p ∧ p.Coprime d) :
    (Q.biUnion fun p => (range (Y*C)).filter
      (fun i => a + d*i ≡ s [MOD p^2])).card ≤ 2*C := by
  refine card_biUnion_le.trans ?_
  have h : (∑ p ∈ Q, ((range (Y*C)).filter
      (fun i => a + d*i ≡ s [MOD p^2])).card) ≤ ∑ p ∈ Q, (Y*C/p^2 + 1) :=
    sum_le_sum fun p hm => one_square_hits a d s p (Y*C) (hp p hm).2
  refine h.trans ?_
  have hr := reciprocal_squares Q Y hy (fun p hm => (hp p hm).1)
  have hy' : (0 : ℚ) < Y := by exact_mod_cast hy
  have h1 : (∑ p ∈ Q, (((Y*C/p^2 : ℕ) : ℚ) + 1)) ≤ 2 * (C : ℚ) := by
    calc
      _ ≤ ∑ p ∈ Q, ((Y : ℚ) * C * (1 / (p : ℚ)^2) + 1) := by
        apply sum_le_sum
        intro p hm
        have hpos : (0 : ℚ) < p := hy'.trans (by exact_mod_cast (hp p hm).1)
        have hd : ((Y*C/p^2 : ℕ) : ℚ) * (p : ℚ)^2 ≤ (Y : ℚ) * C := by
          exact_mod_cast Nat.div_mul_le_self (Y*C) (p^2)
        rw [← mul_div_assoc, mul_one]
        exact add_le_add_left ((le_div_iff₀ (by positivity)).mpr hd) _
      _ = (Y : ℚ) * C * (∑ p ∈ Q, 1 / (p : ℚ)^2) + Q.card := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (Y : ℚ) * C * (1 / (Y : ℚ)) + C := by
        exact add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) (by exact_mod_cast hq)
      _ = 2 * (C : ℚ) := by field_simp; ring
  exact_mod_cast h1


private theorem choose_local {A B : Finset ℕ} (h : Disjoint A B) (ha : localShifts A)
    (Y : ℕ) (hy : 2 ≤ Y) :
    ∃ (P : Finset ℕ) (r : ℕ → ℕ),
      (∀ p ∈ P, Nat.Prime p) ∧ (∀ p : ℕ, p.Prime → p ≤ Y → p ∈ P) ∧ Odd (r 2) ∧
      (∀ p ∈ P, ∀ s ∈ A, ¬ r p ≡ s [MOD p^2]) ∧
      ∀ s ∈ B, ∃ p ∈ P, r p = s := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    let r (p : ℕ) := if hp : p.Prime then (ha p hp).choose else 1
    have hr (p : ℕ) (hp : p.Prime) : Odd (r p) ∧ ∀ s ∈ A, ¬ r p ≡ s [MOD p^2] := by
      simpa only [r, dite_eq_left hp] using (ha p hp).choose_spec
    exact ⟨(range (Y+1)).filter Nat.Prime, r, fun _ hm => (mem_filter.mp hm).2,
      fun _ hp hl => mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,
      (hr 2 Nat.prime_two).1, fun _ hm => (hr _ (mem_filter.mp hm).2).2, by simp⟩
  | insert s B _ ih =>
    obtain ⟨hne, hdis⟩ := disjoint_insert_right.mp h
    obtain ⟨P, r, hp, hq, ho, hs, hb⟩ := ih hdis
    obtain ⟨p, hl, hpr⟩ := Nat.exists_infinite_primes (P.sup id + A.sup id + s + Y + 1)
    have hdiff (q : ℕ) (hq' : q ∈ P) : q ≠ p := by
      have hu : q ≤ P.sup id := le_sup (f := id) hq'
      omega
    let f (q : ℕ) := if q = p then s else r q
    have hf (q : ℕ) (hm : q ∈ P) : f q = r q := ite_eq_right (hdiff q hm)
    refine ⟨insert p P, f, ?_, fun q h1 h2 => mem_insert_of_mem (hq q h1 h2),
      by rwa [hf _ (hq 2 Nat.prime_two hy)], ?_, ?_⟩
    · intro q hm
      rcases mem_insert.mp hm with rfl | hm
      · exact hpr
      · exact hp q hm
    · intro q hm t ht
      rcases mem_insert.mp hm with he | hm
      · subst q
        have hu : t ≤ A.sup id := le_sup (f := id) ht
        have hj := Nat.le_self_pow (by decide : 2 ≠ 0) p
        have hfp : f p = s := ite_eq_left rfl
        rw [hfp]
        intro he
        exact hne ((he.eq_of_lt_of_lt (by omega) (by omega)).symm ▸ ht)
      · rw [hf q hm]
        exact hs q hm t ht
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨p, mem_insert_self .., ite_eq_left rfl⟩
      · obtain ⟨q, hm, he⟩ := hb t ht
        exact ⟨q, mem_insert_of_mem hm, (hf q hm).trans he⟩

private theorem exclude_mod {n s p : ℕ} (hp : p.Prime)
    (he : n ≡ s [MOD p^2]) : ¬ worksAt n s := by
  rintro ⟨k, hk, rfl⟩
  exact Nat.squarefree_iff_prime_squarefree.mp hk p hp
    (by rw [← pow_two]; exact Nat.add_modEq_right_iff.mp he)

private theorem pattern_modulus {A B : Finset ℕ} (h : Disjoint A B) (ha : localShifts A)
    (Y : ℕ) (hy : 2 ≤ Y) (N : ℕ) :
    ∃ a d : ℕ, N < a ∧ 0 < d ∧ (∀ s ∈ A, s < a) ∧
      ∀ i : ℕ, Odd (a+d*i) ∧ (∀ s ∈ B, ¬ worksAt (a+d*i) s) ∧
        ∀ p : ℕ, p.Prime → ∀ s ∈ A, a+d*i ≡ s [MOD p^2] → Y < p ∧ p.Coprime d := by
  obtain ⟨P,r,hp,hq,ho,hs,hb⟩ := choose_local h ha Y hy
  let d := ∏ p ∈ P, p ^ 2
  have hn (p : ℕ) (hm : p ∈ P) : p ^ 2 ≠ 0 := pow_ne_zero _ (hp p hm).ne_zero
  have hc : Set.Pairwise (P : Set ℕ) (fun p q => (p ^ 2).Coprime (q ^ 2)) :=
    fun p h1 q h2 ne => Nat.coprime_pow_primes 2 2 (hp p h1) (hp q h2) ne
  let x := Nat.chineseRemainderOfFinset r (fun p => p ^ 2) P hn hc
  let a := x.val + d*(N+A.sup id+1)
  have hd : 0 < d := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr hn)
  have hl : N+A.sup id+1 ≤ a :=
    (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left ..)
  refine ⟨a, d, by omega, hd, ?_, ?_⟩
  · intro s hmem
    have ht : s ≤ A.sup id := le_sup (f := id) hmem
    omega
  intro i
  have hr (p : ℕ) (hm : p ∈ P) : a+d*i ≡ r p [MOD p^2] := by
    have he : a+d*i ≡ x.val [MOD d] :=
      Nat.add_modulus_mul_modEq_iff.mpr (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _))
    exact (he.of_dvd (dvd_prod_of_mem (fun q => q^2) hm)).trans (x.prop p hm)
  refine ⟨?_, ?_, ?_⟩
  · have he : a+d*i ≡ r 2 [MOD 2] :=
      (hr 2 (hq 2 Nat.prime_two hy)).of_dvd (by decide)
    exact Nat.odd_iff.mpr (Eq.trans he (Nat.odd_iff.mp ho))
  · intro s hm
    obtain ⟨p, hm', he⟩ := hb s hm
    exact exclude_mod (hp p hm') (he ▸ hr p hm')
  · intro p hpr s hm he
    have hnp : p ∉ P := fun hx => hs p hx s hm ((hr p hx).symm.trans he)
    refine ⟨lt_of_not_ge (fun hx => hnp (hq p hpr hx)), Nat.Coprime.prod_right ?_⟩
    intro q hq'
    exact ((Nat.coprime_primes hpr (hp q hq')).mpr (fun h' => hnp (h' ▸ hq'))).pow_right 2


/-- At least half the indices in each sufficiently long prefix of length Y*C
of a suitable progression realize the specified pattern. -/
theorem pattern_many {A B : Finset ℕ} (h : Disjoint A B) (ha : localShifts A)
    (N : ℕ) :
    let Y := 4 * A.card + 2
    ∃ a d : ℕ, N < a ∧ 0 < d ∧ ∀ C : ℕ, a + d*Y < C →
      ∃ I : Finset ℕ, I ⊆ range (Y*C) ∧ Y*C ≤ 2*I.card ∧
        ∀ i ∈ I, shiftPattern A B (a+d*i) := by
  let Y := 4 * A.card + 2
  have hy : 2 ≤ Y := by dsimp [Y]; omega
  obtain ⟨a,d,hN,hd,ht,hr⟩ := pattern_modulus h ha Y hy N
  refine ⟨a, d, hN, hd, ?_⟩
  intro C hC
  change a + d*Y < C at hC
  have hpos : 0 < C := by omega
  let Q := (range C).filter fun p => Y < p ∧ Nat.Coprime p d
  let F (s p : ℕ) := (range (Y*C)).filter fun i => a + d*i ≡ s [MOD p^2]
  let bad := A.biUnion fun s => Q.biUnion (F s)
  have hsub : bad ⊆ range (Y*C) := by
    intro i hi
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hi
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hs
    exact (mem_filter.mp hp).1
  have hbound : bad.card ≤ A.card * (2*C) := by
    have hq : Q.card ≤ C := (card_filter_le ..).trans_eq (card_range C)
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ A, 2*C :=
        sum_le_sum fun s _ => one_shift_hits a d s Y C (by omega) Q hq
          (fun _ hm => (mem_filter.mp hm).2)
      _ = _ := by rw [sum_const, smul_eq_mul]
  refine ⟨range (Y*C) \ bad, sdiff_subset, ?_, ?_⟩
  · have he := card_sdiff_add_card_eq_card hsub
    rw [card_range] at he
    change Y*C ≤ 2*(range (Y*C) \ bad).card
    have hb : 2*bad.card ≤ Y*C := by
      calc
        _ ≤ 2 * (A.card * (2*C)) := Nat.mul_le_mul_left _ hbound
        _ = 4 * A.card * C := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    omega
  intro i hi
  obtain ⟨hir, hn⟩ := mem_sdiff.mp hi
  obtain ⟨ho,hb,hgood⟩ := hr i
  refine ⟨ho, ?_, hb⟩
  intro s hm
  have hs : s < a + d*i := (ht s hm).trans_le (Nat.le_add_right ..)
  refine ⟨a+d*i-s, Nat.squarefree_iff_prime_squarefree.mpr ?_, (Nat.sub_add_cancel hs.le).symm⟩
  intro p hp hdv
  rw [← pow_two] at hdv
  have he := ((Nat.modEq_iff_dvd' hs.le).mpr hdv).symm
  have hlt : p < C := by
    have h1 : p^2 < C^2 := by
      calc
        _ ≤ a + d*i - s := Nat.le_of_dvd (Nat.sub_pos_of_lt hs) hdv
        _ ≤ a + d*i := Nat.sub_le ..
        _ ≤ a*C + d*(Y*C) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ hpos)
            (Nat.mul_le_mul_left _ (mem_range.mp hir).le)
        _ = (a+d*Y)*C := by ring
        _ < C^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hC hpos
    exact lt_of_not_ge fun hle => (Nat.pow_le_pow_left hle 2).not_gt h1
  exact hn (mem_biUnion.mpr ⟨s, hm, mem_biUnion.mpr
    ⟨p, mem_filter.mpr ⟨mem_range.mpr hlt,hgood p hp s hm he⟩,
      mem_filter.mpr ⟨hir,he⟩⟩⟩)

/-- For successful shifts only local admissibility is needed. Any other
finite set of shifts may be excluded simultaneously. -/
theorem shift_pattern_iff (A B : Finset ℕ) :
    (∃ᶠ n : ℕ in atTop, shiftPattern A B n) ↔ Disjoint A B ∧ localShifts A := by
  constructor
  · intro hf
    obtain ⟨n,_,ho,hs,hb⟩ := frequently_atTop.mp hf 0
    exact ⟨disjoint_left.mpr (fun s h1 h2 => hb s h2 (hs s h1)),
      fun _ hp => ⟨n,ho,fun s hm he => exclude_mod hp he (hs s hm)⟩⟩
  rintro ⟨h,ha⟩
  refine frequently_atTop.mpr fun N => ?_
  let Y := 4*A.card+2
  obtain ⟨a,d,hN,_,hC⟩ := pattern_many h ha N
  let C := a+d*Y+1
  obtain ⟨I,_,hi,hs⟩ := hC C (Nat.lt_succ_self _)
  have hl : 0 < 2*I.card := lt_of_lt_of_le (Nat.mul_pos
    (by omega : 0 < 4*A.card+2) (Nat.succ_pos _)) hi
  obtain ⟨i,hmem⟩ := card_pos.mp (by omega : 0 < I.card)
  exact ⟨a+d*i, by omega, hs i hmem⟩

/-- One occurrence of any finite pattern at an odd input forces infinitely many. -/
theorem shift_pattern_frequently {A B : Finset ℕ} {n : ℕ} (h : shiftPattern A B n) :
    ∃ᶠ m : ℕ in atTop, shiftPattern A B m := by
  exact (shift_pattern_iff A B).mpr
    ⟨disjoint_left.mpr (fun s h1 h2 => h.2.2 s h2 (h.2.1 s h1)),
      fun _ hp => ⟨n,h.1,fun s hm he => exclude_mod hp he (h.2.1 s hm)⟩⟩

end Erdos11

#print axioms Erdos11.one_shift_hits
#print axioms Erdos11.pattern_many
#print axioms Erdos11.shift_pattern_iff
#print axioms Erdos11.shift_pattern_frequently
