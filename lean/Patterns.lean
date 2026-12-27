module

public import Erdos11
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Finset Filter

namespace Erdos11

def worksAt (n s : ℕ) : Prop := ∃ k : ℕ, Squarefree k ∧ n = k + s

def localShifts (A : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, Odd r ∧ ∀ s ∈ A, ¬ r ≡ s [MOD p^2]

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
end

@[expose] public section

open Finset Filter
namespace Erdos11

variable {ι : Type*}

open scoped Classical in
noncomputable def countBelow (S : ℕ → Prop) (N : ℕ) : ℕ :=
  ((range N).filter S).card

def Sparse (S : ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, k * countBelow S N ≤ N

def ProgressionAt (S : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ t : ℕ, S (n + d*t)

open scoped Classical in
private theorem inspect_entry {S : ℕ → Prop} {N n : ℕ}
    (h : n ∈ (range N).filter S) : n ∈ range N ∧ S n := mem_filter.mp h

private theorem count_mono {S T : ℕ → Prop} {N M : ℕ} (hn : N ≤ M)
    (h : ∀ n, S n → T n) : countBelow S N ≤ countBelow T M := by
  classical
  apply card_le_card
  intro n hmem
  obtain ⟨hr, hs⟩ := mem_filter.mp hmem
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le hn), h n hs⟩

theorem square_tail (f : ι → ℕ) (Y : ℕ) (hy : 2 ≤ Y) :
    let d := 4 * ∏ p ∈ (range (Y+1)).filter Nat.Prime, p^2
    0 < d ∧ Even d ∧ ∃ B : ℕ, ∀ C : ℕ, d * Y < C →
      countBelow (fun n => Avoids f n ∧ ¬∀ t : ℕ, Avoids f (n+d*t)) (d*Y*C)
        ≤ B + d*(2*C) := by
  classical
  let P := (range (Y+1)).filter Nat.Prime
  let d := 4 * ∏ p ∈ P, p^2
  have hd : 0 < d := Nat.mul_pos (by decide) (prod_pos fun p hp =>
    pow_pos (mem_filter.mp hp).2.pos 2)
  have he : Even d := (show Even 4 by decide).mul_right _
  have hg (a : ℕ) : ∃ s : ℕ, (∃ i, ∀ p ∈ P, ¬ f i ≡ a [MOD p^2]) →
      (∃ i, f i = s) ∧ ∀ p ∈ P, ¬ s ≡ a [MOD p^2] := by
    by_cases h : ∃ i, ∀ p ∈ P, ¬ f i ≡ a [MOD p^2]
    · obtain ⟨i,hi⟩ := h
      exact ⟨f i, fun _ => ⟨⟨i,rfl⟩, hi⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  let s (a : ℕ) := (hg a).choose
  let B := (range d).sup s + 1
  refine ⟨hd,he,B,?_⟩
  intro C hC
  change d * Y < C at hC
  let Q := (range C).filter fun p => Y < p ∧ Nat.Coprime p d
  let bad (a : ℕ) := Q.biUnion fun p =>
    (range (Y*C)).filter fun i => a + d*i ≡ s a [MOD p^2]
  let points (a : ℕ) := (bad a).image fun i => a + d*i
  have hb (a : ℕ) : (points a).card ≤ 2*C :=
    card_image_le.trans (one_shift_hits a d (s a) Y C (by omega) Q
      ((card_filter_le ..).trans_eq (card_range C)) (fun _ hm => (mem_filter.mp hm).2))
  have hbound : ((range B) ∪ (range d).biUnion points).card ≤ B + d*(2*C) := by
    refine (card_union_le ..).trans (Nat.add_le_add (card_range B).le ?_)
    refine card_biUnion_le.trans ((sum_le_sum (fun a _ => hb a)).trans ?_)
    rw [sum_const, card_range, smul_eq_mul]
  refine le_trans (card_le_card ?_) hbound
  intro n hm
  obtain ⟨hn,hfail,hno⟩ := inspect_entry hm
  have hn' : n < d*Y*C := mem_range.mp hn
  have hfail' : Avoids f n := hfail
  change ¬∀ t : ℕ, Avoids f (n+d*t) at hno
  by_cases hsmall : n < B
  · exact mem_union_left _ (mem_range.mpr hsmall)
  let a := n % d
  have ha : a ∈ range d := mem_range.mpr (Nat.mod_lt _ hd)
  have hpd (p : ℕ) (hp : p ∈ P) : p^2 ∣ d :=
    (dvd_prod_of_mem (fun q => q^2) hp).trans (dvd_mul_left ..)
  have hlocal : ∃ i, ∀ p ∈ P, ¬ f i ≡ a [MOD p^2] := by
    by_contra! h
    apply hno
    apply (avoids_progression_iff f n hd).mpr
    intro i
    obtain ⟨p,hp,hmatch⟩ := h i
    exact ⟨p,(mem_filter.mp hp).2,hpd p hp,
      hmatch.trans ((Nat.mod_modEq n d).of_dvd (hpd p hp))⟩
  obtain ⟨⟨i,hi⟩,hs⟩ := (hg a).choose_spec hlocal
  change f i = s a at hi
  change ∀ p ∈ P, ¬ s a ≡ a [MOD p^2] at hs
  have hlt : s a < n :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := s) ha)) (le_of_not_gt hsmall)
  have hns : ¬ Squarefree (n - s a) := by
    intro hsq
    exact hfail' i (n-s a) hsq (by rw [hi, Nat.sub_add_cancel hlt.le])
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p,hp,hdiv⟩ := hns
  rw [← pow_two] at hdiv
  have hmod : s a ≡ n [MOD p^2] := (Nat.modEq_iff_dvd' hlt.le).mpr hdiv
  have hnp : p ∉ P := fun h => hs p h (hmod.trans ((Nat.mod_modEq n d).symm.of_dvd (hpd p h)))
  have hlarge : Y < p :=
    lt_of_not_ge fun h => hnp (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hp⟩)
  have hcop : Nat.Coprime p d := by
    have h2 : p ≠ 2 := by omega
    have hc2 := (Nat.coprime_primes hp Nat.prime_two).mpr h2
    exact (show p.Coprime 4 from hc2.pow_right 2).mul_right
      (Nat.Coprime.prod_right fun q hq => ((Nat.coprime_primes hp (mem_filter.mp hq).2).mpr
        (fun heq => hnp (heq ▸ hq))).pow_right 2)
  have hpc : p < C := by
    have h1 : p^2 < C^2 := by
      calc
        _ ≤ n - s a := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
        _ ≤ n := Nat.sub_le ..
        _ < d * Y * C := hn'
        _ < C^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hC (by omega)
    exact lt_of_not_ge fun hle => (Nat.pow_le_pow_left hle 2).not_gt h1
  have hq : p ∈ Q := mem_filter.mpr ⟨mem_range.mpr hpc,hlarge,hcop⟩
  have hj : n/d < Y*C := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [show Y*C*d = d*Y*C by ring]
    exact hn')
  have heq : a+d*(n/d) = n := Nat.mod_add_div ..
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨n/d,
    mem_biUnion.mpr ⟨p,hq,mem_filter.mpr ⟨mem_range.mpr hj,by rw [heq]; exact hmod.symm⟩⟩,heq⟩⟩)

theorem periodic_approximation (f : ι → ℕ) (k : ℕ) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ ∀ᶠ N : ℕ in atTop,
      k * countBelow (fun n => Avoids f n ∧ ¬∀ t : ℕ, Avoids f (n+d*t)) N ≤ N := by
  let Y := 8*k+2
  obtain ⟨hd, he, B, hB⟩ := square_tail f Y (by dsimp [Y]; omega)
  let d := 4 * ∏ p ∈ (range (Y+1)).filter Nat.Prime, p^2
  let H := d*Y
  have hH : 0 < H := Nat.mul_pos hd (by dsimp [Y]; omega)
  refine ⟨d,hd,he,eventually_atTop.mpr ⟨H*H+H+2*k*B,?_⟩⟩
  intro N hN
  let C := N/H+1
  have hC : H < C := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hH).mpr (by omega))
  have hu : N ≤ H*C := by
    have hM := Nat.mod_add_div N H
    have hl := Nat.mod_lt N hH
    dsimp [C]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hv : H*C ≤ 2*N := by
    dsimp [C]
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_div_le N H
    omega
  have hmul : 4*k*(d*(2*C)) ≤ H*C := by
    calc
      _ = d*(8*k)*C := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [Y]; omega))
  refine (Nat.mul_le_mul_left k ((count_mono hu (fun _ hs => hs)).trans (hB C hC))).trans ?_
  rw [Nat.mul_add]
  change k*B + k*(d*(2*C)) ≤ N
  nlinarith only [hv, hmul, show 2*k*B ≤ N by omega]

theorem sparse_nonperiodic (f : ι → ℕ) :
    Sparse (fun n => Odd n ∧ Avoids f n ∧
      ¬ProgressionAt (fun m => Odd m ∧ Avoids f m) n) := by
  intro k
  obtain ⟨d,hd,he,h⟩ := periodic_approximation f k
  refine h.mono fun N hN => le_trans (Nat.mul_le_mul_left k (count_mono le_rfl ?_)) hN
  rintro n ⟨ho,ha,hp⟩
  exact ⟨ha, fun hw => hp ⟨d,hd,fun t => ⟨ho.add_even (he.mul_right t), hw t⟩⟩⟩

theorem sparse_no_progression {S : ℕ → Prop} (h : Sparse S) (a : ℕ) :
    ¬ProgressionAt S a := by
  classical
  rintro ⟨d,hd,hs⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (2*d+1))
  let U := N+a+1
  let M := a + d*U
  have hu : U ≤ M := (Nat.le_mul_of_pos_left U hd).trans (Nat.le_add_left ..)
  have hc : (range U).card ≤ countBelow S M := by
    apply card_le_card_of_injOn (fun t => a+d*t)
    · intro t ht
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hd) _),hs t⟩
    · intro u _ v _ he
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  rw [card_range] at hc
  have hM : (2*d+1)*U ≤ M :=
    (Nat.mul_le_mul_left _ hc).trans (hN M (by dsimp [U] at *; omega))
  have hsmall : a < U := by dsimp [U]; omega
  dsimp [M] at hM
  nlinarith

theorem sparse_iff_progression (f : ι → ℕ) :
    Sparse (fun n => Odd n ∧ Avoids f n) ↔
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a+d*t) ∧ Avoids f (a+d*t) := by
  constructor
  · rintro h ⟨a,ha⟩
    exact sparse_no_progression h a ha
  · intro h k
    refine (sparse_nonperiodic f k).mono fun N hN =>
      le_trans (Nat.mul_le_mul_left k (count_mono le_rfl ?_)) hN
    exact fun n hn => ⟨hn.1,hn.2,fun hp => h ⟨n,hp⟩⟩

theorem sparse_one_iff :
    Sparse (fun n => Odd n ∧ ¬One n) ↔
      ¬ ∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c := by
  have h (n : ℕ) : ¬One n ↔ Avoids (fun j : ℕ => 2 ^ j) n :=
    ⟨fun hn j k hk he => hn ⟨k,j,hk,he⟩, by
      rintro hn ⟨k,j,hk,he⟩
      exact hn j k hk he⟩
  rw [← one_progression_iff]
  simp only [h]
  exact sparse_iff_progression _

theorem sparse_two_iff :
    Sparse (fun n => Odd n ∧ ¬Two n) ↔
      ¬ ∃ P, OddPrimes P ∧ ∃ r,
        SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r := by
  have h (n : ℕ) : ¬Two n ↔
      Avoids (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) n := by
    constructor
    · rintro hn ⟨i,j⟩ k hk he
      exact hn ⟨k,i,j,hk,he.trans (Nat.add_assoc ..).symm⟩
    · rintro hn ⟨k,i,j,hk,he⟩
      exact hn (i,j) k hk (he.trans (Nat.add_assoc ..))
  rw [← two_progression_iff]
  simp only [h]
  exact sparse_iff_progression _

end Erdos11

#print axioms Erdos11.square_tail
#print axioms Erdos11.periodic_approximation
#print axioms Erdos11.sparse_nonperiodic
#print axioms Erdos11.sparse_no_progression
#print axioms Erdos11.sparse_iff_progression
#print axioms Erdos11.sparse_one_iff
#print axioms Erdos11.sparse_two_iff
end

@[expose] public section

open Finset Filter Topology
namespace Erdos11

variable {ι : Type*}

noncomputable def frequency (S : ℕ → Prop) (N : ℕ) : ℝ :=
  (countBelow S N : ℝ) / N

def innerDensities (S : ℕ → Prop) : Set ℝ :=
  {x | ∃ d : ℕ, 0 < d ∧ ∃ A ⊆ range d, (∀ n : ℕ, n % d ∈ A → S n) ∧
    (A.card : ℝ)/d = x}

private theorem inner_zero (S : ℕ → Prop) : (0:ℝ) ∈ innerDensities S := by
  exact ⟨1, by decide, ∅, empty_subset _, by simp, by simp⟩

private theorem inner_bdd (S : ℕ → Prop) : BddAbove (innerDensities S) := by
  refine ⟨1, ?_⟩
  rintro x ⟨d,hd,A,ha,_,rfl⟩
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hp, one_mul]
  exact_mod_cast (card_le_card ha).trans_eq (card_range d)

open scoped Classical in
private theorem entry {S : ℕ → Prop} {N n : ℕ} :
    n ∈ (range N).filter S ↔ n ∈ range N ∧ S n := mem_filter

private theorem periodic_count {d : ℕ} (hd : 0 < d)
    {A : Finset ℕ} (hA : A ⊆ range d) (N : ℕ) :
    A.card * (N/d) ≤ countBelow (fun n => n % d ∈ A) N ∧
    countBelow (fun n => n % d ∈ A) N ≤ A.card * (N/d+1) := by
  classical
  have hin : (A ×ˢ range (N/d)).card ≤ countBelow (fun n => n % d ∈ A) N := by
    refine card_le_card_of_injOn (fun t => t.1 + d*t.2) ?_ ?_
    · rintro ⟨a,t⟩ hm
      obtain ⟨ha,ht⟩ := mem_product.mp hm
      have hl : a < d := mem_range.mp (hA ha)
      have hk : t + 1 ≤ N/d := mem_range.mp ht
      have h1 : a + d*t < N := by
        calc
          _ < d*(t+1) := by rw [mul_add,mul_one]; omega
          _ ≤ d*(N/d) := Nat.mul_le_mul_left _ hk
          _ ≤ N := Nat.mul_div_le N d
      exact (entry (S := fun n => n % d ∈ A)).mpr ⟨mem_range.mpr h1, by
        change (a+d*t)%d ∈ A
        rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]⟩
    · rintro ⟨a,t⟩ hm ⟨b,u⟩ hn he
      have ha : a < d := mem_range.mp (hA (mem_product.mp hm).1)
      have hb : b < d := mem_range.mp (hA (mem_product.mp hn).1)
      change a + d*t = b + d*u at he
      have h := congrArg (· % d) he
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
      subst b
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he))
  have hout : countBelow (fun n => n % d ∈ A) N ≤ (A ×ˢ range (N/d+1)).card := by
    refine card_le_card_of_injOn (fun n => (n%d, n/d)) ?_ ?_
    · intro n hm
      obtain ⟨hn, ha⟩ := entry.mp hm
      exact mem_product.mpr ⟨ha, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hn).le))⟩
    · intro n _ m _ he
      have h := Nat.mod_add_div n d
      have he₁ : n%d = m%d := congrArg Prod.fst he
      have he₂ : n/d = m/d := congrArg Prod.snd he
      rwa [he₁, he₂, Nat.mod_add_div, eq_comm] at h
  rw [card_product,card_range] at hin hout
  exact ⟨hin,hout⟩

private theorem periodic_close {d : ℕ} (hd : 0 < d)
    {A : Finset ℕ} (hA : A ⊆ range d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (A.card : ℝ)/d - ε < frequency (fun n => n % d ∈ A) N ∧
      frequency (fun n => n % d ∈ A) N < (A.card : ℝ)/d + ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((A.card : ℝ)/ε)
  refine (eventually_gt_atTop M).mono fun N hN => ?_
  have hp : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hq : (0:ℝ) < d := by exact_mod_cast hd
  have hsmall : (A.card : ℝ) < (N : ℝ)*ε :=
    (div_lt_iff₀ he).mp (hM.trans (by exact_mod_cast hN))
  let y := countBelow (fun n => n % d ∈ A) N
  have h₁ : (A.card:ℝ)*N ≤ (y:ℝ)*d + (A.card:ℝ)*d := by
    have ha : N ≤ (N/d+1)*d := ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
    have hh := Nat.mul_le_mul_right d (periodic_count hd hA N).1
    have hh' : A.card*N ≤ y*d + A.card*d := by
      calc
        _ ≤ A.card*((N/d+1)*d) := Nat.mul_le_mul_left _ ha
        _ = A.card*(N/d)*d+A.card*d := by ring
        _ ≤ _ := Nat.add_le_add_right hh _
    exact_mod_cast hh'
  have h₂ : (y:ℝ)*d ≤ (A.card:ℝ)*N + (A.card:ℝ)*d := by
    have hh : y*d ≤ A.card*N + A.card*d := by
      calc
        _ ≤ A.card*(N/d+1)*d := Nat.mul_le_mul_right _ (periodic_count hd hA N).2
        _ = A.card*(N/d*d)+A.card*d := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self N d)) _
    exact_mod_cast hh
  change (A.card : ℝ)/d - ε < (y:ℝ)/N ∧ (y:ℝ)/N < (A.card : ℝ)/d + ε
  have h₃ := mul_lt_mul_of_pos_right hsmall hq
  constructor
  · field_simp
    linarith only [h₁,h₃]
  · field_simp
    linarith only [h₂,h₃]

private theorem frequency_mono {S T : ℕ → Prop}
    (h : ∀ n, S n → T n) (N : ℕ) : frequency S N ≤ frequency T N := by
  unfold frequency
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : countBelow S N ≤ countBelow T N := by
    refine card_le_card ?_
    intro n hn
    obtain ⟨hr,hs⟩ := entry.mp hn
    exact entry.mpr ⟨hr,h n hs⟩
  exact_mod_cast hh

private theorem upper_estimate {S T U : ℕ → Prop} {N k : ℕ}
    (h : ∀ n, S n → T n ∨ U n) (hN : 0 < N) (hk : 0 < k)
    (he : k * countBelow U N ≤ N) :
    frequency S N ≤ frequency T N + 1 / (k : ℝ) := by
  classical
  have hcnt : countBelow S N ≤ countBelow T N + countBelow U N := by
    unfold countBelow
    refine le_trans (card_le_card ?_) (card_union_le ..)
    intro n hn
    obtain ⟨hr,hs⟩ := entry.mp hn
    rcases h n hs with ht | hu
    · exact mem_union_left _ (entry.mpr ⟨hr,ht⟩)
    · exact mem_union_right _ (entry.mpr ⟨hr,hu⟩)
  have hnr : (0:ℝ) < N := by exact_mod_cast hN
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hcast : (countBelow S N : ℝ) ≤ (countBelow T N : ℝ) + countBelow U N :=
    by exact_mod_cast hcnt
  have htail : (k : ℝ)*countBelow U N ≤ (N:ℝ) := by exact_mod_cast he
  unfold frequency
  field_simp
  linarith only [htail, mul_le_mul_of_nonneg_left hcast hkr.le]

private theorem residue_inner (f : ι → ℕ) {d : ℕ} (hd : 0 < d) (he : Even d) :
    ∃ A ⊆ range d, ∀ n : ℕ, n % d ∈ A ↔ Odd n ∧ ∀ t : ℕ, Avoids f (n + d*t) := by
  classical
  let S (a : ℕ) := Odd a ∧ ∀ t : ℕ, Avoids f (a+d*t)
  refine ⟨(range d).filter S, filter_subset .., fun n => ?_⟩
  rw [mem_filter, and_iff_right (mem_range.mpr (Nat.mod_lt n hd))]
  have ho : Odd (n%d) ↔ Odd n := by
    simp only [Nat.odd_iff]
    rw [show (n%d)%2 = n%2 from (Nat.mod_modEq n d).of_dvd he.two_dvd]
  dsimp [S]
  rw [ho, avoids_progression_iff _ _ hd, avoids_progression_iff _ _ hd]
  refine and_congr_right fun _ => forall_congr' fun i => exists_congr fun p =>
    and_congr_right fun _ => and_congr_right fun hp => ?_
  have h := (Nat.mod_modEq n d).of_dvd hp
  exact ⟨fun hu => hu.trans h, fun hu => hu.trans h.symm⟩

theorem failure_density (f : ι → ℕ) :
    let S := fun n => Odd n ∧ Avoids f n
    Tendsto (frequency S) atTop (𝓝 (sSup (innerDensities S))) := by
  let S := fun n => Odd n ∧ Avoids f n
  let v := sSup (innerDensities S)
  change Tendsto (frequency S) atTop (𝓝 v)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨z, hz, hlz⟩ := exists_lt_of_lt_csSup (s := innerDensities S)
      ⟨0,inner_zero S⟩ hl
    obtain ⟨d,hd,A,hA,hsub,rfl⟩ := hz
    refine (periodic_close hd hA (sub_pos.mpr hlz)).mono fun N hN =>
      lt_of_lt_of_le ?_ (frequency_mono (S := fun n => n%d ∈ A) hsub N)
    linarith only [hN.1]
  · intro u hu
    let ε := (u-v)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt he
    let k := j+1
    have hk : (1:ℝ)/(k:ℝ) < ε := by simpa [k] using hj
    obtain ⟨d,hd,hev,happrox⟩ := periodic_approximation f k
    obtain ⟨A,hA,hres⟩ := residue_inner f hd hev
    have hsub (n : ℕ) (hn : n%d ∈ A) : S n := by
      obtain ⟨ho,hp⟩ := (hres n).mp hn
      exact ⟨ho, by simpa using hp 0⟩
    have hle : (A.card:ℝ)/d ≤ v :=
      le_csSup (inner_bdd S) ⟨d,hd,A,hA,hsub,rfl⟩
    have hcov (n : ℕ) (hn : S n) :
        n%d ∈ A ∨ (Avoids f n ∧ ¬∀ t : ℕ, Avoids f (n+d*t)) := by
      by_cases h : ∀ t : ℕ, Avoids f (n+d*t)
      · exact Or.inl ((hres n).mpr ⟨hn.1,h⟩)
      · exact Or.inr ⟨hn.2,h⟩
    refine ((happrox.and (periodic_close hd hA he)).and (eventually_gt_atTop 0)).mono ?_
    rintro N ⟨⟨ha,hb⟩,hN⟩
    have h := upper_estimate (S := S) (T := fun n => n%d ∈ A)
      (U := fun n => Avoids f n ∧ ¬∀ t, Avoids f (n+d*t)) hcov hN (Nat.succ_pos j) ha
    have heq : ε+ε = u-v := by dsimp [ε]; ring
    linarith only [h,hle,hk,hb.2,heq]

theorem sparse_iff_tendsto_zero (S : ℕ → Prop) :
    Sparse S ↔ Tendsto (frequency S) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro h
    constructor
    · intro l hl
      exact Eventually.of_forall fun N => hl.trans_le (by unfold frequency; positivity)
    · intro u hu
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt hu
      refine ((h (j+1)).and (eventually_gt_atTop 0)).mono ?_
      rintro N ⟨hn,hp⟩
      have hn' : ((j:ℝ)+1)*countBelow S N ≤ N := by exact_mod_cast hn
      have hp' : (0:ℝ) < N := by exact_mod_cast hp
      refine lt_of_le_of_lt ?_ hj
      unfold frequency
      rw [div_le_div_iff₀ hp' (by positivity), one_mul, mul_comm]
      exact hn'
  · intro h k
    have ht : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
    refine ((h.2 _ ht).and (eventually_gt_atTop 0)).mono ?_
    rintro N ⟨hn,hp⟩
    have hp' : (0:ℝ) < N := by exact_mod_cast hp
    unfold frequency at hn
    rw [div_lt_div_iff₀ hp' (by positivity), one_mul, mul_comm] at hn
    have hlt : (k+1)*countBelow S N < N := by exact_mod_cast hn
    exact (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans hlt.le

theorem density_one_power_iff :
    Tendsto (frequency fun n => Odd n ∧ ¬One n) atTop (𝓝 0) ↔
    ¬ ∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c :=
  (sparse_iff_tendsto_zero _).symm.trans sparse_one_iff

theorem density_two_powers_iff :
    Tendsto (frequency fun n => Odd n ∧ ¬Two n) atTop (𝓝 0) ↔
    ¬ ∃ P, OddPrimes P ∧ ∃ r,
      SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r :=
  (sparse_iff_tendsto_zero _).symm.trans sparse_two_iff

end Erdos11

#print axioms Erdos11.failure_density
#print axioms Erdos11.sparse_iff_tendsto_zero
#print axioms Erdos11.density_one_power_iff
#print axioms Erdos11.density_two_powers_iff
end

@[expose] public section

open Finset Filter

namespace Erdos11

private theorem binary_local (S : Finset ℕ) :
    localShifts (S.image fun i => 2^i) := by
  intro p hp
  rcases hp.eq_two_or_odd with rfl | ho
  · refine ⟨3, by decide, ?_⟩
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    cases i with
    | zero => decide
    | succ i =>
      rw [pow_succ]
      intro h
      have he := h.of_dvd (by decide : 2 ∣ (2:ℕ)^2)
      rw [Nat.ModEq] at he
      omega
  · have hodd := Nat.odd_iff.mpr ho
    refine ⟨p^2, hodd.pow, ?_⟩
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    intro he
    have ht : p ∣ 2^i := Nat.modEq_zero_iff_dvd.mp
      ((he.symm.trans Nat.modulus_modEq_zero).of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)))
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow ht)
    omega

theorem binary_pattern_frequently (E : Finset ℕ) (f : ℕ → Prop) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ∀ j ∈ E, (worksAt n (2^j) ↔ f j) := by
  classical
  let A := (E.filter f).image (fun i => (2:ℕ)^i)
  let B := (E.filter (fun i => ¬ f i)).image (fun i => (2:ℕ)^i)
  have h : Disjoint A B := by
    apply disjoint_left.mpr
    intro s h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, he⟩ := mem_image.mp h2
    have heq := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective he
    subst j
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  apply ((shift_pattern_iff A B).mpr ⟨h,binary_local _⟩).mono
  rintro n ⟨ho,hs,hb⟩
  refine ⟨ho, fun j hj => ⟨?_, ?_⟩⟩
  · intro hw
    by_contra hbad
    exact hb (2^j) (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hbad⟩,rfl⟩) hw
  · intro hw
    exact hs (2^j) (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hw⟩,rfl⟩)

private theorem two_local {t u : ℕ} (he : Even t ∨ Even u) :
    localShifts {t,u} := by
  intro p hp
  by_contra h
  have hits (r : ℕ) (ho : Odd r) : r ≡ t [MOD p^2] ∨ r ≡ u [MOD p^2] := by
    by_contra! hn
    apply h
    refine ⟨r,ho,?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact hn.1
    · rw [mem_singleton.mp hs]
      exact hn.2
  have h1 := hits 1 (by decide)
  have h3 := hits 3 (by decide)
  have h5 := hits 5 (by decide)
  rcases hp.eq_two_or_odd with rfl | ho
  · simp only [Nat.ModEq, Nat.even_iff] at h1 h3 he
    omega
  have h2 := hp.two_le
  have h9 : 3^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
  have h13 : ¬ 1 ≡ 3 [MOD p^2] := fun h => by
    have := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have h15 : ¬ 1 ≡ 5 [MOD p^2] := fun h => by
    have := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have h35 : ¬ 3 ≡ 5 [MOD p^2] := fun h => by
    have := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
  rcases h1 with h1 | h1
  · have h3 := h3.resolve_left (fun he => h13 (h1.trans he.symm))
    have h5 := h5.resolve_left (fun he => h15 (h1.trans he.symm))
    exact h35 (h3.trans h5.symm)
  · have h3 := h3.resolve_right (fun he => h13 (h1.trans he.symm))
    have h5 := h5.resolve_right (fun he => h15 (h1.trans he.symm))
    exact h35 (h3.trans h5.symm)

theorem two_successes {t u : ℕ} (he : Even t ∨ Even u) (K : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ worksAt n t ∧ worksAt n u ∧
      ∀ s ≤ K, worksAt n s → s = t ∨ s = u := by
  let A : Finset ℕ := {t,u}
  let B := range (K+1) \ A
  have hd : Disjoint A B := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  apply ((shift_pattern_iff A B).mpr ⟨hd, two_local he⟩).mono
  rintro n ⟨ho,hs,hb⟩
  refine ⟨ho, hs t (mem_insert_self ..), hs u (by simp [A]), ?_⟩
  intro s hle hw
  have hm : s ∈ A := by
    by_contra hn
    exact hb s (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn⟩) hw
  simpa only [A, mem_insert, mem_singleton] using hm

def jointMinima (n J M : ℕ) : Prop :=
  IsLeast {j : ℕ | worksAt n (2^j)} J ∧
  IsLeast {m : ℕ | ∃ a b : ℕ, max a b = m ∧ worksAt n (2^a+2^b)} M

theorem joint_minima_necessary {n J M : ℕ} (h : jointMinima n J M) :
    J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := by
  rcases J with _ | j
  · exact Or.inl rfl
  have hw : worksAt n (2^j + 2^j) := by
    rw [← Nat.mul_two, ← pow_succ]
    exact h.1.1
  have hm : M ≤ j := h.2.2 ⟨j,j,max_self _,hw⟩
  by_cases hzero : M = 0
  · obtain ⟨a,b,hab,hs⟩ := h.2.1
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    have h1 : j+1 ≤ 1 := h.1.2 (show worksAt n (2^1) from hs)
    exact Or.inr (Or.inl ⟨by omega,hzero⟩)
  exact Or.inr (Or.inr ⟨by omega,by omega⟩)

private theorem smaller_sum {a b M : ℕ} (h : max a b < M) : 2^a+2^b ≤ 2^M := by
  have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a+1 ≤ M)
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b+1 ≤ M)
  rw [pow_succ] at ha hb
  omega

private theorem joint_zero (M : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ jointMinima n 0 M := by
  have he : Even (2^M + 2^M) := ⟨2^M,rfl⟩
  apply (two_successes (t := 1) (Or.inr he) (2^M)).mono
  rintro n ⟨ho,h1,hs,hb⟩
  refine ⟨ho, ⟨h1, fun _ _ => Nat.zero_le _⟩, ⟨M,M,max_self _,hs⟩, ?_⟩
  rintro m ⟨a,b,rfl,hw⟩
  by_contra! hlt
  obtain hh | hh := hb _ (smaller_sum hlt) hw
  · have ha : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
    have hc : 0 < (2:ℕ)^b := Nat.pow_pos (by decide)
    omega
  have hm : 0 < (2:ℕ)^M := Nat.pow_pos (by decide)
  have := smaller_sum hlt
  omega

private theorem joint_positive {M J : ℕ} (hm : 0 < M) (hj : M < J) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ jointMinima n J M := by
  have he : Even (2^J) := by
    obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
    rw [h,pow_succ]
    exact ⟨2^i, Nat.mul_two _⟩
  have hlt : (2:ℕ)^M < 2^J := Nat.pow_lt_pow_right (by decide) hj
  apply (two_successes (u := 2^M+1) (Or.inl he) (2^J)).mono
  rintro n ⟨ho,h1,h2,hb⟩
  refine ⟨ho, ⟨h1,?_⟩, ⟨M,0,by simp,h2⟩, ?_⟩
  · intro j hw
    by_contra! hsmall
    have hs : (2:ℕ)^j < 2^J := Nat.pow_lt_pow_right (by decide) hsmall
    have heq := (hb _ hs.le hw).resolve_left hs.ne
    have hle : M < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) (show M+1 ≤ j from hle)
    rw [pow_succ] at hlarge
    have := Nat.one_lt_pow hm.ne' (by decide : 1 < 2)
    omega
  · rintro m ⟨a,b,rfl,hw⟩
    by_contra! hsmall
    have hu := smaller_sum hsmall
    have := hb _ (hu.trans hlt.le) hw
    omega

theorem joint_minima_iff (J M : ℕ) :
    (∃ᶠ n : ℕ in atTop, Odd n ∧ jointMinima n J M) ↔
      J = 0 ∨ (J = 1 ∧ M = 0) ∨ (0 < M ∧ M < J) := by
  constructor
  · intro hf
    obtain ⟨n,_,_,h⟩ := frequently_atTop.mp hf 0
    exact joint_minima_necessary h
  rintro (rfl | ⟨rfl,rfl⟩ | ⟨hm,hj⟩)
  · exact joint_zero M
  · apply (least_exponent_frequently 1).mono
    rintro n ⟨ho,hl⟩
    exact ⟨ho,hl,⟨0,0,rfl,hl.1⟩,fun _ _ => Nat.zero_le _⟩
  · exact joint_positive hm hj

end Erdos11

#print axioms Erdos11.binary_pattern_frequently
#print axioms Erdos11.two_successes
#print axioms Erdos11.joint_minima_necessary
#print axioms Erdos11.joint_minima_iff
end

@[expose] public section
open Finset Filter
namespace Erdos11

def LocalPatterns (M : ℕ) (S G : ℕ → Prop) : Prop :=
  ∀ n, S n → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    ∃ A : Finset ℕ, A.card ≤ M ∧ (∀ s ∈ A, ∀ p ∈ P, ¬ s ≡ n [MOD p^2]) ∧
      ∀ m, (∀ s ∈ A, worksAt m s) → G m

variable {M : ℕ} {S G : ℕ → Prop}

open scoped Classical in
private theorem read_count {T : ℕ → Prop} {N n : ℕ}
    (h : n ∈ (range N).filter T) : n ∈ range N ∧ T n := mem_filter.mp h

private theorem count_increasing (T : ℕ → Prop) {N N' : ℕ} (h : N ≤ N') :
    countBelow T N ≤ countBelow T N' := by
  classical
  apply card_le_card
  exact filter_subset_filter _ (range_mono h)

private theorem lift_tail (h : LocalPatterns M S G) (Y : ℕ) (hy : 2 ≤ Y) :
    ∃ d B : ℕ, 0 < d ∧ ∀ C : ℕ, d*Y < C →
      countBelow (fun n => S n ∧ ¬ G n) (d*Y*C) ≤ B + d*(M*(2*C)) := by
  classical
  let P := (range (Y+1)).filter Nat.Prime
  let d := ∏ p ∈ P, p^2
  have hp (p : ℕ) (h : p ∈ P) := (mem_filter.mp h).2
  have hd : 0 < d := prod_pos fun p hp' => pow_pos (hp p hp').pos 2
  have hpd (p : ℕ) (h : p ∈ P) : p^2 ∣ d := dvd_prod_of_mem (fun q => q^2) h
  have choose (a : ℕ) : ∃ A : Finset ℕ, A.card ≤ M ∧
      (∀ s ∈ A, ∀ p ∈ P, ¬ s ≡ a [MOD p^2]) ∧
      (∀ n, S n → a ≡ n [MOD d] → (∀ s ∈ A, worksAt n s) → G n) := by
    by_cases e : ∃ n, S n ∧ a ≡ n [MOD d]
    · obtain ⟨n, hn, eq⟩ := e
      obtain ⟨A, ha, hav, hg⟩ := h n hn P hp
      exact ⟨A, ha, fun s hs p ph he => hav s hs p ph (he.trans (eq.of_dvd (hpd p ph))),
        fun m _ _ => hg m⟩
    · exact ⟨∅, by simp, by simp, fun n hn he => (e ⟨n, hn, he⟩).elim⟩
  let T := fun a => (choose a).choose
  let B := (range d).sup (fun a => (T a).sup id) + 1
  refine ⟨d, B, hd, ?_⟩
  intro C hC
  let Q := (range C).filter fun p => Y < p ∧ Nat.Coprime p d
  let bad := fun a s => Q.biUnion fun p =>
    (range (Y*C)).filter fun i => a + d*i ≡ s [MOD p^2]
  let points := fun a => ((T a).biUnion (bad a)).image fun i => a + d*i
  have hb (a : ℕ) : (points a).card ≤ M*(2*C) := by
    apply card_image_le.trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _s ∈ T a, 2*C :=
        sum_le_sum fun s _ => one_shift_hits a d s Y C (by omega) Q
          ((card_filter_le ..).trans_eq (card_range C)) (fun _ hm => (mem_filter.mp hm).2)
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (choose a).choose_spec.1
  have hbound : ((range B) ∪ (range d).biUnion points).card ≤ B + d*(M*(2*C)) := by
    refine (card_union_le ..).trans (Nat.add_le_add (card_range B).le ?_)
    refine card_biUnion_le.trans ((sum_le_sum (fun a _ => hb a)).trans ?_)
    rw [sum_const, card_range, smul_eq_mul]
  refine le_trans (card_le_card ?_) hbound
  intro n hm
  obtain ⟨hn, hs, hg⟩ := read_count hm
  have hn' : n < d*Y*C := mem_range.mp hn
  by_cases hsmall : n < B
  · exact mem_union_left _ (mem_range.mpr hsmall)
  let a := n % d
  have ha : a ∈ range d := mem_range.mpr (Nat.mod_lt _ hd)
  have hno : ¬∀ s ∈ T a, worksAt n s :=
    fun hh => hg ((choose a).choose_spec.2.2 n hs (Nat.mod_modEq n d) hh)
  push Not at hno
  obtain ⟨s, hsa, hns⟩ := hno
  have hlt : s < n := by
    have hsub : s ≤ (range d).sup (fun a => (T a).sup id) :=
      (le_sup (f := id) hsa).trans (le_sup (f := fun a => (T a).sup id) ha)
    exact (Nat.lt_succ_of_le hsub).trans_le (le_of_not_gt hsmall)
  have hsq : ¬ Squarefree (n-s) :=
    fun e => hns ⟨n-s,e,(Nat.sub_add_cancel hlt.le).symm⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hpr, hdiv⟩ := hsq
  rw [← pow_two] at hdiv
  have hmod : s ≡ n [MOD p^2] := (Nat.modEq_iff_dvd' hlt.le).mpr hdiv
  have hnp : p ∉ P := fun ph => (choose a).choose_spec.2.1 s hsa p ph
    (hmod.trans ((Nat.mod_modEq n d).symm.of_dvd (hpd p ph)))
  have hlarge : Y < p :=
    lt_of_not_ge fun h => hnp (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hpr⟩)
  have hcop : Nat.Coprime p d := Nat.Coprime.prod_right fun q hq =>
    ((Nat.coprime_primes hpr (hp q hq)).mpr (fun heq => hnp (heq ▸ hq))).pow_right 2
  have hpc : p < C := by
    have h1 : p^2 < C^2 := by
      calc
        _ ≤ n-s := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
        _ ≤ n := Nat.sub_le ..
        _ < d * Y * C := hn'
        _ < C^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hC (by omega)
    exact lt_of_not_ge fun hle => (Nat.pow_le_pow_left hle 2).not_gt h1
  have hq : p ∈ Q := mem_filter.mpr ⟨mem_range.mpr hpc,hlarge,hcop⟩
  have hj : n/d < Y*C := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [show Y*C*d = d*Y*C by ring]
    exact hn')
  have heq : a+d*(n/d) = n := Nat.mod_add_div ..
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨n/d,
    mem_biUnion.mpr ⟨s,hsa,mem_biUnion.mpr ⟨p,hq,mem_filter.mpr
      ⟨mem_range.mpr hj,by rw [heq]; exact hmod.symm⟩⟩⟩,heq⟩⟩)

theorem LocalPatterns.sparse (h : LocalPatterns M S G) :
    Sparse (fun n => S n ∧ ¬G n) := by
  classical
  intro k
  let Y := 8*k*M + 2
  obtain ⟨d, B, hd, hB⟩ := lift_tail h Y (by dsimp [Y]; omega)
  let H := d*Y
  have hH : 0 < H := Nat.mul_pos hd (by dsimp [Y]; omega)
  refine eventually_atTop.mpr ⟨H*H+H+2*k*B,?_⟩
  intro N hN
  let C := N/H+1
  have hC : H < C := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hH).mpr (by omega))
  have hu : N ≤ H*C := by
    have hM := Nat.mod_add_div N H
    have hl := Nat.mod_lt N hH
    dsimp [C]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hv : H*C ≤ 2*N := by
    dsimp [C]
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_div_le N H
    omega
  have hmul : 4*k*(d*(M*(2*C))) ≤ H*C := by
    calc
      _ = d*(8*k*M)*C := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [Y]; omega))
  have hmono : countBelow (fun n => S n ∧ ¬G n) N ≤
      countBelow (fun n => S n ∧ ¬G n) (H*C) := count_increasing _ hu
  refine (Nat.mul_le_mul_left k (hmono.trans (hB C hC))).trans ?_
  rw [Nat.mul_add]
  nlinarith only [hv, hmul, show 2*k*B ≤ N by omega]

def hasPattern (F : Finset ℕ → Prop) (n : ℕ) : Prop :=
  ∃ A, F A ∧ ∀ s ∈ A, worksAt n s

theorem sparse_pattern_nonperiodic (F : Finset ℕ → Prop)
    (hF : ∀ A, F A → A.card ≤ M) :
    Sparse (fun n => ¬ProgressionAt (fun m => ¬hasPattern F m) n ∧ ¬hasPattern F n) := by
  apply LocalPatterns.sparse (M := M)
  intro n hn P hp
  let d := ∏ p ∈ P, p^2
  have hd : 0 < d := prod_pos fun p ph => pow_pos (hp p ph).pos 2
  have e : ∃ t, hasPattern F (n+d*t) := by
    by_contra! h
    exact hn ⟨d,hd,h⟩
  obtain ⟨t, A, ha, hs⟩ := e
  refine ⟨A, hF A ha, ?_, fun m hm => ⟨A,ha,hm⟩⟩
  intro s hsa p ph he
  obtain ⟨k, hk, eq⟩ := hs s hsa
  have hd' : p^2 ∣ d := dvd_prod_of_mem (fun q => q^2) ph
  have hm : n ≡ n+d*t [MOD d] := Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
  have hmod := he.trans (hm.of_dvd hd')
  rw [eq, Nat.right_modEq_add_iff] at hmod
  exact (Nat.squarefree_iff_prime_squarefree.mp hk p (hp p ph)) (by rwa [← pow_two])

#print axioms LocalPatterns.sparse
#print axioms sparse_pattern_nonperiodic

end Erdos11
end

@[expose] public section

open Finset Filter
namespace Erdos11

theorem pattern_class_many {A : Finset ℕ} {a d Y C : ℕ} (hy : 4*A.card+2 ≤ Y)
    (ht : ∀ s ∈ A, s < a) (hC : a+d*Y < C)
    (hgood : ∀ i p : ℕ, p.Prime → ∀ s ∈ A, a+d*i ≡ s [MOD p^2] →
      Y < p ∧ p.Coprime d) :
    ∃ I : Finset ℕ, I ⊆ range (Y*C) ∧ Y*C ≤ 2*I.card ∧
      ∀ i ∈ I, ∀ s ∈ A, worksAt (a+d*i) s := by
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
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ 2) hy)
    omega
  intro i hi
  obtain ⟨hir, hn⟩ := mem_sdiff.mp hi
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
    ⟨p, mem_filter.mpr ⟨mem_range.mpr hlt,hgood i p hp s hm he⟩,
      mem_filter.mpr ⟨hir,he⟩⟩⟩)

variable {M n d : ℕ} {S G : ℕ → Prop}

theorem LocalPatterns.on_class (h : LocalPatterns M S G) (hn : S n) (hd : 0 < d) (N : ℕ) :
    let Y := 4*M+2
    ∃ A : Finset ℕ, A.card ≤ M ∧ ∃ u v B : ℕ, N ≤ u ∧ 0 < v ∧
      ∀ C, B < C → ∃ I : Finset ℕ, I ⊆ range (Y*C) ∧ Y*C ≤ 2*I.card ∧
        ∀ i ∈ I, G (n+d*(u+v*i)) ∧ ∀ s ∈ A, worksAt (n+d*(u+v*i)) s := by
  let Y := 4*M+2
  let P := ((range (Y+1)).filter Nat.Prime) ∪ d.primeFactors
  have hp (p : ℕ) (ph : p ∈ P) : p.Prime := by
    rcases mem_union.mp ph with h₁|h₂
    · exact (mem_filter.mp h₁).2
    · exact Nat.prime_of_mem_primeFactors h₂
  obtain ⟨A, hM, hs, hg⟩ := h n hn P hp
  let v := ∏ p ∈ P, p^2
  let D := d*v
  have hv : 0 < v := prod_pos fun p ph => pow_pos (hp p ph).pos 2
  have hD : 0 < D := Nat.mul_pos hd hv
  let T := N + A.sup id + 1
  let a := n+D*T
  have hu : N ≤ v*T := (show N ≤ T by dsimp [T]; omega).trans (Nat.le_mul_of_pos_left _ hv)
  have ht (s : ℕ) (hm : s ∈ A) : s < a := by
    have hl : s ≤ A.sup id := le_sup (f := id) hm
    have hs : s < T := by dsimp [T]; omega
    exact hs.trans_le ((Nat.le_mul_of_pos_left _ hD).trans (Nat.le_add_left ..))
  have hgood (i p : ℕ) (hpr : p.Prime) (s : ℕ) (hm : s ∈ A)
      (he : a+D*i ≡ s [MOD p^2]) : Y < p ∧ p.Coprime D := by
    have hnP : p ∉ P := by
      intro ph
      have hpd : p^2 ∣ D := (dvd_prod_of_mem (fun q => q^2) ph).trans (dvd_mul_left ..)
      have e : a+D*i ≡ n [MOD D] := by
        change n+D*T+D*i ≡ n [MOD D]
        rw [add_assoc, ← mul_add]
        exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
      exact hs s hm p ph (he.symm.trans (e.of_dvd hpd))
    have hlarge : Y < p := lt_of_not_ge fun hle =>
      hnP (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩))
    have hc : p.Coprime d := hpr.coprime_iff_not_dvd.mpr fun hdiv =>
      hnP (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hdiv, hd.ne'⟩))
    exact ⟨hlarge, hc.mul_right (Nat.Coprime.prod_right fun q hq =>
      ((Nat.coprime_primes hpr (hp q hq)).mpr (fun heq => hnP (heq ▸ hq))).pow_right 2)⟩
  refine ⟨A,hM,v*T,v,a+D*Y,hu,hv,?_⟩
  intro C hC
  obtain ⟨I, hI, hcard, hw⟩ := pattern_class_many (Y := Y)
    (by dsimp [Y]; omega) ht hC hgood
  refine ⟨I,hI,hcard,?_⟩
  intro i hi
  rw [mul_add, ← add_assoc, ← mul_assoc, ← mul_assoc]
  exact ⟨hg _ (hw i hi), hw i hi⟩

theorem LocalPatterns.frequently (h : LocalPatterns M S G) (hn : S n) (hd : 0 < d) :
    ∃ᶠ t : ℕ in atTop, G (n+d*t) := by
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨_, _, u, v, B, hu, _, hC⟩ := h.on_class hn hd N
  obtain ⟨I, _, hc, hw⟩ := hC (B+1) (Nat.lt_succ_self B)
  have hpos : 0 < (4*M+2)*(B+1) := by positivity
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < I.card by omega)
  exact ⟨u+v*i, hu.trans (Nat.le_add_right ..), (hw i hi).1⟩

#print axioms pattern_class_many
#print axioms LocalPatterns.on_class
#print axioms LocalPatterns.frequently

end Erdos11
end
