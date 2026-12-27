module

public import Support
public import Mathlib.Data.Nat.Choose.Basic
public import OrderCount

/-!
# Binary words force many Wieferich primes on a covering system

A cover using k+1 powers must cover a line for every shift formed from at
most k powers. Averaging the active weight of a prime over a block of integer
shifts costs at most 1 plus the length divided by its square. Complementary
words provide many such shifts. The bounds are for finite covers only.
-/

@[expose] public section

open Finset
namespace Erdos11

/-- A shift representable by at most k powers. The empty shift is included. -/
def sparseShift (k s : ℕ) : Prop :=
  ∃ j ≤ k, ∃ e : Fin j → ℕ, powerSum e = s

open scoped Classical in
noncomputable def moreW (P : Finset ℕ) : Finset ℕ :=
  ((P.filter Wieferich).erase 1093).erase 3511

private theorem head_sum {k : ℕ} (e : Fin k → ℕ) (j : ℕ) :
    powerSum (Fin.cons j e : Fin (k+1) → ℕ) = 2^j + powerSum e := by
  rw [powerSum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, powerSum]

private theorem split_bits (d s : ℕ) (h : s < 2^d) :
    ∃ i j : ℕ, i + j = d ∧ (∃ e : Fin i → ℕ, powerSum e = s) ∧
      ∃ f : Fin j → ℕ, s + powerSum f + 1 = 2^d := by
  induction d generalizing s with
  | zero =>
    have hs : s = 0 := by rw [pow_zero] at h; omega
    exact ⟨0, 0, rfl, ⟨fun _ => 0, by simp [powerSum, hs]⟩, fun _ => 0,
      by simp [powerSum, hs]⟩
  | succ d ih =>
    rw [pow_succ] at h ⊢
    by_cases hl : s < 2^d
    · obtain ⟨i, j, hij, ⟨e, he⟩, f, hf⟩ := ih s hl
      exact ⟨i, j+1, by omega, ⟨e, he⟩, Fin.cons d f, by rw [head_sum]; omega⟩
    obtain ⟨i, j, hij, ⟨e, he⟩, f, hf⟩ := ih (s-2^d) (by omega)
    exact ⟨i+1, j, by omega, ⟨Fin.cons d e, by rw [head_sum]; omega⟩, f, by omega⟩

/-- One of two complementary (2k+1)-bit words has at most k ones. -/
theorem complementary_shifts (k s : ℕ) (h : s < 2^(2*k+1)) :
    sparseShift k s ∨ sparseShift k (2^(2*k+1)-1-s) := by
  obtain ⟨i, j, hij, ⟨e, he⟩, f, hf⟩ := split_bits _ _ h
  by_cases hi : i ≤ k
  · exact Or.inl ⟨i, hi, e, he⟩
  exact Or.inr ⟨j, by omega, f, by omega⟩

/-- With repetition permitted, a cover of positive arity is automatically a
cover of any smaller positive arity with the very same targets. -/
theorem tuple_cover_mono {m k : ℕ} {P : Finset ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) (hm : m ≤ k) :
    tupleCover (m+1) P r := by
  induction k generalizing m with
  | zero =>
    have he : m = 0 := by omega
    rwa [he]
  | succ k ih =>
    by_cases he : m = k+1
    · rwa [he]
    refine ih ?_ (by omega)
    intro e
    have hL : 0 < coverPeriod P := Nat.pos_of_ne_zero
      (lcm_ne_zero_iff.mpr fun _ h => (squareOrder_pos (hp _ h).1 (hp _ h).2).ne')
    let j := e 0 + coverPeriod P - 1
    let f (i : Fin k) := e i.succ
    obtain ⟨p, h, hr⟩ := hc (Fin.cons j (Fin.cons j f))
    have hpow : 2^(j+1) ≡ 2^(e 0) [MOD p^2] := by
      apply (pow_two_modEq_iff (hp p h).1 (hp p h).2 _ _).mpr
      have heq : j+1 = e 0 + coverPeriod P := by dsimp [j]; omega
      rw [heq]
      apply Nat.ModEq.of_dvd (dvd_lcm (f := squareOrder) h)
      exact Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    rw [head_sum, head_sum, ← add_assoc, ← Nat.mul_two, ← pow_succ] at hr
    have hs : powerSum e = 2^(e 0) + powerSum f := by rw [powerSum, Fin.sum_univ_succ]; rfl
    refine ⟨p, h, ?_⟩
    rw [hs]
    exact (hpow.symm.add_right _).trans hr

private def activeShift (r : ℕ → ℕ) (p s : ℕ) : Prop :=
  ∃ i : ℕ, 2^i + s ≡ r p [MOD p^2]

open scoped Classical in
private noncomputable def sliceMass (P : Finset ℕ) (r : ℕ → ℕ) (s : ℕ) : ℚ :=
  ∑ p ∈ (moreW P).filter (fun p => activeShift r p s), 1 / (squareOrder p : ℚ)

private theorem slice_lower {P : Finset ℕ} {r : ℕ → ℕ} {k s : ℕ} (hp : OddPrimes P)
    (hc : tupleCover (k+1) P r) (hs : sparseShift k s) :
    66368 / 100000 < sliceMass P r s := by
  classical
  obtain ⟨j, hj, e, rfl⟩ := hs
  let A (p : ℕ) := activeShift r p (powerSum e)
  let Q := P.filter A
  let c (p : ℕ) := if h : A p then h.choose else 0
  have hq : OddPrimes Q := fun _ h => hp _ (mem_filter.mp h).1
  have he : ExponentCover Q c := by
    intro i
    obtain ⟨p, hm, hr⟩ := tuple_cover_mono hp hc hj (Fin.cons i e)
    rw [head_sum] at hr
    have ha : A p := ⟨i, hr⟩
    have hh : 2^(c p) + powerSum e ≡ r p [MOD p^2] := by
      simpa only [c, dite_eq_left ha] using ha.choose_spec
    exact ⟨p, mem_filter.mpr ⟨hm, ha⟩, (pow_two_modEq_iff (hp p hm).1 (hp p hm).2 _ _).mp
      (Nat.ModEq.add_right_cancel' _ (hr.trans hh.symm))⟩
  have hmass := mass_needed_for_cover hq he
  let W := Q.filter Wieferich
  have hw : (W.erase 1093).erase 3511 = (moreW P).filter A := by
    ext p
    simp only [W, Q, moreW, mem_erase, mem_filter]
    tauto
  have h1 := weight_erase W 1093
  have h2 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h1
  rw [known_square_orders.2, hw] at h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  change 667 / 1000 < ∑ p ∈ W, 1 / (squareOrder p : ℚ) at hmass
  change 66368 / 100000 < ∑ p ∈ (moreW P).filter A, 1 / (squareOrder p : ℚ)
  linarith


private theorem large_moreW {p : ℕ} {P : Finset ℕ} (hm : p ∈ moreW P) :
    Wieferich p ∧ 100000 < p := by
  classical
  obtain ⟨h2, hm'⟩ := mem_erase.mp hm
  obtain ⟨h1, hm''⟩ := mem_erase.mp hm'
  have hw := (mem_filter.mp hm'').2
  exact ⟨hw, wieferich_gt hw h1 h2⟩

open scoped Classical in
private theorem active_card {p H : ℕ} (hp : Wieferich p) (r : ℕ → ℕ)
    {S : Finset ℕ} (hs : S ⊆ range H) :
    (S.filter (activeShift r p)).card ≤ squareOrder p * (H / p^2 + 1) := by
  classical
  let A := S.filter (activeShift r p)
  let B := range (squareOrder p) ×ˢ range (H / p^2 + 1)
  let i (s : ℕ) := if h : activeShift r p s then h.choose else 0
  have hi (s : ℕ) (h : s ∈ A) : 2^(i s) + s ≡ r p [MOD p^2] := by
    have ha := (mem_filter.mp h).2
    simpa only [i, dite_eq_left ha] using ha.choose_spec
  let F (s : ℕ) := (i s % squareOrder p, s / p^2)
  have hiB : A.card ≤ B.card := by
    refine card_le_card_of_injOn F ?_ ?_
    · intro s h
      have hl := mem_range.mp (hs (mem_filter.mp h).1)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (squareOrder_pos hp.1 hp.2.1)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le))⟩
    · intro s h t ht he
      have heq : i s ≡ i t [MOD squareOrder p] := congrArg Prod.fst he
      have he2 : s / p^2 = t / p^2 := congrArg Prod.snd he
      have hpow := (pow_two_modEq_iff hp.1 hp.2.1 _ _).mpr heq
      have he1 : s % (p^2) = t % (p^2) :=
        Nat.ModEq.add_left_cancel hpow ((hi s h).trans (hi t ht).symm)
      have hd := Nat.mod_add_div s (p^2)
      rw [he1, he2, Nat.mod_add_div] at hd
      exact hd.symm
  simpa only [B, card_product, card_range] using hiB

private theorem slice_upper (P : Finset ℕ) (r : ℕ → ℕ)
    {S : Finset ℕ} {H Y : ℕ} (hs : S ⊆ range H)
    (hy : ∀ p : ℕ, 100000 < p → H / p^2 * p^2 ≤ Y) :
    (∑ s ∈ S, sliceMass P r s) ≤ ((moreW P).card : ℚ) + (Y : ℚ) / 100000 := by
  classical
  have ht := reciprocal_squares (moreW P) 100000 (by decide)
    (fun _ h => (large_moreW h).2)
  norm_num only [Nat.cast_ofNat] at ht
  calc
    _ = ∑ p ∈ moreW P, ∑ _s ∈ S.filter (activeShift r p), 1 / (squareOrder p : ℚ) := by
      simp only [sliceMass, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ p ∈ moreW P, (1 + (Y : ℚ) * (1 / (p : ℚ)^2)) := by
      apply sum_le_sum
      intro p hm
      obtain ⟨hp, hx⟩ := large_moreW hm
      have ho : (0 : ℚ) < squareOrder p := by exact_mod_cast squareOrder_pos hp.1 hp.2.1
      have hpos : (0 : ℚ) < p := by exact_mod_cast hp.1.pos
      have hc := active_card hp r hs
      have hd : ((H / p^2 : ℕ) : ℚ) * (p : ℚ)^2 ≤ (Y : ℚ) := by
        exact_mod_cast hy p hx
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      have hcr : ((S.filter (activeShift r p)).card : ℚ) ≤
          (squareOrder p : ℚ) * (((H / p^2 : ℕ) : ℚ) + 1) := by exact_mod_cast hc
      rw [div_le_iff₀ ho, mul_comm _ (squareOrder p : ℚ)]
      refine hcr.trans (mul_le_mul_of_nonneg_left ?_ ho.le)
      rw [add_comm, ← mul_div_assoc, mul_one]
      exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr hd) _
    _ = ((moreW P).card : ℚ) + (Y : ℚ) * (∑ p ∈ moreW P, 1 / (p : ℚ)^2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg Y)
      linarith


/-- A bound for any nonempty family S of sparse shifts below H.
The cost proportional to H uses the reciprocal squares above 100000. -/
theorem sparse_shift_count {P : Finset ℕ} {r : ℕ → ℕ} {k H : ℕ} {S : Finset ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) (hn : S.Nonempty)
    (hs : S ⊆ range H) (hw : ∀ s ∈ S, sparseShift k s) :
    (66368 : ℚ) * S.card < 100000 * ((moreW P).card : ℚ) + H := by
  have hl : (∑ _s ∈ S, (66368 : ℚ) / 100000) < ∑ s ∈ S, sliceMass P r s :=
    sum_lt_sum_of_nonempty hn fun s h => slice_lower hp hc (hw s h)
  rw [sum_const, nsmul_eq_mul] at hl
  linarith [slice_upper P r hs (Y := H) (fun p _ => Nat.div_mul_le_self H (p^2))]

/-- A cover for k+1 powers needs more than 0.66366 times 4^k
Wieferich primes above 100000. -/
theorem exponential_coverage_cost {P : Finset ℕ} {r : ℕ → ℕ} {k : ℕ}
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p) ∧
      66366 * 4^k < 100000 * W.card := by
  classical
  let H := 2^(2*k+1)
  let S := (range H).filter (sparseShift k)
  let f (s : ℕ) := H-1-s
  have hsub : range H ⊆ S ∪ S.image f := by
    intro s h
    have hs : s < H := mem_range.mp h
    rcases complementary_shifts k s hs with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨h, h1⟩)
    exact mem_union_right _ (mem_image.mpr ⟨f s,
      mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega), h2⟩, by dsimp [f]; omega⟩)
  have hH : H = 4^k * 2 := by
    dsimp [H]
    rw [pow_succ, pow_mul, show (2:ℕ)^2 = 4 by decide]
  have hS : 4^k ≤ S.card := by
    have h1 := card_le_card hsub
    rw [card_range] at h1
    have h2 := card_union_le S (S.image f)
    have h3 : (S.image f).card ≤ S.card := card_image_le
    omega
  have hn : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hS)
  have hl := sparse_shift_count hp hc hn (filter_subset _ _) (fun s h => (mem_filter.mp h).2)
  have hs : (4 : ℚ)^k ≤ S.card := by exact_mod_cast hS
  have hh : (H : ℚ) = 4^k * 2 := by exact_mod_cast hH
  refine ⟨moreW P, fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1, fun _ h => large_moreW h, ?_⟩
  have he : (66366 : ℚ) * 4^k < 100000 * ((moreW P).card : ℚ) := by linarith
  exact_mod_cast he


/-- Count sparse shifts in a block of binary words. We only need a lower bound. -/
theorem sparse_block_count (d k : ℕ) : ∃ S : Finset ℕ,
    S ⊆ range (2^d) ∧ (∀ s ∈ S, sparseShift k s) ∧
    S.card = ∑ j ∈ range (k+1), d.choose j := by
  have hzero (u : ℕ) : sparseShift u 0 :=
    ⟨0, Nat.zero_le u, fun _ => 0, by simp [powerSum]⟩
  induction d generalizing k with
  | zero =>
    refine ⟨{0}, by simp, by simpa using hzero k, ?_⟩
    simp [sum_range_succ', Nat.choose_zero_succ]
  | succ d ih =>
    cases k with
    | zero =>
      refine ⟨{0}, ?_, by simpa using hzero 0, by simp⟩
      exact singleton_subset_iff.mpr (mem_range.mpr (by positivity))
    | succ k =>
      obtain ⟨S, hs, hw, hn⟩ := ih (k+1)
      obtain ⟨T, ht, hv, hm⟩ := ih k
      let f (z : ℕ) := 2^d + z
      have hd : Disjoint S (T.image f) := by
        refine disjoint_left.mpr ?_
        intro z hz hz'
        obtain ⟨y, _, rfl⟩ := mem_image.mp hz'
        have h := mem_range.mp (hs hz)
        dsimp [f] at h
        omega
      refine ⟨S ∪ T.image f, ?_, ?_, ?_⟩
      · intro s h
        apply mem_range.mpr
        rw [pow_succ]
        rcases mem_union.mp h with h | h
        · have := mem_range.mp (hs h)
          omega
        obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        have := mem_range.mp (ht hz)
        dsimp [f]
        omega
      · intro s h
        rcases mem_union.mp h with h | h
        · exact hw s h
        obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        obtain ⟨i, hi, e, he⟩ := hv z hz
        exact ⟨i+1, by omega, Fin.cons d e, by rw [head_sum, he]⟩
      · have hf : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
        rw [card_union_of_disjoint hd, card_image_of_injective _ hf, hn, hm]
        rw [sum_range_succ' (fun j => (d+1).choose j)]
        simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
        rw [sum_range_succ' (fun j => d.choose j) (k+1)]
        simp only [Nat.choose_zero_right]
        omega

/-- For 33 or fewer bits there is no loss to the reciprocal-square tail.
The choice of 33 uses only the checked cutoff of 100000. -/
theorem binomial_coverage_cost {P : Finset ℕ} {r : ℕ → ℕ} {k d : ℕ} (hd : d ≤ 33)
    (hp : OddPrimes P) (hc : tupleCover (k+1) P r) :
    ∃ W ⊆ P, (∀ p ∈ W, Wieferich p ∧ 100000 < p) ∧
      66368 * (∑ j ∈ range (k+1), d.choose j) < 100000 * W.card := by
  classical
  obtain ⟨S, hs, hw, hn⟩ := sparse_block_count d k
  have hne : S.Nonempty := by
    apply card_pos.mp
    rw [hn, sum_range_succ', Nat.choose_zero_right]
    omega
  have hl : (∑ _s ∈ S, (66368 : ℚ) / 100000) < ∑ s ∈ S, sliceMass P r s :=
    sum_lt_sum_of_nonempty hne fun s h => slice_lower hp hc (hw s h)
  rw [sum_const, nsmul_eq_mul] at hl
  have hun (p : ℕ) (h : 100000 < p) : (2^d / p^2)*p^2 ≤ 0 := by
    have hl' : 2^d < p^2 := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
      (lt_of_lt_of_le (by decide : 2^33 < (100001 : ℕ)^2) (Nat.pow_le_pow_left h _))
    rw [Nat.div_eq_of_lt hl', zero_mul]
  have hle := slice_upper P r hs hun
  refine ⟨moreW P, fun _ h =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).1, fun _ h => large_moreW h, ?_⟩
  rw [← hn]
  have he : (66368 : ℚ) * S.card < 100000 * ((moreW P).card : ℚ) := by
    norm_num at hle
    linarith
  exact_mod_cast he

#print axioms complementary_shifts
#print axioms tuple_cover_mono
#print axioms sparse_shift_count
#print axioms exponential_coverage_cost
#print axioms sparse_block_count
#print axioms binomial_coverage_cost

end Erdos11
