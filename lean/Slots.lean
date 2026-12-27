module

public import Support
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Simultaneous saturation of prime-power positions

The site (q,k) means the k-th digit to base q (starting at 0).
On any nonempty choice of sites used by a minimal cover, strictly more
than the sum of q - 1 labels must meet the sites. We use Hall's theorem
and an elementary progression argument. No independence between the
orders attached to different labels is assumed.
-/

@[expose] public section

open Finset
namespace Erdos11

/-- The labels whose exponent moduli use one of a family of base-q digits. -/
noncomputable def touching (P : Finset ℕ) (Z : Finset (ℕ × ℕ)) : Finset ℕ :=
  P.filter fun p => ∃ z ∈ Z, z.1 ^ (z.2+1) ∣ squareOrder p

private theorem fresh_digit {ι : Type} {q : ℕ} (hq : q.Prime) (k a D : ℕ)
    (hD : q.Coprime D) (A : Finset ι) (ha : A.card < q) (b : ι → ℕ) :
    ∃ j, ∀ i ∈ A, ¬a + q^k * D * j ≡ b i [MOD q^(k+1)] := by
  classical
  let H (i : ι) := (range q).filter fun j => a + q^k * D * j ≡ b i [MOD q^(k+1)]
  have hc (i : ι) : (H i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have h := Nat.ModEq.add_left_cancel' a
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rw [pow_succ, mul_assoc, mul_assoc] at h
    have hxy : x ≡ y [MOD q] := Nat.ModEq.cancel_left_of_coprime hD
      (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hq.ne_zero) h)
    exact hxy.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  have hh : (A.biUnion H).card < (range q).card := by
    rw [card_range]
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun i _ => hc i))
    simpa using ha
  obtain ⟨j,hj,he⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨j,fun i hi h => he (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,h⟩⟩)⟩

/-- At each site reserve fewer than q values to avoid. The same witness still
works at every label not touched, up to translation by that label's period. -/
private theorem change_digits {ι : Type} (B : Finset ℕ) (hb : OddPrimes B)
    (a : ℕ) (b : ι → ℕ) (A : ℕ × ℕ → Finset ι) (Z : Finset (ℕ × ℕ))
    (hz : ∀ z ∈ Z, z.1.Prime)
    (hcap : ∀ z ∈ Z, (A z).card < z.1)
    (hfree : ∀ p ∈ B, ∀ z ∈ Z, ¬z.1^(z.2+1) ∣ squareOrder p) :
    ∃ n, (∀ p ∈ B, a ≡ n [MOD squareOrder p]) ∧
      ∀ z ∈ Z, ∀ i ∈ A z, ¬n ≡ b i [MOD z.1^(z.2+1)] := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases hd : Z.Nonempty
    · obtain ⟨⟨q,k⟩,hm,hmax⟩ := Z.exists_max_image Prod.snd hd
      have hq : q.Prime := hz _ hm
      let R := Z.erase (q,k)
      have hr : R ⊂ Z := erase_ssubset hm
      obtain ⟨y,hya,hy⟩ := ih R hr (fun z h => hz z (hr.1 h))
        (fun z h => hcap z (hr.1 h)) (fun p h z hz' => hfree p h z (hr.1 hz'))
      let part (p : ℕ) := squareOrder p / q ^ (squareOrder p).factorization q
      let D₁ := ∏ p ∈ B, part p
      let D₂ := ∏ z ∈ R with z.1 ≠ q, z.1 ^ (z.2+1)
      have hd1 : q.Coprime D₁ := by
        exact Nat.Coprime.prod_right fun p h =>
          Nat.coprime_ordCompl hq (squareOrder_pos (hb p h).1 (hb p h).2).ne'
      have hd2 : q.Coprime D₂ := by
        refine Nat.Coprime.prod_right fun z h => ?_
        obtain ⟨hm',hne⟩ := mem_filter.mp h
        exact ((Nat.coprime_primes hq (hz z (hr.1 hm'))).mpr (Ne.symm hne)).pow_right _
      let D := D₁ * D₂
      obtain ⟨j,hj⟩ := fresh_digit hq k y D (hd1.mul_right hd2) (A (q,k)) (hcap _ hm) b
      have hmj : y ≡ y + q ^ k * D * j [MOD q ^ k * D] :=
        Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
      refine ⟨_, fun p h => (hya p h).trans (hmj.of_dvd ?_), ?_⟩
      · have hv : (squareOrder p).factorization q ≤ k := by
          apply Nat.le_of_not_gt
          exact fun he => hfree p h _ hm
            ((hq.pow_dvd_iff_le_factorization (squareOrder_pos (hb p h).1 (hb p h).2).ne').mpr he)
        have hpart : part p ∣ D := (dvd_prod_of_mem part h).trans (dvd_mul_right D₁ D₂)
        exact (Nat.ordProj_mul_ordCompl_eq_self (squareOrder p) q) ▸
          Nat.mul_dvd_mul (pow_dvd_pow q hv) hpart
      · rintro ⟨r,l⟩ hrz i hi hmatch
        by_cases he : (r,l) = (q,k)
        · cases he
          exact hj i hi hmatch
        have hrl : (r,l) ∈ R := mem_erase.mpr ⟨he,hrz⟩
        apply hy _ hrl i hi
        refine (hmj.of_dvd ?_).trans hmatch
        change r^(l+1) ∣ q^k * D
        by_cases heq : r = q
        · subst r
          have hl : l ≤ k := hmax _ hrz
          have hne : l ≠ k := fun h => he (by rw [h])
          exact (pow_dvd_pow q (show l+1 ≤ k by omega)).trans (dvd_mul_right ..)
        · have hdiv : r^(l+1) ∣ D₂ :=
            dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 ^ (z.2+1)) (mem_filter.mpr ⟨hrl,heq⟩)
          exact hdiv.trans ((dvd_mul_left D₂ D₁).trans (dvd_mul_left ..))
    · exact ⟨a,fun _ _ => Nat.ModEq.refl _,fun z h => (hd ⟨z,h⟩).elim⟩

private abbrev Site := ℕ × ℕ
private abbrev Ticket := Σ _ : Site, ℕ

private theorem assign_sites {P : Finset ℕ} {Z : Finset Site}
    (hsmall : (touching P Z).card ≤ ∑ z ∈ Z, (z.1-1))
    (hmin : ∀ R ⊂ Z, (∑ z ∈ R, (z.1-1)) ≤ (touching P R).card) :
    ∃ f : ↥(touching P Z) → Ticket, Function.Injective f ∧
      ∀ p, (f p).1 ∈ Z ∧ (f p).2 < (f p).1.1-1 ∧
        (f p).1.1 ^ ((f p).1.2+1) ∣ squareOrder p.val := by
  classical
  let L := touching P Z
  let edge (z : Site) (p : ℕ) := z.1 ^ (z.2+1) ∣ squareOrder p
  let slots (z : Site) := range (z.1-1)
  let T (p : ↥L) : Finset Ticket := (Z.filter (fun z => edge z p)).sigma slots
  have cond (S : Finset ↥L) : S.card ≤ (S.biUnion T).card := by
    by_cases hS : S.Nonempty
    · let W := Z.filter fun z => ∃ p ∈ S, edge z p
      have hw : W ⊆ Z := filter_subset ..
      have hw' : W.Nonempty := by
        obtain ⟨p,hp⟩ := hS
        obtain ⟨z,hz,h⟩ := (mem_filter.mp p.property).2
        exact ⟨z,mem_filter.mpr ⟨hz,p,hp,h⟩⟩
      have hsum := hmin (Z \ W) (sdiff_ssubset hw hw')
      let R := S.image Subtype.val
      have hr : R.card = S.card := card_image_of_injective _ Subtype.val_injective
      have hd : Disjoint R (touching P (Z \ W)) := by
        apply disjoint_left.mpr
        intro i hi hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        obtain ⟨z,hz,h⟩ := (mem_filter.mp hj).2
        exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,p,hp,h⟩)
      have hu : R ∪ touching P (Z \ W) ⊆ touching P Z := by
        intro i hi
        rcases mem_union.mp hi with h|h
        · obtain ⟨p,_,rfl⟩ := mem_image.mp h
          exact p.property
        · obtain ⟨hp,z,hz,he⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hp,z,(mem_sdiff.mp hz).1,he⟩
      have hb := (card_le_card hu).trans hsmall
      rw [card_union_of_disjoint hd,hr,← sum_sdiff hw] at hb
      have hsub : W.sigma slots ⊆ S.biUnion T := by
        rintro ⟨z,k⟩ h
        obtain ⟨hz,hk⟩ := mem_sigma.mp h
        obtain ⟨hz',p,hp,he⟩ := mem_filter.mp hz
        exact mem_biUnion.mpr ⟨p,hp,mem_sigma.mpr ⟨mem_filter.mpr ⟨hz',he⟩,hk⟩⟩
      refine le_trans ?_ (card_le_card hsub)
      rw [card_sigma]
      simp only [slots,card_range]
      omega
    · rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
      exact Nat.zero_le _
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp cond
  refine ⟨f,hf,fun p => ?_⟩
  obtain ⟨h,h'⟩ := mem_sigma.mp (hm p)
  exact ⟨(mem_filter.mp h).1,mem_range.mp h',(mem_filter.mp h).2⟩

/-- Each indispensable label admits a line with a private point. -/
private def linesAt (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∃ (a : ℕ) (c : ℕ → ℕ), ∀ j, ∃ q ∈ P, j ≡ c q [MOD squareOrder q] ∧
    (a ≡ j [MOD squareOrder q] → q = p)

private theorem saturation_lines {P : Finset ℕ} (hp : OddPrimes P)
    (hc : linesAt P) (Z : Finset (ℕ × ℕ)) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p) :
    (∑ z ∈ Z, (z.1-1)) < (touching P Z).card := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_contra! hsmall
    have hmin (R : Finset Site) (hr : R ⊂ Z) :
        (∑ z ∈ R, (z.1-1)) ≤ (touching P R).card := by
      by_cases he : R.Nonempty
      · exact (ih R hr he (fun z h => hz z (hr.1 h))).le
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
        exact Nat.zero_le _
    obtain ⟨f,hf,he⟩ := assign_sites hsmall hmin
    let L := touching P Z
    let B := P \ L
    have hne' : L.Nonempty := by
      obtain ⟨z,hz'⟩ := hne
      obtain ⟨p,hp',hd⟩ := (hz z hz').2
      exact ⟨p,mem_filter.mpr ⟨hp',z,hz',hd⟩⟩
    have hB : B ⊂ P := sdiff_ssubset (filter_subset ..) hne'
    obtain ⟨r,hr⟩ := hne'
    obtain ⟨a,c,ha⟩ := hc r (mem_filter.mp hr).1
    let F (z : Site) := (univ : Finset ↥L).filter fun p => (f p).1 = z
    have hcap (z : Site) (hm : z ∈ Z) : (F z).card < z.1 := by
      have hle : (F z).card ≤ (range (z.1-1)).card := by
        apply card_le_card_of_injOn fun i => (f i).2
        · intro p h
          apply mem_range.mpr
          rw [← (mem_filter.mp h).2]
          exact (he p).2.1
        · intro p h q h' heq
          apply hf
          exact Sigma.ext ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
            (heq_of_eq heq)
      rw [card_range] at hle
      exact hle.trans_lt (Nat.sub_lt (hz z hm).1.pos Nat.one_pos)
    have hfree (p : ℕ) (h : p ∈ B) (z : Site) (hm : z ∈ Z) :
        ¬z.1^(z.2+1) ∣ squareOrder p :=
      fun hd => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hB.1 h,z,hm,hd⟩)
    obtain ⟨n,hn,hn'⟩ := change_digits B (fun p h => hp p (hB.1 h)) a
      (fun i : ↥L => c i.val) F Z (fun z h => (hz z h).1) hcap hfree
    obtain ⟨p,hm,hmatch,hprivate⟩ := ha n
    by_cases hl : p ∈ L
    · let i : ↥L := ⟨p,hl⟩
      exact hn' _ (he i).1 i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
        (hmatch.of_dvd (he i).2.2)
    · have hb : p ∈ B := mem_sdiff.mpr ⟨hm,hl⟩
      exact hl ((hprivate (hn p hb)).symm ▸ hr)

private theorem lines_single {P : Finset ℕ} {c : ℕ → ℕ}
    (hc : MinimalExponentCover P c) : linesAt P := by
  intro p h
  obtain ⟨a,ha⟩ := not_forall.mp (hc.2 _ (erase_ssubset h))
  refine ⟨a,c,fun j => ?_⟩
  obtain ⟨q,hq,he⟩ := hc.1 j
  exact ⟨q,hq,he,fun h' => by_contra fun hn =>
    ha ⟨q,mem_erase.mpr ⟨hn,hq⟩,h'.trans he⟩⟩

private theorem lines_tuple {P : Finset ℕ} {k : ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r) : linesAt P := by
  classical
  intro p h
  obtain ⟨e,he⟩ := not_forall.mp (hc.2 p h)
  let tail (i : Fin k) := e i.succ
  let s := powerSum tail
  have hs : powerSum e = 2 ^ e 0 + s := by rw [powerSum,Fin.sum_univ_succ]; rfl
  let active (q : ℕ) := ∃ j : ℕ, 2^j + s ≡ r q [MOD q^2]
  let c (q : ℕ) := if h : active q then h.choose else 0
  refine ⟨e 0,c,fun j => ?_⟩
  obtain ⟨q,hq,ha⟩ := hc.1 (Fin.cons j tail)
  rw [powerSum,Fin.sum_univ_succ] at ha
  simp only [Fin.cons_zero,Fin.cons_succ] at ha
  change 2^j + s ≡ r q [MOD q^2] at ha
  have hi : active q := ⟨j,ha⟩
  have hcr : 2^(c q) + s ≡ r q [MOD q^2] := by
    simpa only [c,dite_eq_left hi] using hi.choose_spec
  have hpow := pow_two_modEq_iff (hp q hq).1 (hp q hq).2
  refine ⟨q,hq,(hpow _ _).mp (Nat.ModEq.add_right_cancel' s (ha.trans hcr.symm)),?_⟩
  intro h'
  by_contra hn
  exact he ⟨q,mem_erase.mpr ⟨hn,hq⟩,hs.symm ▸ (((hpow _ _).mpr h').add_right s).trans ha⟩

/-- Every nonempty selection of prime-power positions used by a minimal exponent
cover touches strictly more labels than the sum of their capacities q - 1. -/
theorem simultaneous_saturation {P : Finset ℕ} {c : ℕ → ℕ} (hp : OddPrimes P)
    (hc : MinimalExponentCover P c) (Z : Finset (ℕ × ℕ)) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p) :
    (∑ z ∈ Z, (z.1-1)) < (touching P Z).card :=
  saturation_lines hp (lines_single hc) Z hne hz

/-- The simultaneous constraint is independent of the positive number of powers. -/
theorem tuple_saturation {P : Finset ℕ} {k : ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : minimalTupleCover (k+1) P r) (Z : Finset (ℕ × ℕ)) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, z.1.Prime ∧ ∃ p ∈ P, z.1^(z.2+1) ∣ squareOrder p) :
    (∑ z ∈ Z, (z.1-1)) < (touching P Z).card :=
  saturation_lines hp (lines_tuple hp hc) Z hne hz

open scoped Classical in
private theorem mass_lines {P : Finset ℕ} (hp : OddPrimes P) (hc : linesAt P)
    (hne : P.Nonempty) :
    (∑ p ∈ P with ¬Wieferich p, (p-2)) < (P.filter Wieferich).card := by
  classical
  let S := P.filter fun p => ¬Wieferich p
  have hmass : (∑ p ∈ S, (p-1)) < P.card := by
    by_cases he : S.Nonempty
    · let Z := S.image fun p => (p,0)
      have hz (z : ℕ × ℕ) (h : z ∈ Z) :
          z.1.Prime ∧ ∃ p ∈ P, z.1 ^ (z.2+1) ∣ squareOrder p := by
        obtain ⟨p,hp',rfl⟩ := mem_image.mp h
        obtain ⟨hm,hw⟩ := mem_filter.mp hp'
        refine ⟨(hp p hm).1,p,hm,?_⟩
        rw [Nat.zero_add,pow_one]
        exact by_contra fun h => hw ((wieferich_iff (hp p hm).1 (hp p hm).2).mpr h)
      have hlt := (saturation_lines hp hc Z (he.image _) hz).trans_le
        (card_le_card (filter_subset _ _ : touching P Z ⊆ P))
      dsimp only [Z] at hlt
      rw [sum_image (fun x _ y _ heq => congrArg Prod.fst heq)] at hlt
      exact hlt
    · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
      exact card_pos.mpr hne
  have he : (∑ p ∈ S, (p-1)) = (∑ p ∈ S, (p-2)) + S.card := by
    rw [← show ∑ _p ∈ S, 1 = S.card by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro p h
    have := (hp p (mem_filter.mp h).1).1.one_lt
    omega
  have hcard : (P.filter Wieferich).card + S.card = P.card :=
    card_filter_add_card_filter_not _
  rw [he,← hcard] at hmass
  exact Nat.lt_of_add_lt_add_right hmass

open scoped Classical in
/-- Ordinary labels have a total cost in p - 2 bounded by the number of
Wieferich labels in any minimal one-power cover. -/
theorem ordinary_budget {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) :
    (∑ p ∈ P with ¬Wieferich p, (p-2)) < (P.filter Wieferich).card := by
  obtain ⟨p,h,_⟩ := hc.1 0
  exact mass_lines hp (lines_single hc) ⟨p,h⟩

open scoped Classical in
/-- The same budget holds for every positive number of summands. -/
theorem tuple_ordinary_budget {P : Finset ℕ} {k : ℕ} {r : ℕ → ℕ}
    (hp : OddPrimes P) (hc : minimalTupleCover (k+1) P r) :
    (∑ p ∈ P with ¬Wieferich p, (p-2)) < (P.filter Wieferich).card := by
  obtain ⟨p,h,_⟩ := hc.1 (fun _ => 0)
  exact mass_lines hp (lines_tuple hp hc) ⟨p,h⟩

end Erdos11

#print axioms Erdos11.simultaneous_saturation
#print axioms Erdos11.tuple_saturation
#print axioms Erdos11.ordinary_budget
#print axioms Erdos11.tuple_ordinary_budget
