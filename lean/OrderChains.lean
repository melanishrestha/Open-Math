module

public import Orders
public import Pairs

@[expose] public section

open Finset
namespace Erdos11

variable {ι : Type*}

def PeriodChain (P : Finset ι) (t : ι → ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, t p ∣ t q ∨ t q ∣ t p

noncomputable def periodGap (P : Finset ι) (t c : ι → ℕ) : ℚ :=
  ((range (P.lcm t) \ P.biUnion (fun p =>
    (range (P.lcm t)).filter fun j => j ≡ c p [MOD t p])).card : ℚ) / P.lcm t

private theorem period_class_card {D t : ℕ} (ht : 0 < t) (hd : t ∣ D) (r : ℕ) :
    (((range D).filter fun j => j ≡ r [MOD t]).card : ℚ) = (D : ℚ) * (1 / t) := by
  have he : ((range D).filter fun j => j ≡ r [MOD t]).card = D / t := by
    rw [← card_range (D / t)]
    refine card_nbij' (fun i => i/t) (fun k => r%t+t*k) ?_ ?_ ?_ ?_
    · intro i h
      change i/t ∈ range (D/t)
      rw [mem_range, Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hd]
      exact mem_range.mp (mem_filter.mp h).1
    · intro k h
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_,?_⟩
      · calc
          _ < t+t*k := Nat.add_lt_add_right (Nat.mod_lt r ht) _
          _ = t*(k+1) := by rw [Nat.mul_succ, add_comm]
          _ ≤ t*(D/t) := Nat.mul_le_mul_left _ (mem_range.mp h)
          _ = D := Nat.mul_div_cancel' hd
      · change (r%t+t*k)%t = r%t
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    · intro i h
      have hm : i%t = r%t := (mem_filter.mp h).2
      change r%t+t*(i/t) = i
      rw [← hm, Nat.mod_add_div]
    · intro k _
      change (r%t+t*k)/t = k
      rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (Nat.mod_lt r ht), zero_add]
  rw [he, ← mul_div_assoc, mul_one, eq_div_iff (by exact_mod_cast ht.ne')]
  exact_mod_cast Nat.div_mul_cancel hd

private def SeparatedClasses (P : Finset ι) (t c : ι → ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ j : ℕ, j ≡ c p [MOD t p] → ¬j ≡ c q [MOD t q]

private theorem chain_choice {P : Finset ι} {t : ι → ℕ} (h : PeriodChain P t)
    (ht : ∀ p ∈ P, 0 < t p) :
    ∃ c : ι → ℕ, (∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p]) ∨ SeparatedClasses P t c := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he | hn
    · subst P
      exact ⟨fun _ => 0, Or.inr (by simp [SeparatedClasses])⟩
    obtain ⟨a,ha,hmax⟩ := exists_max_image P t hn
    have hsub := erase_subset a P
    obtain ⟨c,hc₀⟩ := ih (P.erase a) (erase_ssubset ha)
      (fun p hp q hq => h p (hsub hp) q (hsub hq)) (fun p hp => ht p (hsub hp))
    by_cases hc : ∀ j : ℕ, ∃ p ∈ P.erase a, j ≡ c p [MOD t p]
    · refine ⟨c, Or.inl fun j => ?_⟩
      obtain ⟨p,hp,hm⟩ := hc j
      exact ⟨p,hsub hp,hm⟩
    have hs := hc₀.resolve_left hc
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    have fresh (q : ι) (hq : q ∈ P) (hne : q ≠ a) (j : ℕ)
        (hj : j ≡ i [MOD t a]) (hm : j ≡ c q [MOD t q]) : False := by
      have hd : t q ∣ t a := by
        rcases h q hq a ha with hd | hd
        · exact hd
        rw [le_antisymm (hmax q hq) (Nat.le_of_dvd (ht q hq) hd)]
      exact hi q (mem_erase.mpr ⟨hne,hq⟩) ((hj.symm.of_dvd hd).trans hm)
    refine ⟨Function.update c a i, Or.inr ?_⟩
    intro p hp q hq hne j hj hm
    by_cases he : p = a
    · subst p
      rw [Function.update_self] at hj
      rw [Function.update_of_ne hne.symm] at hm
      exact fresh q hq hne.symm j hj hm
    rw [Function.update_of_ne he] at hj
    by_cases he' : q = a
    · subst q
      rw [Function.update_self] at hm
      exact fresh p hp he j hm hj
    rw [Function.update_of_ne he'] at hm
    exact hs p (mem_erase.mpr ⟨he,hp⟩) q (mem_erase.mpr ⟨he',hq⟩) hne j hj hm

private theorem period_gap_estimates {P : Finset ι} {t : ι → ℕ}
    (ht : ∀ p ∈ P, 0 < t p) (c : ι → ℕ) :
    max 0 (1 - ∑ p ∈ P, 1 / (t p : ℚ)) ≤ periodGap P t c ∧
      (SeparatedClasses P t c → periodGap P t c = 1 - ∑ p ∈ P, 1 / (t p : ℚ)) := by
  let D := P.lcm t
  let F := fun p => (range D).filter fun j => j ≡ c p [MOD t p]
  have hd : (0:ℚ) < D := by
    exact_mod_cast Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun p hp => (ht p hp).ne')
  have sub : P.biUnion F ⊆ range D := by
    intro i h
    obtain ⟨p, _, hf⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hf).1
  have hg : periodGap P t c * D + (P.biUnion F).card = (D:ℚ) := by
    change (((range D \ P.biUnion F).card : ℚ) / D) * D + _ = _
    rw [div_mul_cancel₀ _ hd.ne']
    exact_mod_cast (card_sdiff_add_card_eq_card sub).trans (card_range D)
  have he : ((∑ p ∈ P, (F p).card : ℕ) : ℚ) = (D : ℚ) * (∑ p ∈ P, 1 / (t p : ℚ)) := by
    rw [Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun p hp => period_class_card (ht p hp) (dvd_lcm (f := t) hp) _
  constructor
  · refine max_le (by unfold periodGap; positivity) ?_
    have hu : ((P.biUnion F).card : ℚ) ≤ ((∑ p ∈ P, (F p).card : ℕ) : ℚ) := by
      exact_mod_cast card_biUnion_le
    apply le_of_mul_le_mul_right _ hd
    linarith
  intro hs
  have hu : (P.biUnion F).card = ∑ p ∈ P, (F p).card := by
    refine card_biUnion ?_
    intro p hp q hq hne
    exact disjoint_left.mpr fun j hj hq' =>
      hs p hp q hq hne j (mem_filter.mp hj).2 (mem_filter.mp hq').2
  rw [hu, he] at hg
  apply mul_right_cancel₀ hd.ne'
  linarith

theorem periodGap_zero_iff {P : Finset ι} {t : ι → ℕ}
    (ht : ∀ p ∈ P, 0 < t p) (c : ι → ℕ) :
    periodGap P t c = 0 ↔ ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p] := by
  let D := P.lcm t
  have hd : 0 < D := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun p hp => (ht p hp).ne')
  have hd' : (D : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold periodGap
  rw [div_eq_zero_iff, or_iff_left hd', Nat.cast_eq_zero, card_eq_zero, sdiff_eq_empty_iff_subset]
  constructor
  · intro h j
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp (h (mem_range.mpr (Nat.mod_lt j hd)))
    exact ⟨p,hp,((Nat.mod_modEq j D).symm.of_dvd (dvd_lcm (f := t) hp)).trans
      (mem_filter.mp hm).2⟩
  intro h j hj
  obtain ⟨p,hp,hm⟩ := h j
  exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hj,hm⟩⟩

theorem PeriodChain.gap_min {P : Finset ι} {t : ι → ℕ} (h : PeriodChain P t)
    (ht : ∀ p ∈ P, 0 < t p) :
    ∃ c : ι → ℕ, periodGap P t c = max 0 (1 - ∑ p ∈ P, 1 / (t p : ℚ)) := by
  obtain ⟨c,hc⟩ := chain_choice h ht
  obtain ⟨hl,hs⟩ := period_gap_estimates ht c
  refine ⟨c, le_antisymm ?_ hl⟩
  rcases hc with hc | hc
  · rw [(periodGap_zero_iff ht c).mpr hc]
    exact le_max_left _ _
  rw [hs hc]
  exact le_max_right _ _

theorem PeriodChain.cover_iff {P : Finset ι} {t : ι → ℕ} (h : PeriodChain P t)
    (ht : ∀ p ∈ P, 0 < t p) :
    (∃ c : ι → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p]) ↔ 1 ≤ ∑ p ∈ P, 1 / (t p : ℚ) := by
  constructor
  · rintro ⟨c,hc⟩
    exact sub_nonpos.mp ((le_max_right ..).trans
      ((period_gap_estimates ht c).1.trans_eq ((periodGap_zero_iff ht c).mpr hc)))
  intro hm
  obtain ⟨c,hc⟩ := h.gap_min ht
  exact ⟨c,(periodGap_zero_iff ht c).mp (hc.trans (max_eq_left (sub_nonpos.mpr hm)))⟩

def OrderChain (P : Finset ℕ) : Prop := PeriodChain P squareOrder

theorem OrderChain.gap_min {P : Finset ℕ} (h : OrderChain P) (hp : OddPrimes P) :
    ∃ c, gap P c = max 0 (1 - ∑ p ∈ P, 1 / (squareOrder p : ℚ)) :=
  PeriodChain.gap_min h fun p hq => squareOrder_pos (hp p hq).1 (hp p hq).2

theorem OrderChain.cover_iff {P : Finset ℕ} (h : OrderChain P) (hp : OddPrimes P) :
    (∃ c, ExponentCover P c) ↔ 1 ≤ ∑ p ∈ P, 1 / (squareOrder p : ℚ) :=
  PeriodChain.cover_iff h fun p hq => squareOrder_pos (hp p hq).1 (hp p hq).2

end Erdos11

#print axioms Erdos11.periodGap_zero_iff
#print axioms Erdos11.PeriodChain.gap_min
#print axioms Erdos11.PeriodChain.cover_iff
#print axioms Erdos11.OrderChain.gap_min
#print axioms Erdos11.OrderChain.cover_iff
end

@[expose] public section

open Finset
namespace Erdos11

variable {ι : Type*}

private theorem projection_rank {P : Finset ι} (t : ι → ℕ) :
    ∃ k : ι → ℕ, ∀ a : ℕ, ∀ i < (P.filter fun p => t p = a).card,
      ∃ p ∈ P, t p = a ∧ k p = i := by
  classical
  let F := fun a => P.filter fun p => t p = a
  have rank (p : ι) (hp : p ∈ P) : p ∈ F (t p) := mem_filter.mpr ⟨hp,rfl⟩
  let k := fun p => if h : p ∈ P then ((F (t p)).equivFin ⟨p,rank p h⟩).val else 0
  refine ⟨k, ?_⟩
  intro a i hi
  let x : ↥(F a) := (F a).equivFin.symm ⟨i,hi⟩
  have hp := (mem_filter.mp x.property).1
  have ht := (mem_filter.mp x.property).2
  refine ⟨x.val,hp,ht,?_⟩
  dsimp only [k]
  rw [dite_eq_left hp]
  have he : ∀ b (hb : x.val ∈ F b), b = a → ((F b).equivFin ⟨x.val,hb⟩).val = i := by
    rintro b hb rfl
    change ((F b).equivFin x).val = i
    simp [x]
  exact he _ _ ht

private theorem project_slot {a d m : ℕ} (ha : 0 < a) (hd : d ∣ a) (j : ℕ)
    (c : ℕ → ℕ) (i : ℕ) (hi : i < m / (a/d)) (hj : j ≡ c i [MOD d]) :
    ∃ k < m, j ≡ c (k / (a/d)) % d + d * (k % (a/d)) [MOD a] := by
  have hd' := Nat.pos_of_dvd_of_pos hd ha
  let b := a/d
  have he : b*d = a := Nat.div_mul_cancel hd
  have hl : j%a/d < b := (Nat.div_lt_iff_lt_mul hd').mpr ((Nat.mod_lt j ha).trans_eq he.symm)
  refine ⟨j%a/d + i*b, ?_, ?_⟩
  · calc
      _ < b+i*b := Nat.add_lt_add_right hl _
      _ = (i+1)*b := by rw [Nat.succ_mul, add_comm]
      _ ≤ (m/b)*b := Nat.mul_le_mul_right _ hi
      _ ≤ m := by rw [Nat.mul_comm]; exact Nat.mul_div_le m b
  · change j ≡ c ((j%a/d+i*b)/b) % d + d*((j%a/d+i*b)%b) [MOD a]
    rw [Nat.add_mul_div_right _ _ (Nat.zero_le _ |>.trans_lt hl), Nat.div_eq_of_lt hl, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    have hr : j%a%d = c i%d := (Nat.mod_mod_of_dvd j hd).trans hj
    rw [← hr, Nat.mod_add_div]
    exact (Nat.mod_modEq j a).symm

private theorem projected_cover {P : Finset ι} {t d : ℕ → ℕ} {e : ι → ℕ}
    (ht : ∀ a ∈ P.image e, 0 < a) (hd : ∀ a ∈ P.image e, d a ∣ a)
    (hm : ∀ a ∈ P.image e, t a = (P.filter fun p => e p = a).card / (a/d a))
    (hc : ∃ c : (Σ _ : ℕ, ℕ) → ℕ, ∀ j : ℕ,
      ∃ z ∈ (P.image e).sigma (fun a => range (t a)), j ≡ c z [MOD d z.1]) :
    ∃ c : ι → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD e p] := by
  obtain ⟨k,hk⟩ := projection_rank (P := P) e
  obtain ⟨c,hc⟩ := hc
  let f := fun a i => c ⟨a,i/(a/d a)⟩ % d a + d a * (i % (a/d a))
  refine ⟨fun p => f (e p) (k p), ?_⟩
  intro j
  obtain ⟨⟨a,i⟩,hz,hj⟩ := hc j
  obtain ⟨ha,hi⟩ := mem_sigma.mp hz
  have hi' : i < t a := mem_range.mp hi
  rw [hm a ha] at hi'
  obtain ⟨u,hu,hf⟩ := project_slot (ht a ha) (hd a ha) j (fun l => c ⟨a,l⟩) i hi' hj
  obtain ⟨p,hp,he,hr⟩ := hk a u hu
  refine ⟨p,hp,?_⟩
  change j ≡ f (e p) (k p) [MOD e p]
  rw [he,hr]
  exact hf

private theorem projection_floor {a d : ℕ} (ha : 0 < a) (hd : d ∣ a) (m : ℕ) :
    m * (1 / (a:ℚ)) ≤ (m / (a/d) : ℕ) * (1 / (d:ℚ)) + 1 / (d:ℚ) := by
  have h₁ : (0:ℚ) < a := by exact_mod_cast ha
  have h₂ : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos hd ha
  have h₃ : 0 < a/d := Nat.div_pos (Nat.le_of_dvd ha hd) (Nat.pos_of_dvd_of_pos hd ha)
  have he : m*d ≤ a*(m/(a/d)+1) := by
    calc
      _ ≤ (a/d)*(m/(a/d)+1)*d := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ m h₃).le
      _ = _ := by rw [Nat.mul_right_comm, Nat.div_mul_cancel hd]
  rw [← add_one_mul, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ h₁ h₂, mul_comm _ (a : ℚ)]
  exact_mod_cast he

theorem chain_projection_mass {P : Finset ι} {d : ℕ → ℕ}
    {t : ι → ℕ} (ht : ∀ p ∈ P, 0 < t p)
    (hd : ∀ a ∈ P.image t, d a ∣ a)
    (h : PeriodChain (P.image t) d)
    (hc : ¬∃ c : ι → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p]) :
    ∑ p ∈ P, 1 / (t p : ℚ) < 1 + ∑ a ∈ P.image t, 1 / (d a : ℚ) := by
  let A := P.image t
  let m := fun a => (P.filter fun p => t p = a).card
  let b := fun a => m a / (a/d a)
  let B : Finset (Σ _ : ℕ, ℕ) := A.sigma fun a => range (b a)
  have ha : ∀ a ∈ A, 0 < a := by
    intro a hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    exact ht p hp
  have hf : PeriodChain B (fun z => d z.1) :=
    fun x hx y hy => h _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hy).1
  have he : ∀ z ∈ B, 0 < d z.1 := fun z hz =>
    Nat.pos_of_dvd_of_pos (hd _ (mem_sigma.mp hz).1) (ha _ (mem_sigma.mp hz).1)
  have hb : ∑ z ∈ B, 1 / (d z.1 : ℚ) < 1 := by
    by_contra! hh
    exact hc (projected_cover ha hd (fun _ _ => rfl) ((hf.cover_iff he).mpr hh))
  dsimp only [B] at hb
  rw [sum_sigma] at hb
  simp only [sum_const, card_range, nsmul_eq_mul] at hb
  apply lt_of_le_of_lt _ (add_lt_add_left hb (∑ a ∈ A, 1 / (d a : ℚ)))
  rw [← sum_add_distrib, ← sum_fiberwise_of_maps_to' (s := P) (t := A) (g := t)
    (fun p hp => mem_image_of_mem t hp) (fun a => 1 / (a:ℚ))]
  refine sum_le_sum fun a ah => ?_
  rw [sum_const, nsmul_eq_mul]
  exact projection_floor (ha a ah) (hd a ah) (m a)

private def carryCost (a : ℕ) : ℚ := ((a.minFac - 1 : ℕ) : ℚ) / a

private theorem carry_floor {a : ℕ} (ha : 0 < a) (m : ℕ) :
    m * (1 / (a:ℚ)) ≤ (m / (a/(a/a.minFac)) : ℕ) * (1 / ((a/a.minFac : ℕ):ℚ)) + carryCost a := by
  let q := a.minFac
  let b := a / q
  have hq : 0 < q := Nat.minFac_pos a
  have db : q * b = a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have hb : 0 < b := Nat.div_pos (Nat.minFac_le ha) hq
  have hd : a / b = q := by rw [← db, Nat.mul_div_cancel _ hb]
  change m * (1 / (a:ℚ)) ≤ (m / (a/b) : ℕ) * (1 / (b:ℚ)) + ((q-1 : ℕ):ℚ) / a
  rw [hd, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, ← db]
  have he : m ≤ q * (m/q) + (q-1) := by
    have := Nat.mod_lt m hq
    have := Nat.mod_add_div m q
    omega
  have ha' : (0 : ℚ) < q*b := by positivity
  rw [Nat.cast_mul, ← sub_le_iff_le_add, ← sub_div, div_le_div_iff₀ ha' (by positivity),
    ← mul_assoc _ (q:ℚ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add, mul_comm]
  exact_mod_cast he

private theorem no_unit_period {P : Finset ι} {t : ι → ℕ}
    (hc : ¬∃ c : ι → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p]) :
    ∀ p ∈ P, t p ≠ 1 := by
  intro p hp h
  apply hc
  exact ⟨fun _ => 0,fun j => ⟨p,hp,by simp [h, Nat.ModEq, Nat.mod_one]⟩⟩

private theorem carry_total {P : Finset ι} {t : ι → ℕ}
    (ht : ∀ p ∈ P, 0 < t p) (u : ℕ) :
    ∃ (B : Finset (Σ _ : ℕ, ℕ)) (d : ℕ → ℕ),
      (∀ a, d a = if a = u then a/a.minFac else a) ∧
      (∀ z ∈ B, z.1 ∈ P.image t) ∧
      (∑ p ∈ P, 1 / (t p : ℚ) ≤ ∑ z ∈ B, 1 / (d z.1 : ℚ) + carryCost u) ∧
      ((∃ c : (Σ _ : ℕ, ℕ) → ℕ, ∀ j : ℕ, ∃ z ∈ B, j ≡ c z [MOD d z.1]) →
        ∃ c : ι → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p]) := by
  let A := P.image t
  let m := fun a => (P.filter fun p => t p = a).card
  let d := fun a : ℕ => if a = u then a/a.minFac else a
  let b := fun a => m a / (a/d a)
  let B : Finset (Σ _ : ℕ, ℕ) := A.sigma fun a => range (b a)
  have ha : ∀ a ∈ A, 0 < a := by
    intro a hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    exact ht p hp
  have hd : ∀ a ∈ A, d a ∣ a := by
    intro a _
    dsimp only [d]
    split
    · exact Nat.div_dvd_of_dvd (Nat.minFac_dvd a)
    exact dvd_refl _
  refine ⟨B,d,fun _ => rfl,fun z hz => (mem_sigma.mp hz).1,?_,
    projected_cover ha hd (fun _ _ => rfl)⟩
  have hh : (∑ a ∈ A, if a = u then carryCost a else 0) ≤ carryCost u := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    unfold carryCost
    positivity
  dsimp only [B]
  rw [sum_sigma]
  simp only [sum_const, card_range, nsmul_eq_mul]
  apply le_trans _ (add_le_add_right hh _)
  rw [← sum_add_distrib, ← sum_fiberwise_of_maps_to' (s := P) (t := A) (g := t)
    (fun p hp => mem_image_of_mem t hp) (fun a => 1 / (a:ℚ))]
  refine sum_le_sum fun a ah => ?_
  rw [sum_const, nsmul_eq_mul]
  by_cases he : a = u
  · rw [ite_eq_left he]
    dsimp only [b, d]
    rw [ite_eq_left he]
    exact carry_floor (ha a ah) (m a)
  dsimp only [b,d]
  rw [ite_eq_right he, ite_eq_right he, Nat.div_self (ha a ah), Nat.div_one, add_zero]

private theorem carry_induction (T : Finset ℕ) (hl : ∀ a ∈ T, 1 < a)
    (hs : ∀ a ∈ T, ∀ b : ℕ, 1 < b → b ∣ a → b ∈ T) :
    ∀ {α : Type} (P : Finset α) (t : α → ℕ), (∀ p ∈ P, t p ∈ T) →
      (¬∃ c : α → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p]) →
      ∑ p ∈ P, 1 / (t p : ℚ) ≤ ∑ a ∈ T, carryCost a := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro α P t ht _
    have he : P = ∅ := eq_empty_of_forall_notMem fun p hp => notMem_empty _ (ht p hp)
    simp [he]
  | insert u T hmax ih =>
    intro α P t ht hc
    have hu : u ∉ T := fun h => lt_irrefl _ (hmax u h)
    have hp : ∀ p ∈ P, 0 < t p := fun p h => Nat.zero_lt_of_lt (hl _ (ht p h))
    obtain ⟨B,d,hd,hb,hw,hc'⟩ := carry_total hp u
    have hno := mt hc' hc
    have hsub : ∀ a ∈ T, ∀ b : ℕ, 1 < b → b ∣ a → b ∈ T := by
      intro a ha b hb hba
      have hba' := Nat.le_of_dvd (Nat.zero_lt_of_lt (hl a (mem_insert_of_mem ha))) hba
      exact (mem_insert.mp (hs a (mem_insert_of_mem ha) b hb hba)).resolve_left
        (ne_of_lt (hba'.trans_lt (hmax _ ha)))
    have hm : ∀ z ∈ B, d z.1 ∈ T := by
      intro z hz
      have hza : z.1 ∈ insert u T := by
        obtain ⟨p,hp,he⟩ := mem_image.mp (hb z hz)
        exact he ▸ ht p hp
      have hzh := hl _ hza
      have hdv : d z.1 ∣ z.1 := by
        rw [hd]
        split
        · exact Nat.div_dvd_of_dvd (Nat.minFac_dvd _)
        exact dvd_refl _
      have hpos := Nat.pos_of_dvd_of_pos hdv (Nat.zero_lt_of_lt hzh)
      have hh : 1 < d z.1 :=
        Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hpos.ne',no_unit_period (t := fun z => d z.1) hno z hz⟩
      apply (mem_insert.mp (hs _ hza _ hh hdv)).resolve_left
      rw [hd]
      split
      · next he =>
        rw [← he]
        exact (Nat.div_lt_self (Nat.zero_lt_of_lt hzh) (Nat.minFac_prime hzh.ne').one_lt).ne
      · assumption
    rw [sum_insert hu, add_comm]
    exact hw.trans (add_le_add_left (ih (fun a h => hl a (mem_insert_of_mem h)) hsub B
      (fun z => d z.1) hm hno) _)

private theorem smooth_encoding {S : Finset ℕ} {a : ℕ}
    (hs : ∀ q ∈ S, Nat.Prime q) (ha : 0 < a) (ht : a.primeFactors ⊆ S) :
    a = ∏ q : S, q.val ^ a.factorization q.val := by
  change a = ∏ q ∈ S.attach, q.val ^ a.factorization q.val
  rw [prod_attach S (fun q => q ^ a.factorization q)]
  refine (Nat.prod_primeFactors_pow_factorization ha.ne').trans (prod_subset ht ?_)
  intro q hq hno
  have hh : ¬q ∣ a := fun h => hno (Nat.mem_primeFactors.mpr ⟨hs q hq,h,ha.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hh, pow_zero]

private theorem smooth_geometric {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ j ∈ range N, (1 / (p : ℚ))^j) ≤ p / ((p:ℚ)-1) := by
  have h : 1 < (p:ℚ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p:ℚ) := by linarith
  have h₁ : 1 / (p:ℚ) < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h₁)
  rw [geom_sum_mul_neg]
  have he : (p:ℚ) / (p-1) * (1 - 1/p) = 1 := by
    have : (p:ℚ)-1 ≠ 0 := by linarith
    field_simp
  rw [he]
  exact sub_le_self _ (by positivity)

private theorem smooth_reciprocals {S T : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (ht : ∀ a ∈ T, 0 < a ∧ a.primeFactors ⊆ S) :
    ∑ a ∈ T, 1 / (a:ℚ) ≤ ∏ p ∈ S, p / ((p:ℚ)-1) := by
  let f : ℕ → ↥S → ℕ := fun a p => a.factorization p.val
  let N := T.sup (fun a => S.sup fun p => a.factorization p) + 1
  let F := Fintype.piFinset fun _ : S => range N
  have sub : T.image f ⊆ F := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    refine Fintype.mem_piFinset.mpr fun p => mem_range.mpr ?_
    exact Nat.lt_succ_of_le ((le_sup (f := fun x => a.factorization x) p.property).trans
      (le_sup (f := fun a : ℕ => S.sup fun p => a.factorization p) ha))
  have hin : Set.InjOn f ↑T := by
    intro a ha b hb he
    have h := congrArg (fun e : ↥S → ℕ => ∏ p : S, p.val ^ e p) he
    exact (smooth_encoding hs (ht a ha).1 (ht a ha).2).trans
      (h.trans (smooth_encoding hs (ht b hb).1 (ht b hb).2).symm)
  let g := fun e : ↥S → ℕ => ∏ p : S, (1 / (p.val:ℚ)) ^ e p
  have hw (a : ℕ) (ha : a ∈ T) : 1 / (a:ℚ) = g (f a) := by
    have he := smooth_encoding hs (ht a ha).1 (ht a ha).2
    unfold g
    simp only [one_div, inv_pow]
    rw [prod_inv_distrib, inv_inj]
    exact_mod_cast he
  calc
    _ = ∑ e ∈ T.image f, g e := by rw [sum_image hin]; exact sum_congr rfl hw
    _ ≤ ∑ e ∈ F, g e := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      prod_nonneg fun _ _ => by positivity
    _ = ∏ p ∈ S, ∑ j ∈ range N, (1 / (p:ℚ))^j := by
      dsimp only [F,g]
      rw [sum_prod_piFinset (range N) (fun (p : S) (j : ℕ) => (1 / (p.val:ℚ))^j)]
      exact prod_attach S fun p => ∑ j ∈ range N, (1 / (p:ℚ))^j
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun p hp => smooth_geometric (hs p hp) N

private theorem min_factor_cost {S T : Finset ℕ} {q : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) (hq : q ∈ S)
    (ht : ∀ a ∈ T, 1 < a ∧ a.primeFactors ⊆ S ∧ a.minFac = q) :
    ∑ a ∈ T, carryCost a ≤ ∏ p ∈ S with q < p, p / ((p:ℚ)-1) := by
  let U := S.filter (q ≤ ·)
  let V := S.filter (q < ·)
  let f := fun a : ℕ => a / q
  have h₁ : 1 < (q:ℚ) := by exact_mod_cast (hs q hq).one_lt
  have hp : 0 < (q:ℚ) := by linarith
  have div (a : ℕ) (ha : a ∈ T) : q ∣ a := by
    rw [← (ht a ha).2.2]
    exact Nat.minFac_dvd _
  have eq (a : ℕ) (ha : a ∈ T) : q * f a = a := Nat.mul_div_cancel' (div a ha)
  have hin : Set.InjOn f ↑T := fun a ha b hb he =>
    (eq a ha).symm.trans ((congrArg (q * ·) he).trans (eq b hb))
  have hv : ∀ b ∈ T.image f, 0 < b ∧ b.primeFactors ⊆ U := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have ha' := Nat.zero_lt_of_lt (ht a ha).1
    have hsub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (div _ ha)) ha'.ne'
    refine ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (div a ha)) ha',?_⟩
    intro p ph
    have hpa := hsub ph
    have h := Nat.mem_primeFactors.mp hpa
    refine mem_filter.mpr ⟨(ht a ha).2.1 hpa,?_⟩
    rw [← (ht a ha).2.2]
    exact Nat.minFac_le_of_dvd h.1.two_le h.2.1
  have heu : U = insert q V := by
    ext p
    simp only [U,V,mem_filter,mem_insert]
    rcases eq_or_ne p q with rfl | h
    · simp [hq]
    simp only [h, false_or]
    exact and_congr_right fun _ => by omega
  have hh := smooth_reciprocals (S := U) (fun p h => hs p (mem_filter.mp h).1) hv
  let r : ℚ := (q-1 : ℚ) / q
  have hr : 0 < r := div_pos (by linarith) hp
  have hq' : q ∉ V := by simp [V]
  calc
    _ = r * ∑ b ∈ T.image f, 1 / (b:ℚ) := by
      rw [sum_image hin, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      unfold carryCost r
      rw [(ht a ha).2.2, Nat.cast_sub (hs q hq).one_lt.le, Nat.cast_one, div_mul_div_comm,
        mul_one, ← Nat.cast_mul, eq a ha]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hh hr.le).trans
      rw [heu,prod_insert hq',← mul_assoc]
      have hv' : r * (q / ((q:ℚ)-1)) = 1 := by
        have : (q:ℚ) - 1 ≠ 0 := by linarith
        unfold r
        field_simp
      rw [hv', one_mul]

noncomputable def smoothMassBound (S : Finset ℕ) : ℚ :=
  ∑ q ∈ S, ∏ p ∈ S with q < p, p / ((p:ℚ)-1)

private theorem cost_bound {S T : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (ht : ∀ a ∈ T, 1 < a ∧ a.primeFactors ⊆ S) :
    ∑ a ∈ T, carryCost a ≤ smoothMassBound S := by
  have hm : ∀ a ∈ T, a.minFac ∈ S := by
    intro a ha
    have h := (ht a ha).1
    exact (ht a ha).2 (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime h.ne',Nat.minFac_dvd _,(Nat.zero_lt_of_lt h).ne'⟩)
  rw [← sum_fiberwise_of_maps_to (s := T) (t := S) (g := Nat.minFac) hm]
  refine sum_le_sum fun q hq => min_factor_cost hs hq ?_
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  exact ⟨(ht a h₁).1,(ht a h₁).2,h₂⟩

private theorem count_smaller_primes {S : Finset ℕ} {q : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) (hmax : ∀ p ∈ S, p < q) :
    2 * S.card ≤ q := by
  have hh : S.card ≤ (range (q/2)).card := by
    refine card_le_card_of_injOn (fun p => (p-1)/2) ?_ ?_
    · intro p hp
      apply mem_range.mpr
      have := (hs p hp).two_le
      have := hmax p hp
      change (p-1)/2 < q/2
      omega
    · intro p hp r hr e
      have := (hs p hp).eq_two_or_odd
      have := (hs r hr).eq_two_or_odd
      have := (hs p hp).two_le
      have := (hs r hr).two_le
      dsimp only at e
      omega
  rw [card_range] at hh
  omega

theorem smoothMassBound_linear {S : Finset ℕ} (hne : S.Nonempty)
    (hs : ∀ q ∈ S, Nat.Prime q) :
    smoothMassBound S ≤ 2 * (S.card : ℚ) - 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp at hne
  | insert q S hmax ih =>
    have hq : q ∉ S := fun h => lt_irrefl _ (hmax q h)
    have hs' : ∀ p ∈ S, Nat.Prime p := fun p hp => hs p (mem_insert_of_mem hp)
    have hh : smoothMassBound (insert q S) = 1 + q / ((q:ℚ)-1) * smoothMassBound S := by
      have he : (insert q S).filter (q < ·) = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hm,hl⟩ := mem_filter.mp hp
        rcases mem_insert.mp hm with rfl | h
        · exact lt_irrefl _ hl
        exact (not_lt_of_ge (hmax p h).le) hl
      unfold smoothMassBound
      rw [sum_insert hq, he, prod_empty, mul_sum]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [filter_insert, ite_eq_left (hmax p hp), prod_insert]
      exact fun h => hq (mem_filter.mp h).1
    rw [hh, card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
    rcases S.eq_empty_or_nonempty with he | hn
    · subst S
      simp [smoothMassBound]
      norm_num
    have hq' : 1 < (q:ℚ) := by exact_mod_cast (hs q (mem_insert_self _ _)).one_lt
    have hge : 2 * (S.card : ℚ) ≤ q := by exact_mod_cast count_smaller_primes hs' hmax
    have hu := ih hn hs'
    have hpos : 0 ≤ (q:ℚ)/ (q - 1) := div_nonneg (by linarith) (by linarith)
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hu hpos) _).trans ?_
    rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0:ℚ) < q-1)]
    nlinarith

theorem smooth_period_mass {α : Type} {S : Finset ℕ} {P : Finset α} {t : α → ℕ}
    (hne : S.Nonempty) (hs : ∀ q ∈ S, Nat.Prime q) (ht : ∀ p ∈ P, 0 < t p)
    (hsmooth : ∀ p ∈ P, (t p).primeFactors ⊆ S)
    (hc : ¬∃ c : α → ℕ, ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD t p]) :
    ∑ p ∈ P, 1 / (t p : ℚ) < smoothMassBound S := by
  let M := P.sup t
  let T := (Icc 2 M).filter fun a => a.primeFactors ⊆ S
  have hl : ∀ a ∈ T, 1 < a := fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1
  have hsub : ∀ a ∈ T, ∀ b : ℕ, 1 < b → b ∣ a → b ∈ T := by
    intro a ha b hb hd
    obtain ⟨ha',hm⟩ := mem_filter.mp ha
    have hpos := Nat.zero_lt_of_lt (hl a ha)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,(Nat.le_of_dvd hpos hd).trans (mem_Icc.mp ha').2⟩,
      (Nat.primeFactors_mono hd hpos.ne').trans hm⟩
  have ht' : ∀ p ∈ P, t p ∈ T := by
    intro p hp
    have h : 1 < t p := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(ht p hp).ne',no_unit_period hc p hp⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h,le_sup (f := t) hp⟩,hsmooth p hp⟩
  apply lt_of_le_of_lt (carry_induction T hl hsub P t ht' hc)
  obtain ⟨q,hq⟩ := hne
  let n := q^(M+1)
  have hn : M+1 < n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hs q hq).two_le _)
  have hn' : 1 < n := by omega
  have hf : n.primeFactors ⊆ S := by
    rw [Nat.primeFactors_pow_succ, (hs q hq).primeFactors]
    exact singleton_subset_iff.mpr hq
  have hx : n ∉ T := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2
    omega
  have he : ∀ a ∈ insert n T, 1 < a ∧ a.primeFactors ⊆ S := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact ⟨hn',hf⟩
    exact ⟨hl _ h,(mem_filter.mp h).2⟩
  have hp : 0 < carryCost n := by
    have : 0 < n.minFac - 1 := Nat.sub_pos_of_lt (Nat.minFac_prime hn'.ne').one_lt
    have := Nat.zero_lt_of_lt hn'
    unfold carryCost
    positivity
  apply lt_of_lt_of_le _ (cost_bound hs he)
  rw [sum_insert hx]
  exact lt_add_of_pos_left _ hp

theorem smooth_order_mass {S P : Finset ℕ} (hne : S.Nonempty) (hs : ∀ q ∈ S, Nat.Prime q)
    (hp : OddPrimes P) (ht : ∀ p ∈ P, (squareOrder p).primeFactors ⊆ S)
    (hc : ¬∃ c, ExponentCover P c) :
    ∑ p ∈ P, 1 / (squareOrder p : ℚ) < 2 * (S.card : ℚ) - 1 :=
  (smooth_period_mass hne hs (fun p h => squareOrder_pos (hp p h).1 (hp p h).2) ht hc).trans_le
    (smoothMassBound_linear hne hs)

theorem smooth_order_summable {S : Finset ℕ} (hne : S.Nonempty) (hs : ∀ q ∈ S, Nat.Prime q)
    (hc : ¬∃ P, OddPrimes P ∧ ∃ c, ExponentCover P c) :
    Summable fun p => if (squareOrder p).primeFactors ⊆ S then orderReciprocal p else 0 := by
  apply summable_of_sum_le (c := 2 * (S.card : ℝ) - 1)
  · intro p
    dsimp only [orderReciprocal]
    split
    · split <;> positivity
    positivity
  intro A
  let P := A.filter fun p => (squareOrder p).primeFactors ⊆ S ∧ p.Prime ∧ Odd p
  have hp : OddPrimes P := fun p ph => (mem_filter.mp ph).2.2
  have ht : ∀ p ∈ P, (squareOrder p).primeFactors ⊆ S := fun p ph => (mem_filter.mp ph).2.1
  have he : ∑ p ∈ A, (if (squareOrder p).primeFactors ⊆ S then orderReciprocal p else 0) =
      ((∑ p ∈ P, 1 / (squareOrder p : ℚ) : ℚ) : ℝ) := by
    push_cast
    dsimp only [P]
    rw [sum_filter]
    exact sum_congr rfl fun p _ => by simp only [orderReciprocal, ite_and]
  rw [he]
  exact_mod_cast (smooth_order_mass hne hs hp ht (fun h => hc ⟨P,hp,h⟩)).le

end Erdos11

#print axioms Erdos11.chain_projection_mass
#print axioms Erdos11.smoothMassBound_linear
#print axioms Erdos11.smooth_period_mass
#print axioms Erdos11.smooth_order_mass
#print axioms Erdos11.smooth_order_summable
end

@[expose] public section
open Finset Filter
namespace Erdos11

def fermatLayer (j : ℕ) : Finset ℕ :=
  (2^(2^j)+1 : ℕ).primeFactors.filter fun p => p^2 ∣ 2^(2^j)+1

def fermatPrefix (J : ℕ) : Finset ℕ := (range J).biUnion fermatLayer

def fermatMass (J : ℕ) : ℚ := ∑ j ∈ range J, ((fermatLayer j).card : ℚ) / 2^(j+1)

theorem fermatLayer_iff {j p : ℕ} :
    p ∈ fermatLayer j ↔ p.Prime ∧ Odd p ∧ squareOrder p = 2^(j+1) := by
  rw [fermatLayer, mem_filter]
  constructor
  · rintro ⟨hf,hd⟩
    have hp := Nat.prime_of_mem_primeFactors hf
    have ho : Odd p := hp.odd_of_ne_two (by
      rintro rfl
      have h : 2 ∣ 2^(2^j) := dvd_pow_self _ (Nat.two_pow_pos _).ne'
      omega)
    have hm : (2 : ZMod (p^2))^(2^j) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    refine ⟨hp,ho,orderOf_eq_prime_pow ?_ ?_⟩
    · intro he
      rw [he] at hm
      have h : ((2:ℕ) : ZMod (p^2)) = 0 := by
        simpa only [Nat.cast_ofNat, one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp hm
      have h2 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((ZMod.natCast_eq_zero_iff _ _).mp h)
      exact hp.coprime_iff_not_dvd.mp ho.coprime_two_right h2
    · rw [pow_succ (2:ℕ) j, pow_mul, hm, neg_one_sq]
  · rintro ⟨hp,ho,ht⟩
    have hd : p^2 ∣ 2^(2^j)+1 := by
      apply Nat.modEq_zero_iff_dvd.mp
      change 2^(2^j)+2^0 ≡ 0 [MOD p^2]
      apply (pair_zero_iff_half_period hp ho).mpr
      exact ⟨2^j,by rw [ht,pow_succ' (2:ℕ) j],by rw [zero_add]⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hd,
      Nat.succ_ne_zero _⟩,hd⟩

#print axioms Erdos11.fermatLayer_iff

theorem fermatPrefix_spec {J p : ℕ} :
    p ∈ fermatPrefix J ↔ p.Prime ∧ Odd p ∧ ∃ j < J, squareOrder p = 2^(j+1) := by
  simp only [fermatPrefix, mem_biUnion, mem_range, fermatLayer_iff]
  constructor
  · rintro ⟨j,hj,hp,ho,he⟩
    exact ⟨hp,ho,j,hj,he⟩
  · rintro ⟨hp,ho,j,hj,he⟩
    exact ⟨j,hj,hp,ho,he⟩

theorem fermatPrefix_primes (J : ℕ) : OddPrimes (fermatPrefix J) := by
  intro p hp
  obtain ⟨h1,h2,_⟩ := fermatPrefix_spec.mp hp
  exact ⟨h1,h2⟩

theorem fermatPrefix_wieferich {J p : ℕ} (h : p ∈ fermatPrefix J) : Wieferich p := by
  obtain ⟨hp,ho,j,_,he⟩ := fermatPrefix_spec.mp h
  apply (wieferich_iff hp ho).mpr
  rw [he]
  exact fun hd => hp.coprime_iff_not_dvd.mp ho.coprime_two_right (hp.dvd_of_dvd_pow hd)

theorem fermatPrefix_mass (J : ℕ) :
    (∑ p ∈ fermatPrefix J, 1 / (squareOrder p : ℚ)) = fermatMass J := by
  have hd : (range J : Set ℕ).PairwiseDisjoint fermatLayer := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro p hi hj
    have eq := (fermatLayer_iff.mp hi).2.2.symm.trans (fermatLayer_iff.mp hj).2.2
    exact hne (Nat.succ.inj ((Nat.pow_right_injective (by decide : 1 < 2)) eq))
  rw [fermatPrefix, sum_biUnion hd, fermatMass]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _p ∈ fermatLayer j, 1 / (2^(j+1) : ℚ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [(fermatLayer_iff.mp hp).2.2, Nat.cast_pow, Nat.cast_ofNat]
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

#print axioms Erdos11.fermatPrefix_spec
#print axioms Erdos11.fermatPrefix_primes
#print axioms Erdos11.fermatPrefix_wieferich
#print axioms Erdos11.fermatPrefix_mass

theorem fermatPrefix_chain (J : ℕ) : OrderChain (fermatPrefix J) := by
  intro p hp q hq
  obtain ⟨_,_,i,_,hi⟩ := fermatPrefix_spec.mp hp
  obtain ⟨_,_,j,_,hj⟩ := fermatPrefix_spec.mp hq
  rw [hi,hj]
  rcases le_total (i+1) (j+1) with h|h
  · exact .inl (pow_dvd_pow _ h)
  exact .inr (pow_dvd_pow _ h)

theorem fermat_cover_iff (J : ℕ) :
    (∃ c, ExponentCover (fermatPrefix J) c) ↔ 1 ≤ fermatMass J := by
  rw [(fermatPrefix_chain J).cover_iff (fermatPrefix_primes J), fermatPrefix_mass]

theorem fermat_failure {J : ℕ} (h : 1 ≤ fermatMass J) :
    ∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a+d*t) ∧ ¬One (a+d*t) :=
  one_progression_iff.mpr ⟨fermatPrefix J,fermatPrefix_primes J,(fermat_cover_iff J).mpr h⟩

theorem fermat_required (h : erdos_11) (J : ℕ) : fermatMass J < 1 := by
  by_contra! hn
  obtain ⟨c,hc⟩ := (fermat_cover_iff J).mpr hn
  exact not_erdos_11_of_cover (fermatPrefix_primes J) hc h

theorem fermat_gap (h : erdos_11) :
    ∀ᶠ J : ℕ in atTop, 1 < (32:ℚ)*J*(1-fermatMass J) := by
  filter_upwards [gap_of_erdos_11 h] with J hJ
  have ht : ∀ p ∈ fermatPrefix J, squareOrder p ≤ 2^J := by
    intro p hp
    obtain ⟨_,_,j,hj,he⟩ := fermatPrefix_spec.mp hp
    rw [he]
    exact Nat.pow_le_pow_right (by decide) hj
  obtain ⟨c,hc⟩ := (fermatPrefix_chain J).gap_min (fermatPrefix_primes J)
  rw [fermatPrefix_mass, max_eq_right (sub_nonneg.mpr (fermat_required h J).le)] at hc
  rw [← hc]
  exact hJ _ (fermatPrefix_primes J) ht c

#print axioms Erdos11.fermatPrefix_chain
#print axioms Erdos11.fermat_cover_iff
#print axioms Erdos11.fermat_failure
#print axioms Erdos11.fermat_required
#print axioms Erdos11.fermat_gap

end Erdos11
end
