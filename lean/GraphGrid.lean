module

public import ResidueGrid

/-!
# Sharp overlap for graphs of residue maps

Fix the first coordinate modulo the lcm. At most one second coordinate
satisfies both graph conditions. Identity maps attain the resulting bound
for every pair of moduli simultaneously. Summing the reciprocal lcm over
the grid gives at most the cube of the harmonic sum.
-/

@[expose] public section
noncomputable section
namespace Erdos11
open Finset

variable {m n L : ℕ}

private theorem graph_joint [NeZero (m.lcm n)] (ha : m ∣ m.lcm n) (hb : n ∣ m.lcm n)
    {y z : ZMod (m.lcm n)}
    (h₁ : ZMod.castHom ha (ZMod m) y = ZMod.castHom ha (ZMod m) z)
    (h₂ : ZMod.castHom hb (ZMod n) y = ZMod.castHom hb (ZMod n) z) : y = z := by
  rw [← sub_eq_zero, ← map_sub, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.natCast_eq_zero_iff] at h₁ h₂
  have h := Nat.lcm_dvd h₁ h₂
  rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, sub_eq_zero] at h

/-- Even for noninvertible maps, the joint probability is at most the reciprocal lcm. -/
theorem residueGraph_overlap_le_lcm [NeZero L] (hm : m ∣ L) (hn : n ∣ L)
    (f : ZMod m → ZMod m) (g : ZMod n → ZMod n) :
    residuePairMean (fun p ↦
      residueGraph f (residuePair hm p) * residueGraph g (residuePair hn p)) ≤
      1 / (m.lcm n : ℝ) := by
  let d := m.lcm n
  have hd : d ∣ L := Nat.lcm_dvd hm hn
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  have ha : m ∣ d := Nat.dvd_lcm_left m n
  have hb : n ∣ d := Nat.dvd_lcm_right m n
  let F (p : ZMod d × ZMod d) :=
    residueGraph f (residuePair ha p) * residueGraph g (residuePair hb p)
  have row (x : ZMod d) : (∑ y, F (x,y)) ≤ 1 := by
    let a := ZMod.castHom ha (ZMod m)
    let b := ZMod.castHom hb (ZMod n)
    let S := univ.filter (fun y : ZMod d ↦ a y = f (a x) ∧ b y = g (b x))
    have hs : S.card ≤ 1 := by
      refine card_le_one.mpr fun y hy z hz ↦ ?_
      obtain ⟨hy₁, hy₂⟩ := (mem_filter.mp hy).2
      obtain ⟨hz₁, hz₂⟩ := (mem_filter.mp hz).2
      exact graph_joint ha hb (hy₁.trans hz₁.symm) (hy₂.trans hz₂.symm)
    calc
      _ = ∑ _y ∈ S, (1 : ℝ) := by
        unfold S
        rw [sum_filter]
        refine sum_congr rfl fun y _ ↦ ?_
        change (if a y = f (a x) then (1 : ℝ) else 0) *
          (if b y = g (b x) then 1 else 0) = _
        by_cases h : a y = f (a x) <;> simp [h]
      _ ≤ 1 := by simpa using (Nat.cast_le (α := ℝ)).mpr hs
  calc
    _ = residuePairMean F := by
      simpa only [F, residuePair_comp] using residuePairMean_reduce hd F
    _ ≤ residuePairMean (residueGraph (id : ZMod d → ZMod d)) := by
      unfold residuePairMean
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_le_sum fun x _ ↦ ?_
      simpa [residueGraph] using row x
    _ = _ := residuePairMean_graph _

/-- The two equality tests realize the reciprocal lcm for any common period. -/
theorem residueGraph_overlap_id [NeZero L] (hm : m ∣ L) (hn : n ∣ L) :
    residuePairMean (fun p ↦
      residueGraph id (residuePair hm p) * residueGraph id (residuePair hn p)) =
      1 / (m.lcm n : ℝ) := by
  let d := m.lcm n
  have hd : d ∣ L := Nat.lcm_dvd hm hn
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne L))).ne'⟩
  have ha : m ∣ d := Nat.dvd_lcm_left m n
  have hb : n ∣ d := Nat.dvd_lcm_right m n
  let F (p : ZMod d × ZMod d) :=
    residueGraph id (residuePair ha p) * residueGraph id (residuePair hb p)
  have he : F = residueGraph id := by
    funext p
    let a := ZMod.castHom ha (ZMod m)
    let b := ZMod.castHom hb (ZMod n)
    change (if a p.2 = a p.1 then (1 : ℝ) else 0) *
      (if b p.2 = b p.1 then 1 else 0) = if p.2 = p.1 then 1 else 0
    by_cases h : p.2 = p.1
    · simp [h]
    by_cases h₁ : a p.2 = a p.1
    · have h₂ : b p.2 ≠ b p.1 := fun h₂ ↦ h (graph_joint ha hb h₁ h₂)
      simp [h, h₂]
    · simp [h, h₁]
  calc
    _ = residuePairMean F := by
      simpa only [F, residuePair_comp] using residuePairMean_reduce hd F
    _ = _ := by rw [he, residuePairMean_graph]

/-- Write the two moduli as `di,dj` with `d` their gcd. Their lcm is `dij`.
Dropping coprimality and the two product constraints gives a full cube. -/
theorem lcm_grid_le_harmonic_cube (M : ℕ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (1 : ℝ) / (m.lcm n : ℝ)) ≤
      (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^3 := by
  let I := Icc 1 M
  let S := I ×ˢ I
  let T := I ×ˢ S
  let f (p : ℕ × ℕ) := (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  let g (q : ℕ × ℕ × ℕ) := (q.1 * q.2.1, q.1 * q.2.2)
  let w (q : ℕ × ℕ × ℕ) := (1 : ℝ) / q.1 * (1 / q.2.1 * (1 / q.2.2))
  have left : Function.LeftInverse g f := by
    rintro ⟨m,n⟩
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n))
  have sub : S.image f ⊆ T := by
    intro q hq
    obtain ⟨⟨m,n⟩, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    have hd := Nat.gcd_pos_of_pos_left n hm₁
    have hi := Nat.div_pos (Nat.gcd_le_left n hm₁) hd
    have hj := Nat.div_pos (Nat.gcd_le_right m hn₁) hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd, (Nat.gcd_le_left n hm₁).trans hm₂⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.div_le_self _ _).trans hm₂⟩,
        mem_Icc.mpr ⟨hj, (Nat.div_le_self _ _).trans hn₂⟩⟩⟩
  calc
    _ = ∑ q ∈ S.image f, w q := by
      rw [sum_image left.injective.injOn, ← sum_product']
      refine sum_congr rfl ?_
      rintro ⟨m,n⟩ hp
      have hm := (mem_Icc.mp (mem_product.mp hp).1).1
      have he : m.lcm n = m.gcd n * (m / m.gcd n * (n / m.gcd n)) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left n hm)
        rw [Nat.gcd_mul_lcm, ← mul_assoc (m.gcd n) (m / m.gcd n),
          Nat.mul_div_cancel' (Nat.gcd_dvd_left m n), mul_left_comm (m.gcd n) m,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
      simp only [w, f, he, Nat.cast_mul, one_div, mul_inv_rev]
      ring
    _ ≤ ∑ q ∈ T, w q := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold w; positivity)
    _ = _ := by
      simp only [T, S, I, w, sum_product, ← mul_sum, ← sum_mul]
      ring

private theorem graphCount_square [NeZero L] (s : Finset ℕ) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount s f p ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, residuePairMean (m := L) (fun p ↦
        residueGraph (f m) (p.1.val, p.2.val) * residueGraph (f n) (p.1.val, p.2.val)) := by
  simp only [residueGraphCount, residuePairMean, residueSum, sq, sum_mul_sum, ← sum_div]
  rw [sum_comm]
  exact congrArg (· / ((L : ℝ) * L)) (sum_congr rfl fun _ _ ↦ sum_comm)

/-- Upper bound for the second moment on any finite set of divisors of the period. -/
theorem residueGraphCount_secondMoment_lcm_grid [NeZero L] (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ∣ L) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount s f p ^ 2) ≤
      ∑ m ∈ s, ∑ n ∈ s, (1 : ℝ) / (m.lcm n : ℝ) := by
  rw [graphCount_square]
  refine sum_le_sum fun m hm ↦ sum_le_sum fun n hn ↦ ?_
  simpa only [residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
    residueGraph_overlap_le_lcm (hs m hm) (hs n hn) (f m) (f n)

/-- Identity maps attain the bound for every finite set of moduli. -/
theorem residueGraphCount_secondMoment_id [NeZero L] (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ∣ L) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount s (fun _ ↦ id) p ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s, (1 : ℝ) / (m.lcm n : ℝ) := by
  rw [graphCount_square]
  refine sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ ?_
  simpa only [residuePair, ZMod.castHom_apply, ZMod.cast_eq_val] using
    residueGraph_overlap_id (hs m hm) (hs n hn)

/-- The graph second moment on the full interval is at most the harmonic cube. -/
theorem residueGraphCount_secondMoment_harmonic_cube [NeZero L] (M : ℕ)
    (hL : ∀ m ∈ Icc 1 M, m ∣ L) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      (∑ i ∈ Icc 1 M, (1 : ℝ) / i)^3 :=
  (residueGraphCount_secondMoment_lcm_grid _ hL f).trans (lcm_grid_le_harmonic_cube M)

theorem residueGraphCount_secondMoment_log_cube [NeZero L] (M : ℕ)
    (hL : ∀ m ∈ Icc 1 M, m ∣ L) (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 M) f p ^ 2) ≤
      (1 + Real.log M)^3 :=
  (residueGraphCount_secondMoment_harmonic_cube M hL f).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (grid_harmonic_le_log M) 3)

end Erdos11
end

#print axioms Erdos11.residueGraph_overlap_le_lcm
#print axioms Erdos11.residueGraph_overlap_id
#print axioms Erdos11.lcm_grid_le_harmonic_cube
#print axioms Erdos11.residueGraphCount_secondMoment_lcm_grid
#print axioms Erdos11.residueGraphCount_secondMoment_id
#print axioms Erdos11.residueGraphCount_secondMoment_harmonic_cube
#print axioms Erdos11.residueGraphCount_secondMoment_log_cube
