import ResidueGrid

open Erdos11 Finset
set_option autoImplicit false

-- A complete interval of moduli on a period strictly larger than its lcm.
example (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (residueGraphCount (Icc 1 4) f) = 25 / 12 ∧
      residuePairMean (m := 24) (fun p ↦ residueGraphCount (Icc 1 4) f p ^ 2) ≤ 16 := by
  have h : ∀ m ∈ Icc 1 4, m ∣ 24 := by decide
  constructor
  · rw [residueGraphCount_mean _ h]
    norm_num [show Icc 1 (4 : ℕ) = {1,2,3,4} by decide]
  · have ht := residueGraphCount_secondMoment 4 h f
    norm_num at ht
    exact ht

-- The grid statement can use a sparse set of moduli directly.
example (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := 24) (fun p ↦ residueGraphCount {4,6} f p ^ 2) ≤ 7 / 3 := by
  have h : ∀ m ∈ ({4,6} : Finset ℕ), m ∣ 24 := by decide
  have ht := residueSum_secondMoment_grid _ h (fun m ↦ residueGraph (f m)) 1
    (by intro m _ p; unfold residueGraph; split <;> simp)
    (by intro m _ _; rw [residuePairMean_graph])
  norm_num [show Nat.gcd 4 6 = 2 by decide, show Nat.gcd 6 4 = 2 by decide] at ht
  exact ht

-- Two superimposed graphs may coincide. Their pointwise sum need not be an indicator.
example {L : ℕ} [NeZero L] (M : ℕ) (hL : ∀ m ∈ Icc 1 M, m ∣ L)
    (f g : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦
      (residueGraphCount (Icc 1 M) f p + residueGraphCount (Icc 1 M) g p)^2) ≤
      16 * (M : ℝ) := by
  let F (m : ℕ) (p : ZMod m × ZMod m) := residueGraph (f m) p + residueGraph (g m) p
  have hp (m : ℕ) (p : ZMod m × ZMod m) : 0 ≤ F m p := by
    unfold F residueGraph
    split <;> split <;> norm_num
  have hm (m : ℕ) [NeZero m] : residuePairMean (F m) ≤ 2 / (m : ℝ) := by
    unfold residuePairMean F
    rw [sum_add_distrib, add_div]
    change residuePairMean (residueGraph (f m)) + residuePairMean (residueGraph (g m)) ≤ _
    rw [residuePairMean_graph, residuePairMean_graph, ← add_div, one_add_one_eq_two]
  have h := residueSum_secondMoment M hL F 2 (fun m _ ↦ hp m) (fun m _ _ ↦ hm m)
  rw [show 4 * (M : ℝ) * 2^2 = 16 * M by ring] at h
  simpa only [residueGraphCount, residueSum, F, sum_add_distrib] using h

-- The empty interval has zero second moment.
example {L : ℕ} [NeZero L] (f : ∀ m, ZMod m → ZMod m) :
    residuePairMean (m := L) (fun p ↦ residueGraphCount (Icc 1 0) f p ^ 2) = 0 := by
  simp [residuePairMean, residueGraphCount, residueSum]
