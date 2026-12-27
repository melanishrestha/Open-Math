import ResidueMoment

open Erdos11 Finset

-- A nonzero lower threshold in the fibre over a field residue.
example (p : ℕ) [Fact p.Prime] (μ : ZMod (p ^ 2) → ℝ)
    (hp : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (s : Finset (ZMod (p ^ 2))) (hs : s.Nonempty) (a : ZMod p)
    (hc : ∀ i ∈ s, ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) i = a)
    (w D : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ D)
    (he : ∀ i : ZMod (p ^ 2), i ≠ 0 →
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) i = 0 → ‖cyclicSum μ i‖ ≤ D)
    (ha : ∀ i ∈ s, w ≤ ‖cyclicSum μ i‖ ^ 2)
    (large : 2 < w * s.card) (many : 16 * D ^ 2 < s.card * w ^ 3) :
    (s.card : ℝ) ^ 4 * w ^ 6 ≤
      4 * fourCliqueMass s (fun i j ↦ if i = j then 0 else ‖cyclicSum μ (i - j)‖) := by
  have h := cyclic_clique μ hp hm (dvd_pow_self p (by decide : 2 ≠ 0)) s hs
    (fun i hi j hj ↦ (hc i hi).trans (hc j hj).symm) w D hw hd he ha
  exact (h.resolve_left (not_le_of_gt large)).resolve_left (not_le_of_gt many)

-- A constant projection family forces the third alternative.
example {ι : Type*} (s : Finset ι) (hs : 16 < s.card) :
    (s.card : ℝ) ^ 4 ≤ 4 * fourCliqueMass s (fun _ _ ↦ 1) := by
  have h16 : (16 : ℝ) < s.card := by exact_mod_cast hs
  have hp : s.Nonempty := card_pos.mp (lt_trans (by decide : 0 < 16) hs)
  have h := four_clique_projections (𝕜 := ℝ) s hp (fun _ ↦ (1 : ℝ)) 1 (fun _ _ ↦ 1)
    (by simp) (by simp) (fun _ _ _ _ ↦ zero_le_one)
    (fun _ _ _ _ _ ↦ by simp) 1 1 zero_le_one (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp)
  rw [one_mul, one_pow, one_pow, one_pow, mul_one,mul_one,mul_one] at h
  exact (h.resolve_left (by linarith)).resolve_left h16.not_ge

-- A single vertex makes no contribution when the diagonal is zero.
example {ι : Type*} (a : ι) (h : ι → ι → ℝ) (ha : h a a = 0) :
    fourCliqueMass {a} h = 0 := by
  simp [fourCliqueMass, ha]
