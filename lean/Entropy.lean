module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Numerical inequalities for binary words

The kernel checks the integer powers in eight entropy comparisons, and the
bound for the cost of the four blocks. No distribution theorem is assumed.
-/

@[expose] public section
namespace Erdos11

noncomputable def bitEntropy (d : ℝ) : ℝ :=
  (-d * Real.log d - (1 - d) * Real.log (1 - d)) / Real.log 2

private theorem log_of_count {a b r s : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hc : 2 ^ ((a+b)*r) * a^(a*s) * b^(b*s) < (a+b)^((a+b)*s)) :
    (r:ℝ) / s < bitEntropy (a / ((a:ℝ) + b)) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hq : 0 < (b:ℝ) := by exact_mod_cast hb
  have ht : 0 < (s:ℝ) := by exact_mod_cast hs
  have hh : (2:ℝ) ^ ((a+b)*r) * (a:ℝ)^(a*s) * (b:ℝ)^(b*s) <
      ((a:ℝ)+b)^((a+b)*s) := by exact_mod_cast hc
  have h := Real.log_lt_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : 0 < (a:ℝ)+b := by positivity
  have he : 1 - a/((a:ℝ)+b) = b/((a:ℝ)+b) := by field_simp; ring
  unfold bitEntropy
  rw [he, Real.log_div hp.ne' hsum.ne', Real.log_div hq.ne' hsum.ne']
  field_simp
  linarith only [h]

theorem word_entropy_bounds :
    (1:ℝ)/2 < bitEntropy (11003/100000) ∧
    (24:ℝ)/55 < bitEntropy (9/100) ∧
    (3:ℝ)/8 < bitEntropy (3623/50000) ∧
    (2:ℝ)/9 < bitEntropy (3571/100000) := by
  have h₁ := log_of_count (a:=11003) (b:=88997) (s:=2) (r:=1)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₂ := log_of_count (a:=9) (b:=91) (s:=55) (r:=24)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₃ := log_of_count (a:=3623) (b:=46377) (s:=8) (r:=3)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₄ := log_of_count (a:=3571) (b:=96429) (s:=9) (r:=2)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂ h₃ h₄ ⊢
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem four_block_weight :
    (2/7:ℝ)*(11003/100000) + (31/81-2/7)*(9/100) + (5/11-31/81)*(3623/50000) +
      (1/2-5/11)*(3571/100000) < 47/1000 := by norm_num

#print axioms word_entropy_bounds
#print axioms four_block_weight

/-- Entropy thresholds for full spheres and the shorter two-interval proof. -/
theorem sphere_entropy_bounds :
    (2:ℝ)/5 < bitEntropy (2/25) ∧
    (79:ℝ)/200 < bitEntropy (39/500) ∧
    (9:ℝ)/20 < bitEntropy (941/10000) ∧
    (1:ℝ)/3 < bitEntropy (123/2000) := by
  have h₁ := log_of_count (a:=2) (b:=23) (s:=5) (r:=2)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₂ := log_of_count (a:=39) (b:=461) (s:=200) (r:=79)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₃ := log_of_count (a:=941) (b:=9059) (s:=20) (r:=9)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h₄ := log_of_count (a:=123) (b:=1877) (s:=3) (r:=1)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h₁ h₂ h₃ h₄ ⊢
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem sphere_weight :
    (10/21:ℝ)*(941/10000) + (1/2-10/21)*(123/2000) = 3887/84000 ∧
    (3887:ℝ)/84000 < 4628/100000 := by norm_num

/-- Rounding both endpoints and then both weights down respects the cost bound. -/
theorem rounded_sphere_weight {M : ℝ} {l m w v : ℕ} (hle : l ≤ m)
    (hl : (l:ℝ) ≤ 10*M/21) (hm : (m:ℝ) ≤ M/2)
    (hw : (w:ℝ) ≤ (941/10000)*(l:ℝ))
    (hv : (v:ℝ) ≤ (123/2000)*((m-l:ℕ):ℝ)) :
    ((w+v:ℕ):ℝ) ≤ 3887/84000*M := by
  rw [Nat.cast_sub hle] at hv
  rw [Nat.cast_add]
  linarith only [hl, hm, hw, hv]

#print axioms sphere_entropy_bounds
#print axioms sphere_weight
#print axioms rounded_sphere_weight

end Erdos11
