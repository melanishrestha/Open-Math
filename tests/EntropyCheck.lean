import Entropy

open Erdos11

#print Erdos11.bitEntropy
#check @Erdos11.word_entropy_bounds
#check @Erdos11.four_block_weight
#print axioms Erdos11.word_entropy_bounds
#print axioms Erdos11.four_block_weight

example (x : ℝ) :
    bitEntropy x = ((-x * Real.log x) - ((1-x) * Real.log (1-x))) / Real.log 2 := rfl

theorem direct_entropy :
    bitEntropy (0.11003 : ℝ) > 1/2 ∧
    bitEntropy (0.09 : ℝ) > 24/55 ∧
    bitEntropy (0.07246 : ℝ) > 3/8 ∧
    bitEntropy (0.03571 : ℝ) > 2/9 := by
  have hb := word_entropy_bounds
  norm_num at hb ⊢
  exact hb

theorem direct_cost :
    ((2:ℝ)/7 * 0.11003 + (31/81-2/7)*0.09 + (5/11-31/81)*0.07246 +
      (1/2-5/11)*0.03571) < 0.047 := by
  have hb := four_block_weight
  norm_num at hb ⊢

#print axioms direct_entropy
#print axioms direct_cost

example :
    (1 : ℝ)/2 < bitEntropy (11003/100000) ∧
    (24 : ℝ)/55 < bitEntropy (9/100) ∧
    (3 : ℝ)/8 < bitEntropy (3623/50000) ∧
    (2 : ℝ)/9 < bitEntropy (3571/100000) :=
  Erdos11.word_entropy_bounds

example :
    ((2:ℝ)/7 * (11003/100000) + (31/81-2/7)*(9/100) +
     (5/11-31/81)*(3623/50000) + (1/2-5/11)*(3571/100000)) < 47/1000 :=
  Erdos11.four_block_weight

#check @Erdos11.sphere_entropy_bounds
#check @Erdos11.sphere_weight
#check @Erdos11.rounded_sphere_weight
#print axioms Erdos11.sphere_entropy_bounds
#print axioms Erdos11.sphere_weight
#print axioms Erdos11.rounded_sphere_weight

example :
    bitEntropy (0.08:ℝ) > 2/5 ∧
    bitEntropy (0.078:ℝ) > 0.395 ∧
    bitEntropy (0.0941:ℝ) > 0.45 ∧
    bitEntropy (0.0615:ℝ) > 1/3 := by
  have h := sphere_entropy_bounds
  norm_num at h ⊢
  exact h

example : (10/21:ℝ) * 0.0941 + (1/42)*0.0615 < 0.04628 := by
  have h := sphere_weight
  linarith

example {M : ℝ} {l m u v : ℕ} (hlm : l ≤ m)
    (hl : (l:ℝ) ≤ 10*M/21) (hm : (m:ℝ) ≤ M/2)
    (hu : (u:ℝ) ≤ (941/10000)*(l:ℝ))
    (hv : (v:ℝ) ≤ (123/2000)*((m-l:ℕ):ℝ)) :
    ((u+v:ℕ):ℝ) ≤ 3887/84000*M :=
  rounded_sphere_weight hlm hl hm hu hv
