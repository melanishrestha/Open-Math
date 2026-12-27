module

public import Erdos11
public import Mathlib.Data.Nat.ModEq

/-!
# Two distinct powers below twice a verified bound

Take the largest power at most n−2. Only the inputs one past a power
can produce a repeated exponent. The short bound leaves thirteen small
endpoints and they have direct certificates.
-/

@[expose] public section

namespace Erdos11

def ShortRange (T : ℕ) : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → m < 2^T →
    ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ m = k + 2^b

private def choiceAt (a : ℕ) : ℕ := if a = 6 ∨ a = 12 then 2 else 1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem small_cases :
    ∀ i : Fin 13, let a := i.val + 2
                   let b := choiceAt a
                   1 ≤ b ∧ b < a ∧ b ≤ 13 ∧ 2^b ≤ 2^a+1 ∧
                     Squarefree ((2:ℕ)^a + 1 - 2^b) := by
  decide +kernel

/-- For every odd n with 7 ≤ n < 2^(T+1),
the larger exponent can be chosen as the binary logarithm of n−2. -/
theorem distinct_of_short {T n : ℕ} (H : ShortRange T) (hn : Odd n)
    (hl : 7 ≤ n) (hu : n < 2^(T+1)) :
    let a := (n-2).log2
    ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ b < a ∧ a ≤ T ∧
      n = k + 2^a + 2^b := by
  let a := (n-2).log2
  have low : 2^a ≤ n-2 := Nat.log2_self_le (by omega)
  have top : n-2 < 2^(a+1) := Nat.lt_log2_self
  have hle : a ≤ T := by
    have h : (2:ℕ)^a < 2^(T+1) := by omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp h)
  have ha : 2 ≤ a := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a+1 ≤ 2 by omega)
    omega
  have ho : Odd (n-2^a) := by
    rw [Nat.odd_iff] at hn ⊢
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    rw [hr, pow_succ] at low ⊢
    omega
  have bound : n-2^a < 2^T := by
    rw [pow_succ] at top hu
    rcases hle.eq_or_lt with hh | hh
    · rw [hh]; omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    rw [pow_succ] at hpow
    have h4 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
    omega
  obtain ⟨k,b,hk,hb,hc,he⟩ := H _ ho (by omega) bound
  change ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ b < a ∧ a ≤ T ∧
      n = k + 2^a + 2^b
  by_cases hba : b < a
  · exact ⟨k,b,hk,hb,hc,hba,hle,by omega⟩
  have hbp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_of_not_gt hba)
  have hk0 := hk.ne_zero
  rw [pow_succ] at top
  have hx : n = (2:ℕ)^a*2+1 := by omega
  have hr := small_cases ⟨a-2,by omega⟩
  dsimp only at hr
  rw [Nat.sub_add_cancel ha] at hr
  exact ⟨_,choiceAt a,hr.2.2.2.2,hr.1,hr.2.2.1,hr.2.1,hle,by omega⟩

/-- Adding one independently verified dyadic block extends the same short range. -/
theorem extend_short {T : ℕ} (H : ShortRange T)
    (H' : ∀ m : ℕ, Odd m → 2^T ≤ m → m < 2^(T+1) →
      ∃ k b : ℕ, Squarefree k ∧ 1 ≤ b ∧ b ≤ 13 ∧ m = k + 2^b) :
    ShortRange (T+1) := by
  intro m ho hl hu
  rcases lt_or_ge m (2^T) with h | h
  · exact H m ho hl h
  exact H' m ho h hu

private theorem endpoint_table :
    ∀ i : Fin 60, ∃ j : Fin 18, j.val+1 < 16+i.val ∧
      ((2:ℕ)^(16+i.val)+1 ≡ 2^(j.val+2) [MOD 9] ∨
       (2:ℕ)^(16+i.val)+1 ≡ 2^(j.val+2) [MOD 25]) := by
  decide +kernel

/-- On the inputs just past a power, a small square can block
a repeated exponent. Only the residue of A modulo 60 matters. -/
theorem block_endpoint {A : ℕ} (h : 16 ≤ A) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 18 ∧ j < A ∧
      ((2:ℕ)^A+1 ≡ 2^(j+1) [MOD 9] ∨ (2:ℕ)^A+1 ≡ 2^(j+1) [MOD 25]) := by
  let r := (A-16)%60
  let q := (A-16)/60
  have hr : r < 60 := Nat.mod_lt _ (by decide)
  have hA : A = 16+r+60*q := by
    have he : r+60*q = A-16 := Nat.mod_add_div _ _
    omega
  have h225 : 2^A+1 ≡ 2^(16+r)+1 [MOD 225] := by
    rw [hA]
    rw [pow_add _ (16+r),pow_mul]
    have hp : (2:ℕ)^60 ≡ 1 [MOD 225] := by decide +kernel
    have hq := hp.pow q
    rw [one_pow] at hq
    simpa only [mul_one] using (hq.mul_left (2^(16+r))).add_right 1
  obtain ⟨j,hj,hb⟩ := endpoint_table ⟨r,hr⟩
  change j.val+1 < 16+r at hj
  refine ⟨j.val+1,by omega,by omega,by omega,?_⟩
  exact hb.imp (fun h => (h225.of_dvd (by decide : 9 ∣ 225)).trans h)
    (fun h => (h225.of_dvd (by decide : 25 ∣ 225)).trans h)

/-- An unrestricted nonnegative or positive exponent in the one-power
problem yields a distinct pair with the same lower bound. -/
theorem distinct_transfer {T n d : ℕ} (hd : d ≤ 1)
    (H : ∀ m : ℕ, Odd m → 1 < m → m < 2^T →
        ∃ k b : ℕ, Squarefree k ∧ d ≤ b ∧ m = k + 2^b)
    (hn : Odd n) (hl : 7 ≤ n) (hu : n < 2^(T+1)) :
    ∃ k a b : ℕ, Squarefree k ∧ d ≤ b ∧ b < a ∧ a ≤ T ∧ n = k + 2^a + 2^b := by
  let a := (n-2).log2
  have low : 2^a ≤ n-2 := Nat.log2_self_le (by omega)
  have top : n-2 < 2^(a+1) := Nat.lt_log2_self
  have hle : a ≤ T := by
    have h : (2:ℕ)^a < 2^(T+1) := by omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp h)
  have ha : 2 ≤ a := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a+1 ≤ 2 by omega)
    omega
  have extract {j : ℕ} (hj : 1 ≤ j) (hlej : 2^j ≤ n-2) (hbj : n-2^j < 2^T) :
      ∃ k b : ℕ, Squarefree k ∧ d ≤ b ∧ b ≤ T ∧ n = k + 2^j + 2^b := by
    have ho : Odd (n-2^j) := by
      rw [Nat.odd_iff] at hn ⊢
      obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [hr,pow_succ] at hlej ⊢
      omega
    obtain ⟨k,b,hk,hb,he⟩ := H _ ho (by omega) hbj
    have hbt := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (show (2:ℕ)^b < 2^T by omega)
    exact ⟨k,b,hk,hb,hbt.le,by omega⟩
  by_cases hx : n = 2^(a+1)+1
  · have haT : a+1 ≤ T := by
      have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
        (show (2:ℕ)^(a+1) < 2^(T+1) by omega)
      omega
    by_cases hb : a ≤ 14
    · have hr := small_cases ⟨a-2,by omega⟩
      dsimp only at hr
      rw [Nat.sub_add_cancel ha] at hr
      rw [pow_succ] at hx
      exact ⟨_,a,choiceAt a,hr.2.2.2.2,by omega,hr.2.1,hle,by omega⟩
    obtain ⟨j,hj,_,hja,ht⟩ := block_endpoint (show 16 ≤ a+1 by omega)
    have h1 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    have h2 := Nat.pow_lt_pow_of_lt (by decide : 1 < (2:ℕ)) hja
    have h3 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) haT
    obtain ⟨k,b,hk,hb,hbt,he⟩ := extract hj (by omega) (by omega)
    rcases lt_trichotomy b j with h | h | h
    · exact ⟨k,j,b,hk,hb,h,by omega,he⟩
    · subst b
      have hn' : (2:ℕ)^(a+1)+1 = k + 2^(j+1) := by
        rw [pow_succ _ j]; omega
      rw [hn'] at ht
      rcases ht with h | h
      · have hdv := Nat.modEq_zero_iff_dvd.mp
          (Nat.ModEq.add_right_cancel' _ (show k + 2^(j+1) ≡ 0 + 2^(j+1) [MOD 9] by simpa only [zero_add] using h))
        exact False.elim ((by decide : ¬ IsUnit (3:ℕ)) (hk 3 hdv))
      · have hdv := Nat.modEq_zero_iff_dvd.mp
          (Nat.ModEq.add_right_cancel' _ (show k + 2^(j+1) ≡ 0 + 2^(j+1) [MOD 25] by simpa only [zero_add] using h))
        exact False.elim ((by decide : ¬ IsUnit (5:ℕ)) (hk 5 hdv))
    · exact ⟨k,b,j,hk,by omega,h,hbt,by omega⟩
  rw [pow_succ] at hx top
  have hbound : n-2^a < 2^T := by
    rcases hle.eq_or_lt with hh | hh
    · rw [pow_succ] at hu
      rw [hh]
      omega
    have hlarge := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    rw [pow_succ] at hlarge
    omega
  obtain ⟨k,b,hk,hb,hbt,he⟩ := extract (show 1 ≤ a by omega) low hbound
  have hpos := hk.ne_zero
  have hba := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (show (2:ℕ)^b < 2^a by omega)
  exact ⟨k,a,b,hk,hb,hba,hle,he⟩

end Erdos11

#print axioms Erdos11.distinct_of_short
#print axioms Erdos11.extend_short
#print axioms Erdos11.block_endpoint
#print axioms Erdos11.distinct_transfer
