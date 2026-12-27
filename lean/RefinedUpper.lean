module

public import Erdos11
public import Mathlib.Data.Nat.ModEq

/-!
# Three powers away from multiples of 5445

Two selected shifts make both repeated exponents impossible modulo small
prime squares. The input for the one-power problem stays close to n.
-/

@[expose] public section
namespace Erdos11

abbrev repeatHit (n j i : ℕ) : Prop :=
  n % 9 = (2^j + 2^i + 2^j) % 9 ∨
  n % 25 = (2^j + 2^i + 2^j) % 25 ∨
  n % 121 = (2^j + 2^i + 2^j) % 121


private def first : List (ℕ × ℕ) := [
    (1, 2), (13, 33), (14, 34), (2, 8), (15, 35), (1, 6), (1, 7), (23, 24),
    (16, 36), (6, 8), (2, 7), (14, 15), (2, 8), (26, 29), (24, 25), (1, 7),
    (17, 37), (6, 26), (7, 9), (11, 31), (3, 8), (2, 8), (15, 16), (4, 24),
    (1, 7), (4, 13), (27, 30), (13, 15), (25, 26), (20, 21), (2, 8), (1, 21),
    (18, 38), (1, 7), (7, 27), (1, 2), (8, 10), (7, 8), (12, 32), (2, 8),
    (4, 9), (11, 14), (1, 7), (22, 25), (16, 17), (1, 2), (5, 25), (10, 30),
    (2, 8), (3, 23), (5, 14), (1, 7), (28, 31), (20, 40), (14, 16), (4, 5),
    (1, 21), (2, 8), (21, 22), (12, 13), (1, 7), (9, 29), (2, 22), (11, 13),
    (19, 39), (11, 12), (2, 8), (20, 23), (8, 28), (4, 6), (2, 3), (10, 11),
    (9, 11), (18, 21), (8, 9), (2, 8), (13, 33), (14, 34), (1, 7), (15, 35),
    (5, 10), (5, 9), (12, 15), (16, 36), (2, 8), (10, 15), (23, 26), (1, 7),
    (17, 18), (4, 5), (1, 2), (17, 37), (6, 26), (1, 3), (11, 31), (7, 12),
    (1, 7), (4, 7), (4, 24), (2, 4), (6, 15), (7, 10), (2, 8), (14, 17),
    (29, 32), (1, 7), (1, 21), (18, 38), (15, 17), (7, 27), (5, 6), (1, 5),
    (2, 22), (12, 32), (1, 7), (2, 15), (22, 23), (5, 7), (13, 14), (25, 28),
    (2, 8), (5, 25), (10, 30), (1, 7), (3, 23), (3, 12), (12, 14), (19, 20),
    (20, 40), (2, 8), (12, 13), (6, 7), (1, 7), (10, 13), (21, 24), (1, 2),
    (9, 29), (2, 22), (5, 7), (19, 39), (3, 4), (1, 7), (11, 12), (8, 28),
    (10, 12), (10, 11), (19, 22), (3, 5), (9, 10), (17, 20), (1, 7), (13, 33),
    (14, 34), (4, 8), (15, 35), (9, 14), (2, 8), (3, 4), (16, 36), (1, 7),
    (6, 11), (3, 6), (1, 3), (6, 9), (13, 16), (2, 8), (17, 37), (6, 26),
    (1, 7), (11, 31), (1, 14), (4, 6), (24, 27), (4, 24), (2, 8), (2, 11),
    (18, 19), (1, 7), (5, 6), (9, 12), (1, 2), (1, 21), (18, 38), (2, 8),
    (7, 27), (9, 10), (2, 4), (16, 19), (12, 32), (3, 7), (8, 13), (2, 3),
    (2, 8), (2, 5), (5, 8), (1, 7), (5, 25), (10, 30), (3, 5), (3, 23),
    (1, 10), (2, 8), (8, 11), (20, 40), (1, 7), (8, 9), (15, 18), (2, 6),
    (1, 2), (1, 4), (2, 8), (9, 29), (2, 22), (1, 7), (19, 39), (7, 8),
    (1, 5), (6, 26), (8, 28), (3, 7), (6, 7), (5, 25), (2, 6), (4, 24),
    (3, 23)]

private def second : List (ℕ × ℕ) := [
    (1, 2), (21, 23), (22, 24), (30, 40), (23, 25), (16, 26), (31, 41), (3, 11),
    (24, 26), (8, 18), (17, 27), (2, 6), (1, 3), (12, 14), (4, 12), (25, 39),
    (25, 27), (22, 36), (9, 19), (25, 35), (18, 28), (6, 8), (3, 7), (12, 22),
    (2, 4), (11, 25), (13, 15), (17, 31), (5, 13), (13, 21), (26, 40), (28, 38),
    (1, 9), (10, 14), (23, 37), (23, 33), (10, 20), (15, 29), (26, 36), (21, 31),
    (19, 29), (19, 27), (7, 9), (21, 29), (4, 8), (3, 17), (13, 23), (9, 11),
    (3, 5), (10, 18), (12, 26), (23, 31), (14, 16), (17, 19), (18, 32), (6, 10),
    (6, 14), (3, 13), (14, 22), (5, 19), (1, 17), (20, 22), (29, 39), (15, 25),
    (2, 10), (7, 17), (1, 5), (11, 13), (24, 38), (21, 35), (24, 34), (5, 7),
    (11, 21), (10, 24), (16, 30), (12, 20), (27, 37), (9, 13), (22, 32), (14, 28),
    (20, 30), (18, 26), (20, 28), (2, 16), (8, 10), (9, 17), (22, 30), (16, 18),
    (5, 9), (2, 12), (4, 18), (19, 21), (14, 24), (6, 16), (10, 12), (20, 34),
    (4, 6), (9, 23), (11, 19), (8, 12), (13, 27), (17, 25), (1, 15), (8, 16),
    (15, 17), (1, 11), (18, 20), (5, 15), (19, 33), (8, 22), (7, 11), (16, 24),
    (7, 15), (5, 21), (4, 14), (7, 21), (15, 23), (4, 20), (6, 20), (3, 19),
    (2, 18)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem first_check : ∀ i : Fin 225, i.val % 45 ≠ 0 →
    let w := first.getD i.val (0,0)
    1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 40 ∧ 2^w.1 + 2^w.2 ≤ 2^41 + 2^31 ∧
    (i.val % 9 = (2^w.1+2^w.2+2^w.1) % 9 ∨
     i.val % 25 = (2^w.1+2^w.2+2^w.1) % 25) ∧
    (i.val % 9 = (2^w.2+2^w.1+2^w.2) % 9 ∨
     i.val % 25 = (2^w.2+2^w.1+2^w.2) % 25) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem second_check : ∀ i : Fin 121, i.val ≠ 0 →
    let w := second.getD i.val (0,0)
    1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 41 ∧ 2^w.1 + 2^w.2 ≤ 2^41 + 2^31 ∧
    (0 = (2^w.1+2^w.2+2^w.1) % 9 ∨ i.val = (2^w.1+2^w.2+2^w.1) % 121) ∧
    (0 = (2^w.2+2^w.1+2^w.2) % 9 ∨ i.val = (2^w.2+2^w.1+2^w.2) % 121) := by
  decide +kernel

/-- An improved bound for simultaneous exclusions away from multiples of 5445. -/
theorem pair_choice_away (n : ℕ) (hn : ¬ 5445 ∣ n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ 41 ∧ 2^a + 2^b ≤ 2^41 + 2^31 ∧
      repeatHit n a b ∧ repeatHit n b a := by
  by_cases h : n % 45 = 0
  · have h121 : n%121 ≠ 0 := by
      intro ht
      exact hn ((by decide : Nat.Coprime 45 121).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero ht))
    have h9 : n%9 = 0 := by omega
    obtain ⟨ha,hab,hb,hs,hu,hv⟩ :=
      second_check ⟨n%121, Nat.mod_lt n (by decide)⟩ h121
    exact ⟨_,_,ha,hab,hb,hs,hu.elim (fun e => Or.inl (h9.trans e))
      (fun e => Or.inr (Or.inr e)),hv.elim (fun e => Or.inl (h9.trans e))
      (fun e => Or.inr (Or.inr e))⟩
  have h45 : n%225%45 = n%45 := Nat.mod_mod_of_dvd n (by decide)
  have h9 : n%225%9 = n%9 := Nat.mod_mod_of_dvd n (by decide)
  have h25 : n%225%25 = n%25 := Nat.mod_mod_of_dvd n (by decide)
  obtain ⟨ha,hab,hb,hs,hu,hv⟩ := first_check ⟨n%225,Nat.mod_lt n (by decide)⟩
    (fun hx => h (h45.symm.trans hx))
  exact ⟨_,_,ha,hab,hb.trans (by decide),hs,hu.elim (fun e => Or.inl (h9.symm.trans e))
    (fun e => Or.inr (Or.inl (h25.symm.trans e))),hv.elim (fun e => Or.inl (h9.symm.trans e))
    (fun e => Or.inr (Or.inl (h25.symm.trans e)))⟩

private theorem forbid {n k a b : ℕ} (hk : Squarefree k) (hn : repeatHit n a b)
    (he : n = k + 2^a + 2^b + 2^a) : False := by
  have aux (p : ℕ) (hp : ¬ IsUnit p)
      (h : n ≡ 2^a + 2^b + 2^a [MOD p*p]) : False := by
    have hr : k + (2^a + 2^b + 2^a) ≡ 0 + (2^a + 2^b + 2^a) [MOD p*p] := by
      rw [zero_add, show k + (2^a + 2^b + 2^a) = n by omega]
      exact h
    exact hp (hk p (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hr)))
  rcases hn with h|h|h
  · exact aux 3 (by decide) h
  · exact aux 5 (by decide) h
  · exact aux 11 (by decide) h

/-- The one-power hypothesis is only needed in a fixed window ending at n. -/
theorem three_transfer_away {n d B : ℕ} (hd : d ≤ 1) (hn : Odd n) (ha45 : ¬ 5445 ∣ n)
    (hB : B + 2^41 + 2^31 ≤ n)
    (H : ∀ m : ℕ, Odd m → B ≤ m → m < n → n ≤ m + 2^41 + 2^31 →
        ∃ k l : ℕ, Squarefree k ∧ d ≤ l ∧ m = k + 2^l) :
    ∃ k a b l : ℕ, Squarefree k ∧ d ≤ a ∧ 1 ≤ a ∧ a < b ∧ b ≤ 41 ∧ 2^a + 2^b ≤ 2^41 + 2^31 ∧
      d ≤ l ∧ l ≠ a ∧ l ≠ b ∧ n = k + 2^a + 2^b + 2^l := by
  obtain ⟨a,b,ha,hab,hb,hs,hu,hv⟩ := pair_choice_away n ha45
  have pp : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
  have hmo : Odd (n-2^a-2^b) := by
    rw [Nat.odd_iff] at hn ⊢
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    rw [hi,pow_succ] at hs ⊢
    rw [hj,pow_succ] at hs ⊢
    omega
  have hm : n-2^a-2^b < n := lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.sub_lt (by omega) pp)
  obtain ⟨k,l,hk,hl,he⟩ := H _ hmo (by omega) hm (by omega)
  refine ⟨k,a,b,l,hk,by omega,ha,hab,hb,hs,hl,?_,?_,by omega⟩
  · rintro rfl
    exact forbid hk hu (by omega)
  · rintro rfl
    exact forbid hk hv (by omega)

end Erdos11

#print axioms Erdos11.pair_choice_away
#print axioms Erdos11.three_transfer_away
