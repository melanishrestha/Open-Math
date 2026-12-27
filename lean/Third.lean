module

public import Erdos11
public import Mathlib.Data.Nat.ModEq

/-!
# From one power to three distinct powers

Two selected shifts make both repeated exponents impossible modulo small
prime squares. The input for the one-power problem stays close to n.
-/

@[expose] public section
namespace Erdos11

private abbrev Hit (n j i : ℕ) : Prop :=
  n % 9 = (2^j + 2^i + 2^j) % 9 ∨
  n % 25 = (2^j + 2^i + 2^j) % 25 ∨
  n % 121 = (2^j + 2^i + 2^j) % 121

-- Each pair was found by testing b in increasing order, then a < b.
-- For residues modulo 225 divisible by 9, the first list is unused.
private def first : List (ℕ × ℕ) := [
    (1, 2), (13, 33), (14, 34), (2, 8), (15, 35), (1, 6), (1, 7), (23, 24), (16, 36), (1, 2),
    (2, 7), (14, 15), (2, 8), (26, 29), (24, 25), (1, 7), (17, 37), (6, 26), (1, 2), (11, 31),
    (3, 8), (2, 8), (15, 16), (4, 24), (1, 7), (4, 13), (27, 30), (1, 2), (25, 26), (20, 21),
    (2, 8), (1, 21), (18, 38), (1, 7), (7, 27), (1, 2), (1, 2), (7, 8), (12, 32), (2, 8),
    (4, 9), (11, 14), (1, 7), (22, 25), (16, 17), (1, 2), (5, 25), (10, 30), (2, 8), (3, 23),
    (5, 14), (1, 7), (28, 31), (20, 40), (1, 2), (4, 5), (1, 21), (2, 8), (21, 22), (12, 13),
    (1, 7), (9, 29), (2, 22), (1, 2), (19, 39), (11, 12), (2, 8), (20, 23), (8, 28), (4, 6),
    (2, 3), (10, 11), (1, 2), (18, 21), (8, 9), (2, 8), (13, 33), (14, 34), (1, 7), (15, 35),
    (5, 10), (1, 2), (12, 15), (16, 36), (2, 8), (10, 15), (23, 26), (1, 7), (17, 18), (4, 5),
    (1, 2), (17, 37), (6, 26), (1, 3), (11, 31), (7, 12), (1, 7), (4, 7), (4, 24), (1, 2),
    (6, 15), (7, 10), (2, 8), (14, 17), (29, 32), (1, 7), (1, 21), (18, 38), (1, 2), (7, 27),
    (5, 6), (1, 5), (2, 22), (12, 32), (1, 7), (2, 15), (22, 23), (1, 2), (13, 14), (25, 28),
    (2, 8), (5, 25), (10, 30), (1, 7), (3, 23), (3, 12), (1, 2), (19, 20), (20, 40), (2, 8),
    (12, 13), (6, 7), (1, 7), (10, 13), (21, 24), (1, 2), (9, 29), (2, 22), (5, 7), (19, 39),
    (3, 4), (1, 7), (11, 12), (8, 28), (1, 2), (10, 11), (19, 22), (3, 5), (9, 10), (17, 20),
    (1, 7), (13, 33), (14, 34), (1, 2), (15, 35), (9, 14), (2, 8), (3, 4), (16, 36), (1, 7),
    (6, 11), (3, 6), (1, 2), (6, 9), (13, 16), (2, 8), (17, 37), (6, 26), (1, 7), (11, 31),
    (1, 14), (1, 2), (24, 27), (4, 24), (2, 8), (2, 11), (18, 19), (1, 7), (5, 6), (9, 12),
    (1, 2), (1, 21), (18, 38), (2, 8), (7, 27), (9, 10), (2, 4), (16, 19), (12, 32), (1, 2),
    (8, 13), (2, 3), (2, 8), (2, 5), (5, 8), (1, 7), (5, 25), (10, 30), (1, 2), (3, 23),
    (1, 10), (2, 8), (8, 11), (20, 40), (1, 7), (8, 9), (15, 18), (1, 2), (1, 2), (1, 4),
    (2, 8), (9, 29), (2, 22), (1, 7), (19, 39), (7, 8), (1, 2), (6, 26), (8, 28), (3, 7),
    (6, 7), (5, 25), (2, 6), (4, 24), (3, 23)]

-- For n divisible by 9 this table is indexed by n modulo 121.
private def second : List (ℕ × ℕ) := [
    (1, 57), (21, 23), (22, 24), (30, 50), (23, 25), (16, 36), (31, 51), (3, 11), (24, 26), (8, 28),
    (17, 37), (7, 33), (1, 3), (12, 14), (4, 12), (25, 39), (25, 27), (22, 36), (9, 29), (25, 45),
    (18, 38), (6, 8), (8, 34), (12, 32), (2, 4), (11, 25), (13, 15), (17, 31), (5, 13), (13, 21),
    (26, 40), (28, 48), (1, 9), (5, 31), (23, 37), (23, 43), (10, 30), (15, 29), (26, 46), (21, 41),
    (19, 39), (19, 27), (7, 9), (21, 29), (9, 35), (3, 17), (13, 33), (9, 11), (3, 5), (10, 18),
    (12, 26), (23, 31), (14, 16), (17, 19), (18, 32), (1, 27), (6, 14), (3, 23), (14, 22), (5, 19),
    (27, 41), (20, 22), (29, 49), (15, 35), (2, 10), (7, 27), (6, 32), (11, 13), (24, 38), (21, 35),
    (24, 44), (5, 7), (11, 31), (10, 24), (16, 30), (12, 20), (27, 47), (4, 30), (22, 42), (14, 28),
    (20, 40), (18, 26), (20, 28), (2, 16), (8, 10), (9, 17), (22, 30), (16, 18), (10, 36), (2, 22),
    (4, 18), (19, 21), (14, 34), (6, 26), (10, 12), (20, 34), (4, 6), (9, 23), (11, 19), (3, 29),
    (13, 27), (17, 25), (1, 15), (8, 16), (15, 17), (1, 21), (18, 20), (5, 25), (19, 33), (8, 22),
    (2, 28), (16, 24), (7, 15), (31, 45), (4, 24), (7, 21), (15, 23), (30, 44), (6, 20), (29, 43),
    (28, 42)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem first_check : ∀ i : Fin 225, i.val % 9 ≠ 0 →
    let w := first.getD i.val (0,0)
    1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 57 ∧ 2^w.1 + 2^w.2 ≤ 2^57 + 2 ∧
    (i.val % 9 = (2^w.1+2^w.2+2^w.1) % 9 ∨
     i.val % 25 = (2^w.1+2^w.2+2^w.1) % 25) ∧
    (i.val % 9 = (2^w.2+2^w.1+2^w.2) % 9 ∨
     i.val % 25 = (2^w.2+2^w.1+2^w.2) % 25) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem second_check : ∀ i : Fin 121,
    let w := second.getD i.val (0,0)
    1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 57 ∧ 2^w.1 + 2^w.2 ≤ 2^57 + 2 ∧
    (i.val = (2^w.1+2^w.2+2^w.1) % 121) ∧
    (0 = (2^w.2+2^w.1+2^w.2) % 9) := by
  decide +kernel

private theorem choose_two (n : ℕ) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ 57 ∧ 2^a + 2^b ≤ 2^57 + 2 ∧
      Hit n a b ∧ Hit n b a := by
  by_cases h : n % 9 = 0
  · obtain ⟨ha,hab,hb,hs,hu,hv⟩ := second_check ⟨n%121, Nat.mod_lt n (by decide)⟩
    exact ⟨_,_,ha,hab,hb,hs,Or.inr (Or.inr hu),Or.inl (h.trans hv)⟩
  have h9 : n%225%9 = n%9 := Nat.mod_mod_of_dvd n (by decide)
  have h25 : n%225%25 = n%25 := Nat.mod_mod_of_dvd n (by decide)
  obtain ⟨ha,hab,hb,hs,hu,hv⟩ := first_check ⟨n%225,Nat.mod_lt n (by decide)⟩
    (fun hx => h (h9.symm.trans hx))
  exact ⟨_,_,ha,hab,hb,hs,hu.elim (fun e => Or.inl (h9.symm.trans e))
    (fun e => Or.inr (Or.inl (h25.symm.trans e))),hv.elim (fun e => Or.inl (h9.symm.trans e))
    (fun e => Or.inr (Or.inl (h25.symm.trans e)))⟩

private theorem forbid {n k a b : ℕ} (hk : Squarefree k) (hn : Hit n a b)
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
theorem three_transfer {n d B : ℕ} (hd : d ≤ 1) (hn : Odd n)
    (hB : B + 2^57 + 2 ≤ n)
    (H : ∀ m : ℕ, Odd m → B ≤ m → m < n → n ≤ m + 2^57 + 2 →
        ∃ k l : ℕ, Squarefree k ∧ d ≤ l ∧ m = k + 2^l) :
    ∃ k a b l : ℕ, Squarefree k ∧ d ≤ a ∧ 1 ≤ a ∧ a < b ∧ b ≤ 57 ∧
      d ≤ l ∧ l ≠ a ∧ l ≠ b ∧ n = k + 2^a + 2^b + 2^l := by
  obtain ⟨a,b,ha,hab,hb,hs,hu,hv⟩ := choose_two n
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
  refine ⟨k,a,b,l,hk,by omega,ha,hab,hb,hl,?_,?_,by omega⟩
  · rintro rfl
    exact forbid hk hu (by omega)
  · rintro rfl
    exact forbid hk hv (by omega)

open Filter in
/-- The eventual one-power proposition implies the eventual three-distinct-powers statement. -/
theorem eventually_three (H : erdos_11) :
    ∀ᶠ n : ℕ in atTop, Odd n →
      ∃ k a b l : ℕ, Squarefree k ∧ 1 ≤ a ∧ a < b ∧ b ≤ 57 ∧
        l ≠ a ∧ l ≠ b ∧ n = k + 2^a + 2^b + 2^l := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 H
  refine eventually_atTop.2 ⟨B + 2^57 + 2, ?_⟩
  intro n hn ho
  obtain ⟨k,a,b,l,hk,_,ha,hab,hb,_,hla,hlb,he⟩ :=
    three_transfer (d:=0) (by decide) ho hn (fun m hm h _ _ => by
      obtain ⟨k,l,hk,he⟩ := hB m h hm
      exact ⟨k,l,hk,Nat.zero_le _,he⟩)
  exact ⟨k,a,b,l,hk,ha,hab,hb,hla,hlb,he⟩

end Erdos11
#print axioms Erdos11.three_transfer
#print axioms Erdos11.eventually_three
