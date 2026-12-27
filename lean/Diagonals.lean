module

public import Mathlib.Tactic.NormNum.Prime
public import Orders
public import Stepanov

@[expose] public section

open Finset
namespace Erdos11
namespace Diagonal

private def len (t : Nat) : Nat := if t < 728 then 8 else if t < 1456 then 4 else 2

private def factors (t a : Nat) (l : List Nat) := l.foldl
  (fun b q => if t%q == 0 then b * (2^(t/q)-1) else b) a

private def head (t : Nat) := factors t 1 [2,3,5,7,11,13,17,19,23,29,31,37,41]
private def small (t : Nat) := (t+1)*(2*t+1)*(3*t+1)*(4*t+1)*(5*t+1)

def c (i : Nat) : Nat := 1+2^(4*i)
private def common (t i j : Nat) : Nat :=
  let n := 2^t-1
  Nat.gcd n ((c i)^t % n + n - (c j)^t % n)

private def test (t i j : Nat) : Bool :=
  let d := common t i j
  (d < 10^10 || d / Nat.gcd d (head t^8*small t^4) < 10^10) &&
    (t != 364 || d % 1093^2 != 0) && (t != 1755 || d % 3511^2 != 0)

private def pairs (w : Nat) := (List.range 8).flatMap fun j =>
  ((List.range j).filter fun i => i/w == j/w).map fun i => (i,j)

private def block (t : Nat) : Bool := (pairs (len t)).all fun ij => test t ij.1 ij.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem row1 : ∀ j : Fin 364, block (j.val+364) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem row2 : ∀ j : Fin 364, block (j.val+728) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem row3 : ∀ j : Fin 364, block (j.val+1092) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem row4 : ∀ j : Fin 364, block (j.val+1456) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem row5 : ∀ j : Fin 364, block (j.val+1820) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem row6 : ∀ j : Fin 364, block (j.val+2184) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
private theorem row7 : ∀ j : Fin 364, block (j.val+2548) = true := by decide +kernel

private theorem checked (t : ℕ) (ht : 364 ≤ t) (hu : t < 2912) : block t = true := by
  by_cases h1 : t < 728
  · simpa only [Nat.sub_add_cancel (by omega : 364 ≤ t)] using row1 ⟨t-364, by omega⟩
  by_cases h2 : t < 1092
  · simpa only [Nat.sub_add_cancel (by omega : 728 ≤ t)] using row2 ⟨t-728, by omega⟩
  by_cases h3 : t < 1456
  · simpa only [Nat.sub_add_cancel (by omega : 1092 ≤ t)] using row3 ⟨t-1092, by omega⟩
  by_cases h4 : t < 1820
  · simpa only [Nat.sub_add_cancel (by omega : 1456 ≤ t)] using row4 ⟨t-1456, by omega⟩
  by_cases h5 : t < 2184
  · simpa only [Nat.sub_add_cancel (by omega : 1820 ≤ t)] using row5 ⟨t-1820, by omega⟩
  by_cases h6 : t < 2548
  · simpa only [Nat.sub_add_cancel (by omega : 2184 ≤ t)] using row6 ⟨t-2184, by omega⟩
  simpa only [Nat.sub_add_cancel (by omega : 2548 ≤ t)] using row7 ⟨t-2548, by omega⟩

section
variable {p t i j : ℕ}

private theorem factors_coprime (hp : p.Prime) (ht : 364 ≤ t) (he : orderOf (2 : ZMod p) = t)
    (l : List ℕ) (hl : ∀ q ∈ l, 1 < q ∧ q ≤ 41) (a : ℕ) (ha : p.Coprime a) :
    p.Coprime (factors t a l) := by
  induction l generalizing a with
  | nil => exact ha
  | cons q l ih =>
    have hq := hl q (by simp)
    refine ih (fun z hz => hl z (by simp [hz])) _ ?_
    dsimp only
    split
    · apply ha.mul_right
      rw [hp.coprime_iff_not_dvd, ← order_dvd_mersenne, he]
      exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (by omega) (by omega))
        (Nat.div_lt_self (by omega) hq.1)
    · exact ha

private theorem no_test (hw : Wieferich p) (ht : t = squareOrder p)
    (hu : t < 2912) (h : test t i j = true) (hd : p^2 ∣ common t i j) : False := by
  have hl : 364 ≤ t := ht.symm ▸ wieferich_order_lower hw
  have he := (wieferich_prime_order_eq hw).trans ht.symm
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne] at h
  have h1 : p ≠ 1093 := by
    intro e
    subst p
    exact h.1.2.elim (fun hf => hf (ht.trans known_square_orders.1))
      (fun hf => hf (Nat.dvd_iff_mod_eq_zero.mp hd))
  have h2 : p ≠ 3511 := by
    intro e
    subst p
    exact h.2.elim (fun hf => hf (ht.trans known_square_orders.2))
      (fun hf => hf (Nat.dvd_iff_mod_eq_zero.mp hd))
  have big := wieferich_gt hw h1 h2
  have hb : 10^10 ≤ p^2 := Nat.pow_le_pow_left big.le 2
  have hn : 0 < 2^t-1 :=
    Nat.sub_pos_of_lt (lt_trans (by omega : 1 < t) Nat.lt_two_pow_self)
  have hpos : 0 < common t i j := Nat.gcd_pos_of_pos_left _ hn
  rcases h.1.1 with hlt | hlt
  · exact (hb.trans (Nat.le_of_dvd hpos hd)).not_gt hlt
  have hh : p.Coprime (head t) := by
    apply factors_coprime hw.1 hl he
    · decide +kernel
    · simp
  have hs : p.Coprime (small t) := by
    have aux (x : ℕ) (h : 0 < x) (hx : x < p) : p.Coprime x :=
      hw.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h hx)
    simp only [small, Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact aux _ (by omega) (by omega)
  let d := common t i j
  let g := Nat.gcd d (head t^8 * small t^4)
  have hg : p.Coprime g := hw.1.coprime_iff_not_dvd.mpr fun hf =>
    hw.1.coprime_iff_not_dvd.mp ((hh.pow_right 8).mul_right (hs.pow_right 4))
      (hf.trans (Nat.gcd_dvd_right ..))
  have hg' : g ∣ d := Nat.gcd_dvd_left ..
  have hu' : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hpos hg')
    (Nat.pos_of_dvd_of_pos hg' hpos)
  have hm : p^2 ∣ d / g := (hg.pow_left 2).dvd_of_dvd_mul_right
    (by rw [Nat.div_mul_cancel hg']; exact hd)
  exact (hb.trans (Nat.le_of_dvd hu' hm)).not_gt hlt

private theorem common_dvd (hw : Wieferich p) (ht : t = squareOrder p)
    (h : c i ^ t ≡ c j ^ t [MOD p^2]) : p^2 ∣ common t i j := by
  let n := 2^t-1
  have hd : p^2 ∣ n := (order_dvd_mersenne _ t).mp (ht.symm ▸ dvd_refl _)
  have ht' : 364 ≤ t := ht.symm ▸ wieferich_order_lower hw
  have hn : 0 < n := Nat.sub_pos_of_lt (lt_trans (by omega : 1 < t) Nat.lt_two_pow_self)
  apply Nat.dvd_gcd hd
  have h1 := (Nat.mod_modEq (c j ^ t) n).of_dvd hd
  have h2 := (Nat.mod_modEq (c i ^ t) n).of_dvd hd
  have h3 : c i ^ t % n + n ≡ c i ^ t % n [MOD p^2] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left (c i ^ t % n)
  have h4 := (Nat.mod_lt (c j ^ t) hn).le.trans (Nat.le_add_left n (c i ^ t % n))
  exact (Nat.modEq_iff_dvd' h4).mp (h1.trans (h.symm.trans (h2.symm.trans h3.symm)))

private theorem indexed_separation (hw : Wieferich p)
    (ht : t = squareOrder p) (hu : t < 2912) (hij : i < j) (hj : j < 8)
    (he : i / len t = j / len t) (h : c i ^ t ≡ c j ^ t [MOD p^2]) : False := by
  have hi : (i,j) ∈ pairs (len t) :=
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr
      ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hij, beq_iff_eq.mpr he⟩, rfl⟩⟩
  have hl : 364 ≤ t := ht.symm ▸ wieferich_order_lower hw
  exact no_test hw ht hu (List.all_eq_true.mp (checked t hl hu) _ hi) (common_dvd hw ht h)

noncomputable def tags (p r : ℕ) : Finset ℕ :=
  (range 8).filter fun i => c i ^ squareOrder p ≡ r ^ squareOrder p [MOD p^2]

private theorem tag_of_hit {r k : ℕ} (hi : i < 8)
    (h : c i * 2^k ≡ r [MOD p^2]) : i ∈ tags p r := by
  refine mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩
  have ht : 2^squareOrder p ≡ 1 [MOD p^2] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact pow_orderOf_eq_one _
  have hk : (2^k)^squareOrder p ≡ 1 [MOD p^2] := by
    rw [← pow_mul, pow_mul']
    simpa using ht.pow k
  have he := h.pow (squareOrder p)
  rw [mul_pow] at he
  exact (by simpa using hk.mul_left (c i ^ squareOrder p) :
    (c i ^ squareOrder p) * (2^k)^squareOrder p ≡ c i ^ squareOrder p [MOD p^2]).symm.trans he

theorem tags_bound (hw : Wieferich p) (r : ℕ) :
    (tags p r).card ≤ squareOrder p / 364 := by
  let t := squareOrder p
  have hl : 364 ≤ t := wieferich_order_lower hw
  by_cases hu : t < 2912
  · have h : (tags p r).card ≤ (range (t / 364)).card := by
      refine card_le_card_of_injOn (fun k => k / len t) ?_ ?_
      · intro i hi
        have hi' := mem_range.mp (mem_filter.mp hi).1
        apply mem_range.mpr
        dsimp only
        unfold len
        split_ifs <;> omega
      · intro i hi j hj he
        obtain ⟨hi',hi''⟩ := mem_filter.mp hi
        obtain ⟨hj',hj''⟩ := mem_filter.mp hj
        rcases lt_trichotomy i j with h | h | h
        · exact (indexed_separation hw rfl hu h (mem_range.mp hj') he
            (hi''.trans hj''.symm)).elim
        · exact h
        · exact (indexed_separation hw rfl hu h (mem_range.mp hi') he.symm
            (hj''.trans hi''.symm)).elim
    exact h.trans (card_range _).le
  have he := card_le_card (show tags p r ⊆ range 8 from filter_subset ..)
  rw [card_range] at he
  change _ ≤ t / 364
  omega

theorem weight_bound (hw : Wieferich p) (r : ℕ) :
    (∑ i ∈ range 8, if i ∈ tags p r then 1 / (squareOrder p : ℚ) else 0) ≤ 1 / 364 := by
  have h := Nat.mul_le_of_le_div _ _ _ (tags_bound hw r)
  have hl := squareOrder_pos hw.1 hw.2.1
  rw [← sum_filter, show (range 8).filter (· ∈ tags p r) = tags p r from by
    ext i; simp only [mem_filter, tags]; tauto,
    sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul]
  exact_mod_cast h

end

def primes (i : ℕ) : List ℕ :=
  ([[], [17], [257], [17,241], [65537], [17,61681], [97,257,673],
    [17,15790321]] : List (List ℕ))[i]?.getD []

def ord (p : ℕ) : ℕ :=
  if p = 17 then 8 else if p = 257 then 16 else if p = 241 then 24 else
    if p = 65537 then 32 else if p = 61681 then 40 else if p = 15790321 then 56 else 48

def loss (i : ℕ) : ℚ :=
  ((primes i).map fun p => 1 / (ord p : ℚ)).sum

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem table : ∀ i : Fin 8,
    (primes i).Nodup ∧ c i = (if i.val = 0 then 2 else 1) * (primes i).prod ∧
    ∀ p ∈ primes i, (p = 15790321 ∨ p ∈ [17,257,241,65537,61681,97,673]) ∧ ¬p^2 ∣ c i ∧ 0 < ord p ∧
      ∀ m ∈ List.range (ord p), m = 0 ∨ (2^m-1)%p ≠ 0 := by decide +kernel

private theorem sum_loss : (∑ i ∈ range 8, loss i) = 2629 / 3360 := by
  simp only [Finset.sum_range_succ, sum_range_zero]
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
private theorem factor_prime {p : ℕ} (h : p = 15790321 ∨ p ∈ [17,257,241,65537,61681,97,673]) : p.Prime := by
  rcases h with rfl | h
  · exact Mathlib.Tactic.Primality.prime_of_lucasCheck
      (a := 19) (factorization := [(2,4),(3,2),(5,1),(7,1),(13,1),(241,1)])
      (by decide +kernel) (by decide +kernel)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private theorem list_prime {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hl : ∀ x ∈ l, x.Prime) (hd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons q l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hl q (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hl x (by simp [hx])) h))

private theorem exceptional {p i : ℕ} (hp : p.Prime) (ho : Odd p) (hi : i < 8) (hd : p ∣ c i) :
    p ∈ primes i := by
  have aux := table ⟨i,hi⟩
  rw [aux.2.1] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · split at h
    · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      exact ((by decide : ¬Odd 2) ho).elim
    · exact (hp.not_dvd_one h).elim
  · exact list_prime hp _ (fun x hx => factor_prime (aux.2.2 x hx).1) h

private theorem prime_order {p i : ℕ} (hi : i < 8) (h : p ∈ primes i) (ho : Odd p) :
    0 < ord p ∧ ord p ≤ orderOf (2 : ZMod p) ∧ ¬p^2 ∣ c i := by
  obtain ⟨hp,hne,hor,hb⟩ := (table ⟨i,hi⟩).2.2 _ h
  refine ⟨hor, ?_, hne⟩
  have hp := factor_prime hp
  have hpos := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho) (Nat.sub_pos_of_lt hp.one_lt)
  exact le_of_not_gt fun hf => (hb _ (List.mem_range.mpr hf)).elim
    hpos.ne' fun ne => ne (Nat.dvd_iff_mod_eq_zero.mp ((order_dvd_mersenne p _).mp (dvd_refl _)))

section
variable {p i r L : ℕ}

def hits (L p r i : ℕ) : Finset ℕ :=
  (range L).filter fun k => c i * 2^k ≡ r [MOD p^2]

private theorem class_bound {m : ℕ}
    (hm : 0 < m) (hd : m ∣ L)
    (h : ∀ a b, c i * 2^a ≡ c i * 2^b [MOD p^2] → a ≡ b [MOD m]) :
    ((hits L p r i).card : ℚ) ≤ (L : ℚ) * (1 / m) := by
  have hc : (hits L p r i).card ≤ (range (L/m)).card := by
    refine card_le_card_of_injOn (fun k => k/m) ?_ ?_
    · intro k hk
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel hd]
      exact mem_range.mp (mem_filter.mp hk).1
    · intro a ha b hb he
      have hmod : a % m = b % m := h a b
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have ha' := Nat.mod_add_div a m
      dsimp only at he
      rw [he, hmod] at ha'
      exact ha'.symm.trans (Nat.mod_add_div b m)
  rw [card_range] at hc
  have he := Nat.le_trans (Nat.mul_le_mul_right m hc) (Nat.div_mul_cancel hd).le
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast he

private theorem exceptional_hits (hp : p.Prime) (ho : Odd p) (hi : i < 8)
    (hd : squareOrder p ∣ L) (he : p ∣ c i) :
    ((hits L p r i).card : ℚ) ≤ (L : ℚ) * (1 / ord p) := by
  obtain ⟨hpos,hle,hh⟩ := prime_order hi (exceptional hp ho hi he) ho
  have hd' : orderOf (2 : ZMod p) ∣ L := by
    refine dvd_trans ((order_dvd_mersenne _ _).mpr ?_) hd
    exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans
      ((order_dvd_mersenne (p^2) _).mp (dvd_refl _))
  apply le_trans (b := (L : ℚ) * (1 / orderOf (2 : ZMod p)))
  · apply class_bound (hpos.trans_le hle) hd'
    intro a b h
    obtain ⟨k,hk⟩ := he
    have cop : p.Coprime k := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hdv
      exact hh (by rw [hk, sq]; exact Nat.mul_dvd_mul_left p hdv)
    rw [hk, mul_assoc, mul_assoc, sq] at h
    have h' := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.mul_left_cancel' hp.ne_zero h)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h'
    let : NeZero p := ⟨hp.ne_zero⟩
    have hu := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
    rw [Nat.cast_ofNat] at hu
    exact hu.isOfFinOrder.pow_eq_pow_iff_modEq.mp h'
  · exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hle))
      (Nat.cast_nonneg _)

noncomputable def weight (p r i : ℕ) : ℚ :=
  if i ∈ tags p r then 1 / (squareOrder p : ℚ) else 0

def charge (p i : ℕ) : ℚ :=
  if p ∈ primes i then 1 / (ord p : ℚ) else 0

theorem hits_bound (hp : p.Prime) (ho : Odd p) (hi : i < 8)
    (hd : squareOrder p ∣ L) (r : ℕ) :
    ((hits L p r i).card : ℚ) ≤ (L : ℚ) * (weight p r i + charge p i) := by
  have hh : 0 ≤ weight p r i := by unfold weight; split <;> positivity
  have hc : 0 ≤ charge p i := by unfold charge; split <;> positivity
  by_cases he : p ∣ c i
  · refine le_trans (exceptional_hits hp ho hi hd he) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [charge, ite_eq_left (exceptional hp ho hi he)]
    exact le_add_of_nonneg_left hh
  by_cases ht : i ∈ tags p r
  · refine le_trans (b := (L : ℚ) * (1 / squareOrder p)) ?_ ?_
    · apply class_bound (squareOrder_pos hp ho) hd
      intro a b h
      exact (pow_two_modEq_iff hp ho a b).mp
        (Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr he).pow_left 2) h)
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [weight, ite_eq_left ht]
      exact le_add_of_nonneg_right hc
  have hz : hits L p r i = ∅ := eq_empty_of_forall_notMem
    fun _ hm => ht (tag_of_hit hi (mem_filter.mp hm).2)
  rw [hz,card_empty,Nat.cast_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hh hc)

private theorem charge_bound (hi : i < 8) (P : Finset ℕ) :
    (∑ p ∈ P, charge p i) ≤ loss i := by
  unfold charge loss
  rw [← sum_filter, ← List.sum_toFinset _ (table ⟨i,hi⟩).1]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun p h => List.mem_toFinset.mpr (mem_filter.mp h).2
  · intros
    positivity

end

end Diagonal

open scoped Classical

variable {P : Finset ℕ} {r : ℕ → ℕ}

namespace Diagonal

theorem row_budget (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r)
    {i : ℕ} (hi : i < 8) :
    667 / 1000 - loss i < ∑ p ∈ P.filter Wieferich, weight p (r p) i := by
  let L := coverPeriod P
  let H := fun p => hits L p (r p) i
  have hL : 0 < L := coverPeriod_positive hp
  have sub : range L ⊆ P.biUnion H := by
    intro k hk
    obtain ⟨p,hp,he⟩ := hc (k,4*i+k)
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hk,?_⟩⟩
    rwa [c, add_mul, one_mul, ← pow_add]
  have hc' : L ≤ ∑ p ∈ P, (H p).card := by
    simpa only [card_range] using (card_le_card sub).trans card_biUnion_le
  have full : 1 ≤ (∑ p ∈ P, weight p (r p) i) + ∑ p ∈ P, charge p i := by
    apply le_of_mul_le_mul_left _ (show 0 < (L : ℚ) by positivity)
    rw [mul_one, ← sum_add_distrib, mul_sum]
    calc
      _ ≤ ((∑ p ∈ P, (H p).card : ℕ) : ℚ) := by exact_mod_cast hc'
      _ ≤ _ := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun p h => hits_bound (hp _ h).1 (hp _ h).2 hi
          (dvd_lcm (f := squareOrder) h) _
  rw [← sum_filter_add_sum_filter_not P Wieferich] at full
  have he : (∑ p ∈ P.filter (fun p => ¬Wieferich p), weight p (r p) i) < 333/1000 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) (ordinary_mass
      (fun _ h => hp _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2))
    intro p h
    unfold weight
    split <;> first | exact le_rfl | positivity
  linarith [charge_bound hi P]

private theorem total_budget (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    1658 ≤ (P.filter Wieferich).card := by
  have hl : (∑ i ∈ range 8, (667 / 1000 - loss i)) <
      ∑ i ∈ range 8, ∑ p ∈ P.filter Wieferich, weight p (r p) i :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by decide))
      (fun i h => row_budget hp hc (mem_range.mp h))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_loss, sum_comm] at hl
  have hu : (∑ p ∈ P.filter Wieferich, ∑ i ∈ range 8, weight p (r p) i) ≤
      ∑ _p ∈ P.filter Wieferich, (1 / 364 : ℚ) :=
    sum_le_sum fun p h => weight_bound (mem_filter.mp h).2 (r p)
  rw [sum_const, nsmul_eq_mul] at hu
  have hb : 1657 < ((P.filter Wieferich).card : ℚ) := by linarith
  exact_mod_cast hb

end Diagonal

theorem pair_cover_diagonals (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1 + 2^ij.2) P r) :
    ∃ W ⊆ P, 1658 ≤ W.card ∧ ∀ p ∈ W, Wieferich p :=
  ⟨P.filter Wieferich, filter_subset _ _, Diagonal.total_budget hp hc,
    fun _ h => (mem_filter.mp h).2⟩

theorem pair_step_gt_16573 {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : ∀ t : ℕ, ¬ Two (a + d*t)) : 10^16573 < d := by
  obtain ⟨P,hp,hdiv,r,hc⟩ := two_progression_cover hd ha h
  obtain ⟨W,hsub,hw,hall⟩ := pair_cover_diagonals hp hc
  rw [show 16573 = ((1658:ℕ)-2)*10+13 by decide]
  exact wieferich_step_gt_of_card hd hall (fun p ph => hdiv p (hsub ph)) (by decide) hw

open Filter in
theorem frequent_grid_of_step_16573 {a d : ℕ} (hd : 0 < d) (ha : Odd a)
    (h : d ≤ 10^16573) (K B : ℕ) :
    ∃ᶠ t : ℕ in atTop, Odd (a+d*t) ∧ powerGrid (a+d*t) K B := by
  rw [show 16573 = ((1658:ℕ)-2)*10+13 by decide] at h
  exact frequent_grid_of_cover_bound hd ha
    (fewWieferichSquares_of_bound hd (by decide : 2 ≤ 1658) h) pair_cover_diagonals K B

#print axioms Erdos11.Diagonal.tags_bound
#print axioms Erdos11.Diagonal.weight_bound
#print axioms Erdos11.Diagonal.hits_bound
#print axioms Erdos11.Diagonal.row_budget
#print axioms Erdos11.pair_cover_diagonals
#print axioms Erdos11.pair_step_gt_16573
#print axioms Erdos11.frequent_grid_of_step_16573

end Erdos11
end
