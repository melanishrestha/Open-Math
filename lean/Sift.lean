module

public import PowerSquares

@[expose] public section
open Finset Filter
namespace Erdos11

def UniformGap (d : ℚ) : Prop :=
  ∀ P, OddPrimes P → ∀ c, d ≤ gap P c

def WindowGap (d : ℚ) (L B : ℕ) : Prop :=
  ∀ P, OddPrimes P → (∀ p ∈ P, squareOrder p ≤ B) →
    ∀ (c : ℕ → ℕ) (S : Finset ℕ), (∀ i < L, i ∈ S ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p]) →
      L*d ≤ (S.card : ℚ)

theorem hitClass_interval {p : ℕ} (hp : 0 < squareOrder p) (L r : ℕ) :
    ((hitClass L p r).card:ℚ) ≤ L * (1/(squareOrder p:ℚ)) + 1 := by
  let d := squareOrder p
  let U := (L/d+1)*d
  have h1 : L ≤ U := by
    dsimp [U]
    rw [Nat.succ_mul,mul_comm (L/d)]
    have hmod : L%d < d := Nat.mod_lt _ hp
    have := Nat.mod_add_div L d
    omega
  have h2 : U ≤ L + d := by
    unfold U
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hp' : (0:ℚ) < d := by exact_mod_cast hp
  have hle : hitClass L p r ⊆ hitClass U p r :=
    filter_subset_filter _ (range_mono h1)
  refine (Nat.cast_le.mpr (card_le_card hle)).trans
    ((hitClass_bound hp r (dvd_mul_left _ _)).trans ?_)
  change (U:ℚ) * (1/d) ≤ L*(1/d)+1
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,div_add_one hp'.ne',
    div_le_div_iff_of_pos_right hp']
  exact_mod_cast h2

theorem hitClass_prefix {L p C : ℕ} (h : 0 < squareOrder p)
    (hu : squareOrder p ≤ C*L) (r : ℕ) :
    ((hitClass L p r).card : ℚ) ≤ ((C:ℚ)+1) * L * (1 / squareOrder p) := by
  refine (hitClass_interval h L r).trans ?_
  have h' : (0:ℚ) < squareOrder p := by exact_mod_cast h
  have ht : (1:ℚ) ≤ C*L * (1/squareOrder p) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ h',one_mul]
    exact_mod_cast hu
  linarith only [ht]

theorem sieve_remainder {d : ℚ} {A P S : Finset ℕ} {L C : ℕ} {c : ℕ → ℕ}
    (hd : 0 < d) (ha : OddPrimes A) (hp : OddPrimes P) (hg : d ≤ gap A c)
    (hC : ∀ p ∈ P, squareOrder p ≤ C*L)
    (hS : ∀ i < L, i ∈ S ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p]) :
    ((L:ℚ)-coverPeriod A)*d ≤
      (S.card:ℚ) + ((C:ℚ)+1)*L*(∑ p ∈ P \ A, 1/(squareOrder p:ℚ)) := by
  let D := coverPeriod A
  have hD : 0 < D := coverPeriod_positive ha
  have hd' : (0:ℚ) < D := by exact_mod_cast hD
  have hbound := count_lift_range ha c hS
  have small : ((L:ℚ)-D)*d ≤ (↑(missed A c).card : ℚ) * ↑(L/D) := by
    have hmiss : d*(D:ℚ) ≤ (missed A c).card := (le_div_iff₀ hd').mp hg
    have hbd : (L:ℚ)-D ≤ D * (↑(L/D):ℚ) := by
      rw [sub_le_iff_le_add]
      have ht := Nat.mod_add_div L D
      have hr := Nat.mod_lt L hD
      exact_mod_cast (by omega : L ≤ D*(L/D)+D)
    calc
      _ ≤ (D * (↑(L/D):ℚ))*d := mul_le_mul_of_nonneg_right hbd hd.le
      _ = d*D*↑(L/D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmiss (by positivity)
  have hcast : (↑(missed A c).card : ℚ) * ↑(L/D) ≤
      S.card + (↑(∑ p ∈ P \ A, (hitClass L p (c p)).card) : ℚ) := by
    exact_mod_cast hbound
  refine (small.trans hcast).trans (add_le_add_right ?_ _)
  rw [Nat.cast_sum,mul_sum]
  exact sum_le_sum fun p ph => by
    have hm := (mem_sdiff.mp ph).1
    exact hitClass_prefix (squareOrder_pos (hp p hm).1 (hp p hm).2) (hC p hm) _

#print axioms Erdos11.sieve_remainder

theorem UniformGap.windows {d ε : ℚ} (g : UniformGap d) (hd : 0 < d) (he : 0 < ε)
    (C : ℕ) : ∀ᶠ L : ℕ in atTop, WindowGap (d-ε) L (C*L) := by
  let e := ε/2/((C:ℚ)+1)
  have he' : 0 < e := by unfold e; positivity
  have gf : GapFloor d := fun P hp c _ => g P hp c
  obtain ⟨_,ht⟩ := gf.bounded_tail hd
  obtain ⟨N,hN⟩ := ht.cauchy he'
  let A := (range (N+1)).filter (fun p => p.Prime ∧ Odd p)
  have ha : OddPrimes A := fun _ h => (mem_filter.mp h).2
  let D := coverPeriod A
  obtain ⟨l,hl⟩ := exists_nat_gt ((D:ℚ)*d/(ε/2))
  refine eventually_atTop.mpr ⟨l,?_⟩
  intro L hL P hp hC c S hS
  have hl' : (D:ℚ)*d ≤ L*(ε/2) := by
    exact ((div_lt_iff₀ (by positivity : 0 < ε/2)).mp
      (hl.trans_le (by exact_mod_cast hL : (l:ℚ) ≤ L))).le
  have htail := hN (P \ A) (fun p h => hp p (mem_sdiff.mp h).1) (by
    intro p ph
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ph
    exact lt_of_not_ge fun hu => hn (mem_filter.mpr ⟨mem_range.mpr (by omega), hp p hm⟩))
  have H := sieve_remainder hd ha hp (g A ha c) hC hS
  have hb := mul_le_mul_of_nonneg_left htail (by positivity : (0:ℚ) ≤ ((C:ℚ)+1)*L)
  have heq : ((C:ℚ)+1)*L*e = L*(ε/2) := by unfold e; field_simp
  dsimp only [D] at hl'
  linarith only [hl',H,hb,heq]

theorem uniformGap_of_windows {d : ℚ} (h : ∃ᶠ L : ℕ in atTop, WindowGap d L L) :
    UniformGap d := by
  intro P hp c
  obtain ⟨L,hl,hL⟩ := (h.and_eventually (eventually_gt_atTop (P.sup squareOrder))).exists
  have hpos : (0:ℚ) < L := by exact_mod_cast (Nat.zero_le _).trans_lt hL
  obtain ⟨S,b,_,hs,hb⟩ := slide_gap (range L) P hp c
  rw [card_range] at hs
  have hx := hl P hp (fun _ h => (le_sup (f := squareOrder) h).trans hL.le) b S
    (fun i hi => hb i (mem_range.mpr hi))
  have hc : (S.card:ℚ) ≤ L * gap P c := by exact_mod_cast hs
  exact le_of_mul_le_mul_left (hx.trans hc) hpos

theorem uniformGap_iff_windows :
    (∃ d : ℚ, 0 < d ∧ UniformGap d) ↔
      ∃ d : ℚ, 0 < d ∧ ∃ᶠ L : ℕ in atTop, WindowGap d L L := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨d-d/2,by linarith,?_⟩
    simpa only [one_mul] using (h.windows hd (by positivity : 0 < d/2) 1).frequently
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,uniformGap_of_windows h⟩

#print axioms Erdos11.hitClass_interval
#print axioms Erdos11.hitClass_prefix
#print axioms Erdos11.UniformGap.windows
#print axioms Erdos11.uniformGap_of_windows
#print axioms Erdos11.uniformGap_iff_windows

noncomputable def sift (n a L B : ℕ) : Finset ℕ := by
  classical
  exact (range L).filter fun i => ∀ p : ℕ, p.Prime → Odd p → squareOrder p ≤ B →
    ¬ 2^(i+1)+a ≡ n [MOD p^2]

theorem mem_sift {n a L B i : ℕ} : i ∈ sift n a L B ↔
    i < L ∧ ∀ p : ℕ, p.Prime → Odd p → squareOrder p ≤ B → ¬ 2^(i+1)+a ≡ n [MOD p^2] := by
  classical
  rw [sift, mem_filter, mem_range]

theorem row_class {p : ℕ} (hp : p.Prime) (ho : Odd p) (n a : ℕ) :
    ∃ c : ℕ, ∀ i : ℕ, 2^(i+1)+a ≡ n [MOD p^2] → i ≡ c [MOD squareOrder p] := by
  by_cases h : ∃ i : ℕ, 2^(i+1)+a ≡ n [MOD p^2]
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,fun i hi => Nat.ModEq.add_right_cancel' 1 ((pow_two_modEq_iff hp ho _ _).mp
      (Nat.ModEq.add_right_cancel' a (hi.trans hj.symm)))⟩
  · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem order_range {p B : ℕ} (hp : p.Prime) (ho : Odd p) (h : squareOrder p ≤ B) :
    p < 2^B := by
  have hs := squareOrder_pos hp ho
  have hd := (order_dvd_mersenne (p^2) _).mp (dvd_refl (squareOrder p))
  have ht : 1 < (2:ℕ)^squareOrder p := Nat.one_lt_pow hs.ne' (by decide)
  have hle := Nat.le_of_dvd (by omega : 0 < (2:ℕ)^squareOrder p-1) hd
  have := Nat.le_self_pow (by decide : 2 ≠ 0) p
  exact lt_of_lt_of_le (by omega : p < 2^squareOrder p)
    (Nat.pow_le_pow_right (by decide) h)

theorem WindowGap.sift_count {d : ℚ} {L B : ℕ} (h : WindowGap d L B) (n a : ℕ) :
    L*d ≤ ((sift n a L B).card : ℚ) := by
  classical
  let P := (range (2^B)).filter fun p => p.Prime ∧ Odd p ∧ squareOrder p ≤ B
  have hp : OddPrimes P := fun p h =>
    ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  choose! c hc using fun p ph => row_class (hp p ph).1 (hp p ph).2 n a
  apply h P hp (fun _ ph => (mem_filter.mp ph).2.2.2) c
  intro i hi
  by_cases hs : i ∈ sift n a L B
  · exact Or.inl hs
  right
  rw [mem_sift, and_iff_right hi] at hs
  push Not at hs
  obtain ⟨p,hp,ho,ht,hp'⟩ := hs
  have ph : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (order_range hp ho ht),hp,ho,ht⟩
  exact ⟨p,ph,hc p ph i hp'⟩

theorem odd_crt_interval {P : Finset ℕ} (hp : OddPrimes P) (r : ℕ → ℕ) (N : ℕ) :
    ∃ n ∈ Ico N (N + ∏ p ∈ insert 2 P, p^2), Odd n ∧
      ∀ p ∈ P, n ≡ r p [MOD p^2] := by
  let Q := insert 2 P
  let b := fun p => if p = 2 then 1 else r p
  let c := fun p => b p + p^2*N - N
  have hprime (p : ℕ) (h : p ∈ Q) : p.Prime := by
    rcases mem_insert.mp h with rfl | h
    · exact Nat.prime_two
    · exact (hp p h).1
  have hn (p : ℕ) (h : p ∈ Q) : p^2 ≠ 0 := pow_ne_zero _ (hprime p h).ne_zero
  have hcop : Set.Pairwise (Q : Set ℕ) (fun p q => (p^2).Coprime (q^2)) :=
    fun p h q k ne => Nat.coprime_pow_primes 2 2 (hprime p h) (hprime q k) ne
  let x := Nat.chineseRemainderOfFinset c (fun p => p^2) Q hn hcop
  have hx (p : ℕ) (h : p ∈ Q) : N+x.val ≡ b p [MOD p^2] := by
    have hN : N ≤ b p+p^2*N := (Nat.le_mul_of_pos_left N
      (pow_pos (hprime p h).pos _)).trans (Nat.le_add_left ..)
    have h' := (x.prop p h).add_left N
    dsimp only [c] at h'
    rw [Nat.add_sub_of_le hN] at h'
    exact h'.trans (Nat.add_mul_mod_self_left ..)
  refine ⟨N+x.val,mem_Ico.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left
    (Nat.chineseRemainderOfFinset_lt_prod c _ hn hcop) _⟩,?_,?_⟩
  · exact Nat.odd_iff.mpr ((hx 2 (mem_insert_self ..)).of_dvd (by decide : 2 ∣ (2:ℕ)^2))
  intro p h
  have hne : p ≠ 2 := by have := Nat.odd_iff.mp (hp p h).2; omega
  simpa only [b,ite_eq_right hne] using hx p (mem_insert_of_mem h)

theorem sift_minimum {P : Finset ℕ} (hp : OddPrimes P) (c : ℕ → ℕ)
    (N L B : ℕ) (hB : P.sup squareOrder ≤ B) :
    ∃ n ∈ Ico N (N + ∏ p ∈ insert 2 P, p^2), Odd n ∧
      ((sift n 0 L B).card : ℚ) ≤ L * gap P c := by
  obtain ⟨S,b,_,hs,hb⟩ := slide_gap (range L) P hp c
  rw [card_range] at hs
  obtain ⟨n,hn,ho,h⟩ := odd_crt_interval hp (fun p => 2^(b p+1)) N
  refine ⟨n,hn,ho,(Nat.cast_le.mpr (card_le_card (t:=S) ?_)).trans ?_⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_sift.mp hi
    rcases hb i (mem_range.mpr hi) with hh|⟨p,ph,hp'⟩
    · exact hh
    apply False.elim (hi' p (hp p ph).1 (hp p ph).2
      ((le_sup (f:=squareOrder) ph).trans hB) ?_)
    rw [add_zero]
    exact ((pow_two_modEq_iff (hp p ph).1 (hp p ph).2 _ _).mpr
      (hp'.add_right 1)).trans (h p ph).symm
  · exact_mod_cast hs

theorem uniformGap_of_sift {d : ℚ} (h : ∃ᶠ L : ℕ in atTop, ∃ N : ℕ,
    ∀ n ∈ Ico N (N+L), Odd n → L*d ≤ ((sift n 0 L L).card : ℚ)) :
    UniformGap d := by
  intro P hp c
  obtain ⟨L,⟨N,h⟩,hL,hM⟩ := (h.and_eventually
    ((eventually_gt_atTop (P.sup squareOrder)).and
      (eventually_ge_atTop (∏ p ∈ insert 2 P, p^2)))).exists
  obtain ⟨n,hn,ho,hmin⟩ := sift_minimum hp c N L L hL.le
  exact le_of_mul_le_mul_left ((h n (Ico_subset_Ico_right (Nat.add_le_add_left hM _) hn) ho).trans hmin)
    (by exact_mod_cast Nat.zero_lt_of_lt hL : (0:ℚ) < L)

theorem uniformGap_iff_sift : (∃ d : ℚ, 0 < d ∧ UniformGap d) ↔
    ∃ d : ℚ, 0 < d ∧ ∃ᶠ L : ℕ in atTop, ∃ N : ℕ, 2^L ≤ N ∧
      ∀ n ∈ Ico N (N+L), Odd n → L*d ≤ ((sift n 0 L L).card : ℚ) := by
  constructor
  · rintro ⟨d,hd,g⟩
    refine ⟨d-d/2,by linarith,Eventually.frequently ?_⟩
    filter_upwards [g.windows hd (by positivity : 0 < d/2) 1] with L hh
    rw [one_mul] at hh
    exact ⟨_, le_rfl,fun n _ _ => hh.sift_count n 0⟩
  rintro ⟨d,hd,h⟩
  exact ⟨d,hd,uniformGap_of_sift (h.mono (fun _ ⟨n,_,hc⟩ => ⟨n,hc⟩))⟩

theorem mem_sift_zero {n L i B : ℕ} (hn : 2^L ≤ n) :
    i ∈ sift n 0 L B ↔ i < L ∧
      ∀ p : ℕ, p.Prime → Odd p → squareOrder p ≤ B → ¬ p^2 ∣ n-2^(i+1) := by
  rw [mem_sift]
  refine and_congr_right fun hi => ?_
  have h := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi).trans hn
  simp only [add_zero,Nat.modEq_iff_dvd' h]

#print axioms Erdos11.mem_sift
#print axioms Erdos11.row_class
#print axioms Erdos11.order_range
#print axioms Erdos11.WindowGap.sift_count
#print axioms Erdos11.odd_crt_interval
#print axioms Erdos11.sift_minimum
#print axioms Erdos11.uniformGap_of_sift
#print axioms Erdos11.uniformGap_iff_sift
#print axioms Erdos11.mem_sift_zero

theorem hitClass_short {L p : ℕ} (h : 0 < squareOrder p)
    (hu : squareOrder p ≤ 2*L) (r : ℕ) :
    ((hitClass L p r).card : ℚ) ≤ 2 * L * (1 / squareOrder p) := by
  by_cases he : squareOrder p ≤ L
  · convert hitClass_prefix (C:=1) h (by simpa) r (L:=L) using 1
    norm_num
  have sub : hitClass L p r ⊆ hitClass (squareOrder p) p r :=
    filter_subset_filter _ (range_mono (le_of_not_ge he))
  refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ?_
  exact (hitClass_bound h r (dvd_refl _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity))

theorem windowGap_mass {L : ℕ} {u : ℚ}
    (h : ∀ P, OddPrimes P → (∀ p ∈ P, squareOrder p ≤ 2*L) → wieferichMass P ≤ u) :
    WindowGap (167/500 - 2*u) L (2*L) := by
  classical
  intro P hp hl c S hs
  have hg := count_lift_range (A:=∅) (by simp [OddPrimes]) c hs
  simp [missed,coverPeriod] at hg
  have hw := ordinary_mass (P := P.filter (fun p => ¬ Wieferich p))
    (fun _ h => hp _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hw' := h P hp hl
  have hu : (∑ p ∈ P, 1 / (squareOrder p : ℚ)) ≤ u + 333/1000 := by
    unfold wieferichMass at hw'
    rw [← sum_filter_add_sum_filter_not P Wieferich]
    exact add_le_add hw' hw.le

  have hh : (L:ℚ) ≤ S.card + (↑(∑ p ∈ P, (hitClass L p (c p)).card) : ℚ) :=
    by exact_mod_cast hg
  have hb : (↑(∑ p ∈ P, (hitClass L p (c p)).card) : ℚ) ≤
      2*L*(u+333/1000) := by
    rw [Nat.cast_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℚ) ≤ 2*L))
    rw [mul_sum]
    exact sum_le_sum (fun p ph =>
      hitClass_short (squareOrder_pos (hp p ph).1 (hp p ph).2) (hl p ph) _)
  linarith only [hh,hb]

#print axioms Erdos11.hitClass_short
#print axioms Erdos11.windowGap_mass

private theorem large_dyadic {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    ∃ k : ℕ, b ≤ k ∧ 1 ≤ ε * (↑(2^k:ℕ) : ℚ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  refine ⟨max b m, le_max_left ..,?_⟩
  have hu : m ≤ 2^max b m := (le_max_right ..).trans Nat.lt_two_pow_self.le
  rw [mul_comm]
  exact ((div_lt_iff₀ he).mp (hm.trans_le (by exact_mod_cast hu))).le

private theorem trim_loss {α : Type} [DecidableEq α] {S T : Finset α}
    {ε : ℚ} {N B : ℕ} (hb : 0 < B) (he : 1 ≤ ε*B)
    (ht : T.card*B ≤ N) :
    (S.card:ℚ) ≤ ((S \ T).card:ℚ) + N*ε := by
  have h1 : (T.card:ℚ)*B ≤ N := by exact_mod_cast ht
  have hb' : (0:ℚ) < B := by exact_mod_cast hb
  have h2 : (T.card:ℚ) ≤ N*ε := by
    apply le_of_mul_le_mul_right _ hb'
    rw [mul_assoc]
    exact h1.trans (le_mul_of_one_le_right (by positivity) he)
  have h3 : (S.card:ℚ) ≤ (S \ T).card + (T.card:ℚ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=S) (t:=T))
  linarith

def SingleBlockers (n L b B : ℕ) (P : Finset ℕ) : Prop :=
  OddPrimes P ∧ ∃ i : ℕ → ℕ, Set.InjOn i P ∧
    ∀ p ∈ P, B < squareOrder p ∧ ¬ p ∣ n ∧ i p ∈ sift n 0 L B ∧ p^2 ∣ n-2^(i p+1) ∧
      ∀ d : ℕ, d^2 ∣ n-2^(i p+1) → L*2^b*d^2 < n-2^(i p+1)

private theorem odd_blocker {n a : ℕ} (ho : Odd n) (ha : 2 ∣ a) (hn : a ≤ n)
    (h : ¬ Squarefree (n-a)) : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-a := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa only [pow_two]⟩
  rintro rfl
  rw [Nat.odd_iff] at ho
  omega

private theorem select_prime_witnesses {n L b B : ℕ} (hB : L ≤ B) (hn : 2^L ≤ n) (ho : Odd n)
    (hno : ¬One n) {S : Finset ℕ} (hs : S ⊆ sift n 0 L B)
    (hc : ∀ i ∈ S, ∀ p : ℕ, p^2 ∣ n-2^(i+1) → L*2^b*p^2 < n-2^(i+1)) :
    ∃ P, SingleBlockers n L b B P ∧ S.card = P.card := by
  classical
  have hl (i : ℕ) (hi : i ∈ S) := (mem_sift.mp (hs hi)).1
  have hu (i : ℕ) (hi : i ∈ S) : 2^(i+1) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (hl i hi)).trans hn
  have hex (i : ℕ) (hi : i ∈ S) : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-2^(i+1) :=
    odd_blocker ho (dvd_pow_self 2 (by omega)) (hu i hi)
      (fun h => hno ⟨_,_,h,(Nat.sub_add_cancel (hu i hi)).symm⟩)
  choose! f hp hw hd using hex

  have hgt (i : ℕ) (hi : i ∈ S) : B < squareOrder (f i) := by
    exact lt_of_not_ge fun h =>
      ((mem_sift_zero hn).mp (hs hi)).2 _ (hp i hi) (hw i hi) h (hd i hi)
  have hh (i : ℕ) (hi : i ∈ S) : 2^(i+1) ≡ n [MOD (f i)^2] :=
    (Nat.modEq_iff_dvd' (hu i hi)).mpr (hd i hi)
  have hf : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj he
    have h' := hh j hj
    rw [← he] at h'
    have hm : i ≡ j [MOD squareOrder (f i)] := Nat.ModEq.add_right_cancel' 1
      ((pow_two_modEq_iff (hp i hi) (hw i hi) _ _).mp ((hh i hi).trans h'.symm))
    have := hgt i hi
    exact hm.eq_of_lt_of_lt (by have := hl i hi; omega) (by have := hl j hj; omega)
  have inv (p : ℕ) (ph : p ∈ S.image f) : ∃ z ∈ S, f z = p := mem_image.mp ph
  choose! g hg heq using inv
  refine ⟨S.image f,⟨?_,g,?_,?_⟩,(card_image_of_injOn hf).symm⟩
  · intro p ph
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ph
    exact ⟨hp i hi,hw i hi⟩
  · intro p ph q qh he
    exact (heq p ph).symm.trans ((congrArg f he).trans (heq q qh))
  intro p ph
  have hi := hg p ph
  have hnp : ¬ f (g p) ∣ n := by
    intro hv
    have ht := ((hh _ hi).dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr hv
    exact (hp _ hi).coprime_iff_not_dvd.mp (hw _ hi).coprime_two_right
      ((hp _ hi).dvd_of_dvd_pow ht)
  have hbt := hgt _ hi
  have hdiv := hd _ hi
  rw [heq p ph] at hbt hnp hdiv
  exact ⟨hbt,hnp,hs hi,hdiv,hc _ hi⟩

noncomputable def regularSingles (n L b : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter fun i => ∀ d : ℕ, d^2 ∣ n-2^(i+1) → L*2^b*d^2 < n-2^(i+1)

theorem mem_regularSingles {n L b i : ℕ} {S : Finset ℕ} :
    i ∈ regularSingles n L b S ↔ i ∈ S ∧
      ∀ d : ℕ, d^2 ∣ n-2^(i+1) → L*2^b*d^2 < n-2^(i+1) := by
  classical
  exact mem_filter

theorem regular_single_loss {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n → ∀ S ⊆ range L,
      (S.card:ℚ) ≤ ((regularSingles n L b S).card:ℚ) + L*ε := by
  classical
  obtain ⟨k,hk,hk'⟩ := large_dyadic he b
  filter_upwards [uniform_square_saving k] with L hL
  intro n ho hn S hS
  let T := S.filter fun i =>
    ∃ p : ℕ, p^2 ∣ n-2^(i+1) ∧ n-2^(i+1) ≤ L*2^b*p^2
  have hT : T.card*2^k ≤ L := by
    have heq : (T.image Nat.succ).card = T.card := card_image_of_injective _ Nat.succ_injective
    rw [← heq]
    apply (hL n ho hn).1
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp (hS (mem_filter.mp hi).1)⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨p,hd,hu⟩ := (mem_filter.mp hi).2
    refine ⟨p,hd,hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hk)))⟩

  refine (trim_loss (S:=S) (by positivity) hk' hT).trans (add_le_add_left ?_ _)
  exact Nat.cast_le.mpr (card_le_card fun i hi => by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    exact mem_regularSingles.mpr ⟨h,fun d hd =>
      lt_of_not_ge fun hu => h' (mem_filter.mpr ⟨h,d,hd,hu⟩)⟩)

#print axioms Erdos11.mem_regularSingles
#print axioms Erdos11.regular_single_loss

theorem one_sift_blockers {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ B n : ℕ, L ≤ B → Odd n → 2^L ≤ n → ¬One n →
      ∃ P, SingleBlockers n L b B P ∧
        ((sift n 0 L B).card:ℚ) ≤ (P.card:ℚ) + L*ε := by
  filter_upwards [regular_single_loss he b] with L hL
  intro B n hB ho hn hno
  let S := sift n 0 L B
  have ha := hL n ho hn S (fun _ h => mem_range.mpr (mem_sift.mp h).1)
  obtain ⟨P,hp,hcard⟩ := select_prime_witnesses hB hn ho hno
    (S:=regularSingles n L b S) (fun _ h => (mem_regularSingles.mp h).1)
    (fun _ h => (mem_regularSingles.mp h).2)
  exact ⟨P,hp,by rwa [hcard] at ha⟩

#print axioms Erdos11.one_sift_blockers

theorem one_window_blockers {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ (B : ℕ) (d : ℚ), L ≤ B → WindowGap d L B →
      ∀ n : ℕ, Odd n → 2^L ≤ n → ¬One n →
        ∃ P, SingleBlockers n L b B P ∧ L*(d-ε) ≤ (P.card : ℚ) := by
  filter_upwards [one_sift_blockers he b] with L hL
  intro B d hB hg n ho hn hno
  obtain ⟨P,hp,hcard⟩ := hL B n hB ho hn hno
  exact ⟨P,hp,by linarith only [hg.sift_count n 0,hcard]⟩

theorem UniformGap.single {d ε : ℚ} (g : UniformGap d) (hd : 0 < d) (he : 0 < ε)
    (b C : ℕ) (hC : 0 < C) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n → ¬One n →
      ∃ P, SingleBlockers n L b (C*L) P ∧ L*(d-ε) ≤ (P.card : ℚ) := by
  filter_upwards [g.windows hd (by positivity : 0 < ε/2) C,
    one_window_blockers (by positivity : 0 < ε/2) b] with L h₁ h₂
  rw [show d-ε = d-ε/2-ε/2 by ring]
  exact h₂ _ _ (Nat.le_mul_of_pos_left L hC) h₁

#print axioms Erdos11.one_window_blockers
#print axioms Erdos11.UniformGap.single

noncomputable def siftPairs (n L B : ℕ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun z => z.1 ∈ sift n (2^(z.2+1)) L B

theorem row_count {L : ℕ} (f : ℕ → Finset ℕ) (hf : ∀ j i, i ∈ f j → i < L) :
    (∑ j ∈ range L, (f j).card) ≤ ((range L ×ˢ range L).filter
      (fun z => z.1 ∈ f z.2)).card := by
  let S := (range L ×ˢ range L).filter (fun z => z.1 ∈ f z.2)
  have h := sum_card_fiberwise_eq_card_filter S (range L) Prod.snd
  rw [filter_true_of_mem (by intro z hz; exact (mem_product.mp (mem_filter.mp hz).1).2)] at h
  change _ ≤ S.card
  rw [← h]
  refine sum_le_sum fun j hj => card_le_card_of_injOn (fun i => (i,j)) ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (hf j i hi),hj⟩,hi⟩,rfl⟩
  exact fun _ _ _ _ he => (Prod.mk.inj he).1

theorem WindowGap.pair_count {d : ℚ} {L B : ℕ} (hg : WindowGap d L B) (n : ℕ) :
    (↑(L^2:ℕ):ℚ)*d ≤ ((siftPairs n L B).card:ℚ) := by
  calc
    _ = ∑ _j ∈ range L, L*d := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
      ring
    _ ≤ ∑ j ∈ range L, ((sift n (2^(j+1)) L B).card:ℚ) :=
      sum_le_sum fun _ _ => hg.sift_count _ _
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (row_count (fun j => sift n (2^(j+1)) L B)
        (fun _ _ hi => (mem_sift.mp hi).1))

private theorem unordered_pair_count (b : ℕ) : ∀ᶠ L : ℕ in atTop,
    ∀ (n : ℕ), Odd n → 2^L ≤ n → ∀ T ⊆ range L ×ˢ range L,
      (∀ z ∈ T, ∃ d : ℕ, d^2 ∣ n-pairShift z ∧ n-pairShift z ≤ L^2*2^b*d^2) →
      T.card*2^b ≤ L^2 := by
  filter_upwards [uniform_square_saving (b+1)] with L hL
  intro n ho hn T hT hh
  let f := fun z : ℕ × ℕ => (min z.1 z.2 + 1, max z.1 z.2 + 1)
  let g := fun z : ℕ × ℕ => (z.1-1,z.2-1)
  let U := T.image f
  have hcard : U.card*2^(b+1) ≤ L^2 := by
    apply (hL n ho hn).2
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨hi,hj⟩ := mem_product.mp (hT hz)
    refine ⟨Nat.succ_le_succ min_le_max,max_lt (mem_range.mp hi) (mem_range.mp hj),?_⟩
    have he : dyadicSum (f z) = pairShift z := by
      dsimp only [dyadicSum,f,pairShift]
      rcases le_total z.1 z.2 with h|h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h,add_comm]
    obtain ⟨d,hd,hc⟩ := hh z hz
    rw [he]
    exact ⟨d,hd,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))⟩

  have hs : T ⊆ U.image g ∪ U.image (fun z => (g z).swap) := by
    intro z hz
    have hm : f z ∈ U := mem_image_of_mem f hz
    apply mem_union.mpr
    rcases le_total z.1 z.2 with h|h
    · exact Or.inl (mem_image.mpr ⟨_,hm,by simp [f,g,min_eq_left h,max_eq_right h]⟩)
    · exact Or.inr (mem_image.mpr ⟨_,hm,by simp [f,g,min_eq_right h,max_eq_left h]⟩)
  have hle : T.card ≤ U.card + U.card :=
    (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  exact (Nat.mul_le_mul_right _ hle).trans (by
    rw [← two_mul, show 2 * U.card * 2^b = U.card * 2^(b+1) by rw [pow_succ];ring]
    exact hcard)

def PairBlockers (n L b B : ℕ) (P : Finset ℕ) : Prop :=
  OddPrimes P ∧ ∃ z : ℕ → ℕ × ℕ, Set.InjOn (fun p => pairShift (z p)) P ∧
    ∀ p ∈ P, B < squareOrder p ∧ z p ∈ siftPairs n L B ∧ p^2 ∣ n-pairShift (z p) ∧
      ∀ d : ℕ, d^2 ∣ n-pairShift (z p) → L^2*2^b*d^2 < n-pairShift (z p)

theorem PairBlockers.order {n L b B : ℕ} {P : Finset ℕ}
    (hp : PairBlockers n L b B P) (p : ℕ) (ph : p ∈ P) : B < squareOrder p := by
  obtain ⟨_,_,_,h⟩ := hp
  exact (h p ph).1

theorem PairBlockers.mono {n L b B : ℕ} {P Q : Finset ℕ}
    (hp : PairBlockers n L b B P) (hs : Q ⊆ P) : PairBlockers n L b B Q := by
  obtain ⟨hh,z,hz,h⟩ := hp
  exact ⟨fun _ h => hh _ (hs h),z,hz.mono hs,fun _ ph => h _ (hs ph)⟩

#print axioms Erdos11.PairBlockers.order
#print axioms Erdos11.PairBlockers.mono

def pairTarget (n p : ℕ) : ℕ := (n+p^2)/2

theorem pairTarget_unit {n p : ℕ} (ho : Odd n) (hp : Odd p) (hn : ¬ p ∣ n) :
    ¬ p ∣ pairTarget n p := by
  intro h
  have h2 : p ∣ 2*pairTarget n p := dvd_mul_of_dvd_right h _
  rw [pairTarget,Nat.mul_div_cancel' (ho.add_odd hp.pow).two_dvd] at h2
  exact hn (by simpa using Nat.dvd_sub h2 (dvd_pow_self p (by decide : 2 ≠ 0)))

private theorem select_pair_witnesses {n L b B : ℕ} (ho : Odd n) (hno : ¬Two n)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ siftPairs n L B)
    (hc : ∀ z ∈ S, ∀ p : ℕ, p^2 ∣ n-pairShift z → L^2*2^b*p^2 < n-pairShift z) :
    ∃ P, PairBlockers n L b B P ∧ S.card ≤ ∑ p ∈ P, (pairHits L p (pairTarget n p)).card := by
  classical
  have hu (z : ℕ × ℕ) (hz : z ∈ S) : pairShift z ≤ n := by
    have := hc z hz 1 (by simp)
    omega
  have hex (z : ℕ × ℕ) (hz : z ∈ S) : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-pairShift z := by
    refine odd_blocker ho (dvd_add (dvd_pow_self 2 (Nat.succ_ne_zero z.1))
      (dvd_pow_self 2 (Nat.succ_ne_zero z.2))) (hu z hz) ?_
    intro h
    exact hno ⟨_,z.1+1,z.2+1,h,by rw [add_assoc];exact (Nat.sub_add_cancel (hu z hz)).symm⟩

  have hex' (a : ℕ) (ha : a ∈ S.image pairShift) :
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p^2 ∣ n-a := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact hex z hz
  choose! w hpr hwo hdv using hex'
  let f := fun z => w (pairShift z)
  have hp (z) (hz : z ∈ S) : (f z).Prime := hpr _ (mem_image_of_mem pairShift hz)
  have hw (z) (hz : z ∈ S) : Odd (f z) := hwo _ (mem_image_of_mem pairShift hz)
  have hd (z) (hz : z ∈ S) : (f z)^2 ∣ n-pairShift z :=
    hdv _ (mem_image_of_mem pairShift hz)
  have hh (z : ℕ × ℕ) (hz : z ∈ S) : pairShift z ≡ n [MOD (f z)^2] :=
    (Nat.modEq_iff_dvd' (hu z hz)).mpr (hd z hz)
  have inv (p : ℕ) (ph : p ∈ S.image f) : ∃ z ∈ S, f z = p := mem_image.mp ph
  choose! g hg heq using inv
  refine ⟨S.image f, ⟨?_,g,?_,?_⟩,?_⟩
  · intro p ph
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ph
    exact ⟨hp z hz,hw z hz⟩
  · intro p ph q qh he
    exact (heq p ph).symm.trans ((congrArg w he).trans (heq q qh))

  · intro p ph
    have hz := hg p ph
    have he := (mem_filter.mp (hs hz)).2
    have ht : B < squareOrder (f (g p)) := lt_of_not_ge fun h =>
      (mem_sift.mp he).2 _ (hp _ hz) (hw _ hz) h (hh _ hz)
    have hdiv := hd _ hz
    rw [heq p ph] at ht hdiv
    exact ⟨ht,hs hz,hdiv,hc _ hz⟩
  refine (card_le_card ?_).trans card_biUnion_le
  intro z hz
  refine mem_biUnion.mpr ⟨f z,mem_image_of_mem f hz,
    mem_filter.mpr ⟨(mem_filter.mp (hs hz)).1,?_⟩⟩
  have h2 : Odd ((f z)^2) := (hw z hz).pow
  apply Nat.ModEq.cancel_left_of_coprime h2.coprime_two_right
  rw [pairTarget,Nat.mul_div_cancel' (ho.add_odd h2).two_dvd,mul_add,← pow_succ',← pow_succ']
  exact Nat.modEq_add_modulus_iff.mpr (hh z hz)

noncomputable def regularPairs (n L b : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := by
  classical
  exact S.filter fun z => ∀ d : ℕ, d^2 ∣ n-pairShift z → L^2*2^b*d^2 < n-pairShift z

theorem mem_regularPairs {n L b : ℕ} {S : Finset (ℕ × ℕ)} {z : ℕ × ℕ} :
    z ∈ regularPairs n L b S ↔ z ∈ S ∧
      ∀ d : ℕ, d^2 ∣ n-pairShift z → L^2*2^b*d^2 < n-pairShift z := by
  classical
  exact mem_filter

theorem regular_pair_loss {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n → ∀ S ⊆ range L ×ˢ range L,
      (S.card:ℚ) ≤ ((regularPairs n L b S).card:ℚ) + (↑(L^2:ℕ):ℚ)*ε := by
  classical
  obtain ⟨k,hk,hk'⟩ := large_dyadic he b
  filter_upwards [unordered_pair_count k] with L hL
  intro n ho hn S hS
  let T := S \ regularPairs n L b S
  have hT : T.card*2^k ≤ L^2 := by
    apply hL n ho hn T (sdiff_subset.trans hS)
    intro z hz
    obtain ⟨hz,ht⟩ := mem_sdiff.mp hz
    rw [mem_regularPairs, and_iff_right hz] at ht
    push Not at ht
    obtain ⟨p,hd,hu⟩ := ht
    exact ⟨p,hd,hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hk)))⟩
  refine (trim_loss (S:=S) (by positivity) hk' hT).trans (add_le_add_left ?_ _)
  exact Nat.cast_le.mpr (card_le_card fun z hz => by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hz
    exact Classical.byContradiction fun he => h' (mem_sdiff.mpr ⟨h,he⟩))

theorem pair_window_blockers {ε : ℚ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ B n : ℕ, Odd n → 2^L ≤ n → ¬Two n →
      ∃ P, PairBlockers n L b B P ∧ ((siftPairs n L B).card:ℚ) ≤
        (↑(∑ p ∈ P, (pairHits L p (pairTarget n p)).card):ℚ) + (↑(L^2:ℕ):ℚ)*ε := by
  filter_upwards [regular_pair_loss he b] with L hL
  intro B n ho hn hno
  let S := siftPairs n L B
  have ha := hL n ho hn S (fun _ h => (mem_filter.mp h).1)
  obtain ⟨P,hp,hcard⟩ := select_pair_witnesses ho hno
    (S:=regularPairs n L b S) (B:=B) (fun _ h => (mem_regularPairs.mp h).1)
    (fun _ h => (mem_regularPairs.mp h).2)
  exact ⟨P,hp,ha.trans (add_le_add_left (Nat.cast_le.mpr hcard) _)⟩

#print axioms Erdos11.mem_regularPairs
#print axioms Erdos11.regular_pair_loss
#print axioms Erdos11.WindowGap.pair_count
#print axioms Erdos11.pairTarget_unit
#print axioms Erdos11.pair_window_blockers

private theorem ordinary_limit {L C K p : ℕ} (hL : K*2^K ≤ L)
    (hp : p.Prime) (ho : Odd p) (hw : ¬Wieferich p) (hu : squareOrder p ≤ C*L) :
    K*p ≤ (C+1)*L := by
  let d := orderOf (2 : ZMod p)
  rcases le_total K d with h|h

  · have hh := Nat.le_of_dvd (squareOrder_pos hp ho) (ordinary_order_dvd hp ho hw)
    rw [mul_comm K p,Nat.succ_mul]
    exact (Nat.mul_le_mul_left _ h).trans (hh.trans (hu.trans (Nat.le_add_right ..)))
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (prime_order_dvd hp ho)
    (Nat.sub_pos_of_lt hp.one_lt)
  have hh : p ∣ 2^d-1 := (order_dvd_mersenne p d).mp (dvd_refl _)
  have ht : 1 < (2:ℕ)^d := Nat.one_lt_pow hd.ne' (by decide)
  have hp' : p ≤ 2^K := (Nat.le_of_dvd (by omega) hh).trans
    ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) h))
  exact (Nat.mul_le_mul_left _ hp').trans (hL.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem ordinary_prefix {ε : ℚ} (he : 0 < ε) (C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ P, OddPrimes P → (∀ p ∈ P, ¬ Wieferich p) →
      (∀ p ∈ P, squareOrder p ≤ C*L) → ∀ c : ℕ → ℕ,
        (↑(∑ p ∈ P, (hitClass L p (c p)).card):ℚ) ≤ L*(333/1000+ε) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (((C:ℚ)+1)/ε)
  have hk : (0:ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hk' : 0 < K := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (K*2^K)] with L hL
  intro P hp hw ht c
  have sub : P ⊆ Icc 1 ((C+1)*L/K) := by
    intro p ph
    refine mem_Icc.mpr ⟨(hp p ph).1.pos,(Nat.le_div_iff_mul_le hk').mpr ?_⟩
    rw [mul_comm]
    exact ordinary_limit hL (hp p ph).1 (hp p ph).2 (hw p ph) (ht p ph)

  have hcard : (P.card:ℚ) ≤ L*ε := by
    have h1 := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h1
    have h2 : (P.card:ℚ)*K ≤ ((C:ℚ)+1)*L :=
      by exact_mod_cast (Nat.le_div_iff_mul_le hk').mp h1
    apply le_of_mul_le_mul_right _ hk
    exact h2.trans (by rw [mul_assoc,mul_comm ε,mul_comm (L:ℚ)]; exact
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hK).le (by positivity))
  rw [Nat.cast_sum]
  refine (sum_le_sum (s:=P) (fun p ph =>
    hitClass_interval (squareOrder_pos (hp p ph).1 (hp p ph).2) L (c p))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (ordinary_mass hp hw).le (by positivity)) hcard

noncomputable def lowWieferich (n a L B : ℕ) : Finset ℕ := by
  classical
  exact (range L).filter fun i => ∃ p, Wieferich p ∧ squareOrder p ≤ B ∧
    2^(i+1)+a ≡ n [MOD p^2]

theorem ordinary_prefix_survivors {ε : ℚ} (he : 0 < ε) (C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n a : ℕ,
      L*(667/1000-ε) ≤ ((sift n a L (C*L)).card:ℚ) + (lowWieferich n a L (C*L)).card := by
  classical
  filter_upwards [ordinary_prefix he C] with L hL
  intro n a
  let P := (range (2^(C*L))).filter fun p =>
    p.Prime ∧ Odd p ∧ squareOrder p ≤ C*L ∧ ¬Wieferich p
  have hp : OddPrimes P := fun p h =>
    ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  choose! c hc using fun p ph => row_class (hp p ph).1 (hp p ph).2 n a
  let S := sift n a L (C*L) ∪ lowWieferich n a L (C*L)
  have hs : ∀ i < L, i ∈ S ∨ ∃ p ∈ P, i ≡ c p [MOD squareOrder p] := by
    intro i hi
    by_cases h : i ∈ sift n a L (C*L)
    · exact .inl (mem_union_left _ h)
    rw [mem_sift,and_iff_right hi] at h
    push Not at h
    obtain ⟨p,ph,ho,ht,he⟩ := h
    by_cases hw : Wieferich p
    · left
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi,p,hw,ht,he⟩)
    have hm : p ∈ P :=
      mem_filter.mpr ⟨mem_range.mpr (order_range ph ho ht),ph,ho,ht,hw⟩
    exact .inr ⟨p,hm,hc p hm i he⟩

  have hbound := hL P hp (fun p h => (mem_filter.mp h).2.2.2.2)
    (fun p h => (mem_filter.mp h).2.2.2.1) c
  have hg := count_lift_range (A:=∅) (by simp [OddPrimes]) c hs
  simp [missed,coverPeriod] at hg
  have hh : (L:ℚ) ≤ (S.card:ℚ) + (↑(∑ p ∈ P, (hitClass L p (c p)).card) : ℚ) :=
    by exact_mod_cast hg
  have hle : (S.card:ℚ) ≤ ((sift n a L (C*L)).card:ℚ) + (lowWieferich n a L (C*L)).card :=
    by exact_mod_cast (card_union_le (sift n a L (C*L)) (lowWieferich n a L (C*L)))
  linarith only [hh,hle,hbound]

noncomputable def lowWieferichPairs (n L B : ℕ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun z => z.1 ∈ lowWieferich n (2^(z.2+1)) L B

theorem mem_lowWieferichPairs {n L B : ℕ} {z : ℕ × ℕ} :
    z ∈ lowWieferichPairs n L B ↔ z.1 < L ∧ z.2 < L ∧
      ∃ p, Wieferich p ∧ squareOrder p ≤ B ∧ pairShift z ≡ n [MOD p^2] := by
  classical
  simp only [lowWieferichPairs,mem_filter,mem_product,mem_range,lowWieferich,pairShift]
  tauto

theorem sift_pair_lower {ε : ℚ} (he : 0 < ε) (C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ,
      (↑(L^2:ℕ):ℚ)*(667/1000-ε) ≤
        ((siftPairs n L (C*L)).card:ℚ) + (lowWieferichPairs n L (C*L)).card := by
  classical
  filter_upwards [ordinary_prefix_survivors he C] with L hL
  intro n
  have h := sum_le_sum (s:=range L) fun j _ => hL n (2^(j+1))

  rw [sum_const, card_range,nsmul_eq_mul,← mul_assoc,← pow_two,← Nat.cast_pow,
    sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at h
  refine h.trans (add_le_add (Nat.cast_le.mpr ?_) (Nat.cast_le.mpr ?_))
  · exact row_count (fun j => sift n (2^(j+1)) L (C*L))
      (fun _ _ hi => (mem_sift.mp hi).1)
  exact row_count (fun j => lowWieferich n (2^(j+1)) L (C*L))
    (fun _ _ hi => mem_range.mp (mem_filter.mp hi).1)

noncomputable def activeWieferichPairs (n L b B : ℕ) : Finset (ℕ × ℕ) :=
  regularPairs n L b (lowWieferichPairs n L B)

theorem mem_activeWieferichPairs {n L b B : ℕ} {z : ℕ × ℕ} :
    z ∈ activeWieferichPairs n L b B ↔ z.1 < L ∧ z.2 < L ∧ pairShift z < n ∧
      (∃ p, Wieferich p ∧ squareOrder p ≤ B ∧ p^2 ∣ n-pairShift z) ∧
      ∀ d : ℕ, d^2 ∣ n-pairShift z → L^2*2^b*d^2 < n-pairShift z := by
  rw [activeWieferichPairs,mem_regularPairs,mem_lowWieferichPairs]
  constructor
  · rintro ⟨⟨hi,hj,p,hw,ht,he⟩,hc⟩
    have hu := hc 1 (by simp)
    have h : pairShift z < n := by omega
    exact ⟨hi,hj,h,⟨p,hw,ht,(Nat.modEq_iff_dvd' h.le).mp he⟩,hc⟩
  rintro ⟨hi,hj,h,⟨p,hw,ht,hd⟩,hc⟩
  exact ⟨⟨hi,hj,p,hw,ht,(Nat.modEq_iff_dvd' h.le).mpr hd⟩,hc⟩

theorem sift_active_lower {ε : ℚ} (he : 0 < ε) (b C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, Odd n → 2^L ≤ n →
      (↑(L^2:ℕ):ℚ)*(667/1000-ε) ≤
        ((siftPairs n L (C*L)).card:ℚ) + (activeWieferichPairs n L b (C*L)).card := by
  have he' : 0 < ε/2 := by positivity
  filter_upwards [sift_pair_lower he' C,regular_pair_loss he' b] with L hL hr
  intro n ho hn
  have h := hr n ho hn (lowWieferichPairs n L (C*L)) (filter_subset ..)
  unfold activeWieferichPairs
  linarith only [hL n,h]

#print axioms Erdos11.mem_activeWieferichPairs
#print axioms Erdos11.sift_active_lower
#print axioms Erdos11.ordinary_prefix
#print axioms Erdos11.ordinary_prefix_survivors
#print axioms Erdos11.mem_lowWieferichPairs
#print axioms Erdos11.row_count
#print axioms Erdos11.sift_pair_lower

end Erdos11
end
