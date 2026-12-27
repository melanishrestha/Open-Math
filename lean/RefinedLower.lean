module
public import Patterns
public import Mathlib.Tactic.Primality.Lucas

/-!
# Lower bound for two simultaneous exclusions

For each fixed endpoint N, there are arbitrarily large odd inputs where
every pair of nonnegative exponents up to N with gap at most 55 has a
squarefree remainder at one of the two repeated shifts.
-/

namespace Erdos11
open Finset Filter Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

private abbrev Entry := ℕ × ℕ × List (ℕ × ℕ)

private def chainCheck : List Entry → Bool
  | [] => true
  | (p,a,fs) :: tail =>
    lucasCheck p a fs && fs.all (fun f => decide (f.1 ∈ 2 :: tail.map Prod.fst)) &&
      chainCheck tail

private theorem check_sound {cs : List Entry} (h : chainCheck cs = true) :
    ∀ p ∈ 2 :: cs.map Prod.fst, Nat.Prime p := by
  induction cs with
  | nil =>
    intro p hp
    have : p = 2 := by simpa using hp
    exact this ▸ Nat.prime_two
  | cons x xs ih =>
    obtain ⟨p,a,fs⟩ := x
    simp only [chainCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    have hr := ih h.2
    have hp : Nat.Prime p := prime_of_lucasCheck (a := a) (factorization := fs)
      (fun f hf => hr _ (h.1.2 _ hf)) h.1.1
    intro q hq
    simp only [List.map_cons,List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact Nat.prime_two
    · exact hp
    · exact hr q (List.mem_cons_of_mem _ hq)

-- Each Lucas row refers only to 2 or primes in subsequent rows.
private def chain : List Entry := [
    (28059810762433, 5, [(2, 6), (3, 1), (41, 1), (53, 1), (67254877, 1)]),
    (4363953127297, 5, [(2, 7), (3, 1), (7, 2), (127, 1), (337, 1), (5419, 1)]),
    (2932031007403, 3, [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)]),
    (165768537521, 3, [(2, 4), (5, 1), (47, 1), (2887, 1), (15271, 1)]),
    (8831418697, 15, [(2, 3), (3, 2), (41, 1), (2991673, 1)]),
    (4278255361, 23, [(2, 8), (3, 1), (5, 1), (17, 1), (65537, 1)]),
    (2931542417, 3, [(2, 4), (11, 1), (1913, 1), (8707, 1)]),
    (715827883, 5, [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]),
    (308761441, 17, [(2, 5), (3, 1), (5, 1), (13, 1), (49481, 1)]),
    (67254877, 2, [(2, 2), (3, 2), (13, 1), (131, 1), (1097, 1)]),
    (25781083, 5, [(2, 1), (3, 1), (37, 1), (116131, 1)]),
    (22253377, 5, [(2, 6), (3, 1), (115903, 1)]),
    (15790321, 19, [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)]),
    (6700417, 5, [(2, 7), (3, 1), (17449, 1)]),
    (3033169, 7, [(2, 4), (3, 1), (29, 1), (2179, 1)]),
    (2991673, 7, [(2, 3), (3, 2), (37, 1), (1123, 1)]),
    (2796203, 5, [(2, 1), (23, 1), (89, 1), (683, 1)]),
    (858001, 17, [(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)]),
    (279073, 10, [(2, 5), (3, 3), (17, 1), (19, 1)]),
    (246241, 11, [(2, 5), (3, 4), (5, 1), (19, 1)]),
    (174763, 17, [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]),
    (116131, 2, [(2, 1), (3, 1), (5, 1), (7, 2), (79, 1)]),
    (115903, 3, [(2, 1), (3, 2), (47, 1), (137, 1)]),
    (86171, 7, [(2, 1), (5, 1), (7, 1), (1231, 1)]),
    (65537, 3, [(2, 16)]),
    (61681, 29, [(2, 4), (3, 1), (5, 1), (257, 1)]),
    (49481, 3, [(2, 3), (5, 1), (1237, 1)]),
    (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
    (38737, 5, [(2, 4), (3, 2), (269, 1)]),
    (17449, 14, [(2, 3), (3, 1), (727, 1)]),
    (15271, 11, [(2, 1), (3, 1), (5, 1), (509, 1)]),
    (8707, 5, [(2, 1), (3, 1), (1451, 1)]),
    (5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]),
    (4051, 10, [(2, 1), (3, 4), (5, 2)]),
    (2887, 5, [(2, 1), (3, 1), (13, 1), (37, 1)]),
    (2731, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
    (2179, 7, [(2, 1), (3, 2), (11, 2)]),
    (1913, 3, [(2, 3), (239, 1)]),
    (1777, 5, [(2, 4), (3, 1), (37, 1)]),
    (1451, 2, [(2, 1), (5, 2), (29, 1)]),
    (1237, 2, [(2, 2), (3, 1), (103, 1)]),
    (1231, 3, [(2, 1), (3, 1), (5, 1), (41, 1)]),
    (1123, 2, [(2, 1), (3, 1), (11, 1), (17, 1)]),
    (1097, 3, [(2, 3), (137, 1)]),
    (727, 5, [(2, 1), (3, 1), (11, 2)]),
    (683, 5, [(2, 1), (11, 1), (31, 1)]),
    (673, 5, [(2, 5), (3, 1), (7, 1)]),
    (641, 3, [(2, 7), (5, 1)]),
    (509, 2, [(2, 2), (127, 1)]),
    (433, 5, [(2, 4), (3, 3)]),
    (353, 3, [(2, 5), (11, 1)]),
    (337, 10, [(2, 4), (3, 1), (7, 1)]),
    (331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]),
    (283, 3, [(2, 1), (3, 1), (47, 1)]),
    (281, 3, [(2, 3), (5, 1), (7, 1)]),
    (269, 2, [(2, 2), (67, 1)]),
    (257, 3, [(2, 8)]),
    (251, 6, [(2, 1), (5, 3)]),
    (241, 7, [(2, 4), (3, 1), (5, 1)]),
    (239, 7, [(2, 1), (7, 1), (17, 1)]),
    (193, 5, [(2, 6), (3, 1)]),
    (151, 6, [(2, 1), (3, 1), (5, 2)]),
    (137, 3, [(2, 3), (17, 1)]),
    (131, 2, [(2, 1), (5, 1), (13, 1)]),
    (127, 3, [(2, 1), (3, 2), (7, 1)]),
    (113, 3, [(2, 4), (7, 1)]),
    (109, 6, [(2, 2), (3, 3)]),
    (107, 2, [(2, 1), (53, 1)]),
    (103, 5, [(2, 1), (3, 1), (17, 1)]),
    (97, 5, [(2, 5), (3, 1)]),
    (89, 3, [(2, 3), (11, 1)]),
    (83, 2, [(2, 1), (41, 1)]),
    (79, 3, [(2, 1), (3, 1), (13, 1)]),
    (73, 5, [(2, 3), (3, 2)]),
    (67, 2, [(2, 1), (3, 1), (11, 1)]),
    (59, 2, [(2, 1), (29, 1)]),
    (53, 2, [(2, 2), (13, 1)]),
    (47, 5, [(2, 1), (23, 1)]),
    (43, 3, [(2, 1), (3, 1), (7, 1)]),
    (41, 6, [(2, 3), (5, 1)]),
    (37, 2, [(2, 2), (3, 2)]),
    (31, 3, [(2, 1), (3, 1), (5, 1)]),
    (29, 2, [(2, 2), (7, 1)]),
    (23, 5, [(2, 1), (11, 1)]),
    (19, 2, [(2, 1), (3, 2)]),
    (17, 3, [(2, 4)]),
    (13, 2, [(2, 2), (3, 1)]),
    (11, 2, [(2, 1), (5, 1)]),
    (7, 3, [(2, 1), (3, 1)]),
    (5, 2, [(2, 2)]),
    (3, 2, [(2, 1)])]

private def known : List ℕ := 2 :: chain.map Prod.fst

private theorem known_prime : ∀ p ∈ known, Nat.Prime p :=
  check_sound (cs := chain) (by decide +kernel)

private def factorCheck : List ℕ → Bool
  | [] => true
  | p :: tail =>
    decide (p ∈ known) && decide (p.Coprime tail.prod) && factorCheck tail

private theorem factor_sound {xs : List ℕ} (h : factorCheck xs = true) :
    Squarefree xs.prod := by
  induction xs with
  | nil => exact squarefree_one
  | cons x xs ih =>
    simp only [factorCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.prod_cons]
    exact (Nat.squarefree_mul h.1.2).mpr ⟨(known_prime x h.1.1).prime.squarefree, ih h.2⟩

-- The factorization of 2^e + 1 for each selected e.
private def rows : List (ℕ × List ℕ) := [
    (0, [2]),
    (1, [3]),
    (2, [5]),
    (4, [17]),
    (5, [3, 11]),
    (6, [5, 13]),
    (7, [3, 43]),
    (8, [257]),
    (11, [3, 683]),
    (12, [17, 241]),
    (13, [3, 2731]),
    (14, [5, 29, 113]),
    (16, [65537]),
    (17, [3, 43691]),
    (18, [5, 13, 37, 109]),
    (19, [3, 174763]),
    (20, [17, 61681]),
    (23, [3, 2796203]),
    (24, [97, 257, 673]),
    (25, [3, 11, 251, 4051]),
    (28, [17, 15790321]),
    (29, [3, 59, 3033169]),
    (31, [3, 715827883]),
    (32, [641, 6700417]),
    (35, [3, 11, 43, 281, 86171]),
    (36, [17, 241, 433, 38737]),
    (37, [3, 1777, 25781083]),
    (40, [257, 4278255361]),
    (41, [3, 83, 8831418697]),
    (43, [3, 2932031007403]),
    (44, [17, 353, 2931542417]),
    (47, [3, 283, 165768537521]),
    (48, [193, 65537, 22253377]),
    (49, [3, 43, 4363953127297]),
    (52, [17, 858001, 308761441]),
    (53, [3, 107, 28059810762433]),
    (54, [5, 13, 37, 109, 246241, 279073])]

private def good : List ℕ := rows.map Prod.fst

private theorem factored : rows.all (fun row =>
    decide (row.2.prod = 2^row.1 + 1) && factorCheck row.2) = true := by
  decide +kernel

private theorem good_sq {e : ℕ} (he : e ∈ good) : Squarefree (2^e + 1 : ℕ) := by
  obtain ⟨⟨i,xs⟩,hr,rfl⟩ := List.mem_map.mp he
  have h := List.all_eq_true.mp factored (i,xs) hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  change Squarefree (2^i + 1 : ℕ)
  rw [← h.1]
  exact factor_sound h.2

private theorem gap_check : ∀ d : Fin 56, 0 < d.val →
    d.val-1 ∈ good ∨ d.val+1 ∈ good := by decide +kernel

-- For i = 0 the odd shifts must be 1 modulo 4. All positive i give even shifts.
private def shifts (N : ℕ) : Finset ℕ :=
  (((range (N+1)) ×ˢ good.toFinset).filter (fun x => x.1 ≠ 0 ∨ 2 ≤ x.2)).image
    (fun x => 2^x.1 * (2^x.2 + 1))

private theorem shifts_mem {N i e : ℕ} (hi : i ≤ N) (he : e ∈ good)
    (hq : i ≠ 0 ∨ 2 ≤ e) : 2^i * (2^e + 1) ∈ shifts N :=
  mem_image.mpr ⟨(i,e),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hi),List.mem_toFinset.mpr he⟩,hq⟩,rfl⟩

private theorem shifts_local (N : ℕ) : localShifts (shifts N) := by
  intro p hp
  rcases hp.eq_two_or_odd with rfl | ho
  · refine ⟨3, by decide, ?_⟩
    intro s hs
    obtain ⟨⟨i,e⟩,hi,rfl⟩ := mem_image.mp hs
    have hq : i ≠ 0 ∨ 2 ≤ e := (mem_filter.mp hi).2
    change ¬ 3 ≡ 2^i * (2^e + 1) [MOD 2^2]
    intro h
    rcases hq with hq | hq
    · have hd : 2 ∣ 2^i * (2^e + 1) := dvd_mul_of_dvd_left (dvd_pow_self 2 hq) _
      have ht : 2 ∣ 3 := Nat.modEq_zero_iff_dvd.mp
        ((h.of_dvd (by decide : 2 ∣ (2:ℕ)^2)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
      exact absurd ht (by decide)
    · by_cases hz : i = 0
      · subst i
        rw [show e = (e-2)+2 by omega, pow_add, pow_zero, one_mul, Nat.ModEq] at h
        omega
      · have hd : 2 ∣ 2^i * (2^e + 1) := dvd_mul_of_dvd_left (dvd_pow_self 2 hz) _
        have ht : 2 ∣ 3 := Nat.modEq_zero_iff_dvd.mp
          ((h.of_dvd (by decide : 2 ∣ (2:ℕ)^2)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
        exact absurd ht (by decide)
  · refine ⟨p^2, (Nat.odd_iff.mpr ho).pow, ?_⟩
    intro s hs
    obtain ⟨⟨i,e⟩,hi,rfl⟩ := mem_image.mp hs
    have hgood : e ∈ good := List.mem_toFinset.mp (mem_product.mp (mem_filter.mp hi).1).2
    intro h
    have hc := Nat.coprime_pow_primes 2 i hp Nat.prime_two (by omega)
    have hd : p^2 ∣ 2^i * (2^e+1) :=
      Nat.modEq_zero_iff_dvd.mp (h.symm.trans Nat.modulus_modEq_zero)
    exact Nat.squarefree_iff_prime_squarefree.mp (good_sq hgood) p hp
      (by rw [← pow_two]; exact hc.dvd_of_dvd_mul_left hd)

/-- On arbitrarily large odd inputs, every bounded pair with gap at most
55 admits a squarefree repeated shift. Even exponent zero is allowed. -/
public theorem repeated_shift_frequently (N : ℕ) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ∀ a b : ℕ, a < b → b ≤ N → b-a ≤ 55 →
    worksAt n (2^a + 2^b + 2^a) ∨ worksAt n (2^a + 2^b + 2^b) := by
  apply ((shift_pattern_iff (shifts N) ∅).mpr ⟨by simp,shifts_local N⟩).mono
  rintro n ⟨ho,hs,_⟩
  refine ⟨ho,?_⟩
  intro a b hab hb hd
  have h : b-a-1 ∈ good ∨ b-a+1 ∈ good :=
    gap_check ⟨b-a,by omega⟩ (Nat.sub_pos_of_lt hab)
  rcases h with h | h
  · left
    have he : 2^a + 2^b + 2^a = (2:ℕ)^(a+1) * (2^(b-a-1) + 1) := by
      rw [mul_add, mul_one, ← pow_add, show a+1+(b-a-1) = b by omega, pow_succ]
      omega
    rw [he]
    exact hs _ (shifts_mem (by omega) h (Or.inl (by omega)))
  · right
    have he : 2^a + 2^b + 2^b = (2:ℕ)^a * (2^(b-a+1) + 1) := by
      rw [mul_add, mul_one, ← pow_add, show a+(b-a+1) = b+1 by omega, pow_succ]
      omega
    rw [he]
    exact hs _ (shifts_mem (by omega) h (Or.inr (by omega)))

/-- The bound 57 and the associated window 2^57 + 2 cannot be lowered
for simultaneous exclusions with two positive exponents. -/
public theorem repeated_window_sharp :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ∀ a b : ℕ, 0 < a → a < b →
      (b ≤ 56 ∨ 2^a + 2^b < (2:ℕ)^57 + 2) →
      worksAt n (2^a + 2^b + 2^a) ∨ worksAt n (2^a + 2^b + 2^b) := by
  apply (repeated_shift_frequently 56).mono
  rintro n ⟨ho,hs⟩
  refine ⟨ho,?_⟩
  intro a b ha hab h
  have hb : b ≤ 56 := by
    rcases h with h | h
    · exact h
    by_contra! hbig
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 57 ≤ b by omega)
    omega
  exact hs a b hab hb (by omega)

-- The extra shift 242 excludes inputs divisible by 121. Chosen positive
-- shifts avoid the residue 6 modulo 121.
private def limited : Finset ℕ :=
  insert 242 ((((Icc 1 41) ×ˢ good.toFinset).image
    (fun x => (2:ℕ)^x.1 * (2^x.2 + 1))).filter (fun s => s % 121 ≠ 6))

private theorem limited_mem {i e : ℕ} (hi : 1 ≤ i) (ht : i ≤ 41) (he : e ∈ good)
    (hq : (2^i * (2^e + 1)) % 121 ≠ 6) : 2^i * (2^e + 1) ∈ limited :=
  mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨(i,e),mem_product.mpr
    ⟨mem_Icc.mpr ⟨hi,ht⟩,List.mem_toFinset.mpr he⟩,rfl⟩,hq⟩)

private theorem limited_local : localShifts limited := by
  intro p hp
  by_cases hp11 : p = 11
  · subst p
    refine ⟨127,by decide,?_⟩
    intro s hs he
    rcases mem_insert.mp hs with rfl | hs
    · exact absurd he (by decide)
    have ht : s % 121 ≠ 6 := (mem_filter.mp hs).2
    exact ht he.symm
  rcases hp.eq_two_or_odd with rfl | ho
  · refine ⟨1,by decide,?_⟩
    intro s hs he
    rcases mem_insert.mp hs with rfl | hs
    · exact absurd he (by decide)
    obtain ⟨⟨i,e⟩,hi,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
    have ih : 1 ≤ i := (mem_Icc.mp (mem_product.mp hi).1).1
    have hd : 2 ∣ 2^i * (2^e + 1) := dvd_mul_of_dvd_left
      (dvd_pow_self 2 (by omega : i ≠ 0)) _
    have ht : 2 ∣ 1 := Nat.modEq_zero_iff_dvd.mp
      ((he.of_dvd (by decide : 2 ∣ (2:ℕ)^2)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact absurd ht (by decide)
  · refine ⟨p^2,(Nat.odd_iff.mpr ho).pow,?_⟩
    intro s hs he
    have hd : p^2 ∣ s :=
      Nat.modEq_zero_iff_dvd.mp (he.symm.trans Nat.modulus_modEq_zero)
    rcases mem_insert.mp hs with rfl | hs
    · have hv : p ∣ 2 * 11^2 :=
        dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
      rcases hp.dvd_mul.mp hv with h | h
      · have hh := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        omega
      exact hp11 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp
        (hp.dvd_of_dvd_pow h))
    obtain ⟨⟨i,e⟩,hi,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
    have hgood : e ∈ good := List.mem_toFinset.mp (mem_product.mp hi).2
    have hc := Nat.coprime_pow_primes 2 i hp Nat.prime_two (by omega)
    exact Nat.squarefree_iff_prime_squarefree.mp (good_sq hgood) p hp
      (by rw [← pow_two]; exact hc.dvd_of_dvd_mul_left hd)

set_option maxHeartbeats 30000000 in
private theorem small_pairs : ∀ a b : Fin 42, 1 ≤ a.val → a.val < b.val →
    (b.val ≤ 40 ∨ a.val ≤ 30) →
    (b.val-a.val-1 ∈ good ∧ (2^a.val + 2^b.val + 2^a.val) % 121 ≠ 6) ∨
    (b.val-a.val+1 ∈ good ∧ (2^a.val + 2^b.val + 2^b.val) % 121 ≠ 6) := by
  decide +kernel

/-- Away from multiples of 5445 the second sharp thresholds are 41 and
2^41 + 2^31. This proves optimality for simultaneous exclusions only. -/
public theorem repeated_window_sharp_away :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ¬ 5445 ∣ n ∧ ∀ a b : ℕ, 0 < a → a < b →
      (b ≤ 40 ∨ 2^a + 2^b < (2:ℕ)^41 + 2^31) →
      worksAt n (2^a + 2^b + 2^a) ∨ worksAt n (2^a + 2^b + 2^b) := by
  apply ((shift_pattern_iff limited ∅).mpr ⟨by simp,limited_local⟩).mono
  rintro n ⟨ho,hs,_⟩
  refine ⟨ho,?_,?_⟩
  · obtain ⟨k,hk,he⟩ := hs 242 (mem_insert_self ..)
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp hk 11 (by decide) (by omega)
  intro a b ha hab h
  have hb : b ≤ 41 := by
    by_contra! hbig
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 42 ≤ b by omega)
    have h₁ : 0 < (2:ℕ)^a := Nat.pow_pos (by decide)
    omega
  have h' : b ≤ 40 ∨ a ≤ 30 := by
    by_contra! hbig
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 31 ≤ a by omega)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 41 ≤ b by omega)
    omega
  have hpc : (b-a-1 ∈ good ∧ (2^a + 2^b + 2^a) % 121 ≠ 6) ∨
      (b-a+1 ∈ good ∧ (2^a + 2^b + 2^b) % 121 ≠ 6) :=
    small_pairs ⟨a,by omega⟩ ⟨b,by omega⟩ ha hab h'
  rcases hpc with ⟨hg,hq⟩|⟨hg,hq⟩
  · left
    have he : 2^a + 2^b + 2^a = (2:ℕ)^(a+1) * (2^(b-a-1) + 1) := by
      rw [mul_add, mul_one, ← pow_add, show a+1+(b-a-1) = b by omega, pow_succ]
      omega
    rw [he] at hq ⊢
    exact hs _ (limited_mem (by omega) (by omega) hg hq)
  · right
    have he : 2^a + 2^b + 2^b = (2:ℕ)^a * (2^(b-a+1) + 1) := by
      rw [mul_add, mul_one, ← pow_add, show a+(b-a+1) = b+1 by omega, pow_succ]
      omega
    rw [he] at hq ⊢
    exact hs _ (limited_mem (by omega) (by omega) hg hq)

end Erdos11

#print axioms Erdos11.repeated_shift_frequently
#print axioms Erdos11.repeated_window_sharp
#print axioms Erdos11.repeated_window_sharp_away
