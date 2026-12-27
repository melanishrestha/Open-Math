module

public import Gap
public import Mathlib.Tactic.Primality.Lucas

/-!
# A finite lower bound on the order at a Wieferich prime

A checked tree of Lucas witnesses certifies a squarefree integer C. The
kernel then checks (2^d − 1) ∣ d C throughout the stated range. At an odd
Wieferich prime p, the order d modulo p² divides p − 1. Thus p cannot divide
d and the divisibility would force p² ∣ C.

The sorted tree is just a lookup device. Soundness requires no assumption
about ordering, about the supplied factors or about an external computation.
-/

@[expose] public section
namespace Erdos11
open Mathlib.Tactic.Primality

private inductive PrimeTree where
  | leaf
  | node (p a : ℕ) (fs : List (ℕ × ℕ)) (l r : PrimeTree)

private def PrimeTree.hit : PrimeTree → ℕ → Bool
  | .leaf, _ => false
  | .node p _ _ l r, q => if q = p then true else if q < p then l.hit q else r.hit q

private def PrimeTree.value : PrimeTree → ℕ
  | .leaf => 1
  | .node p _ _ l r => p * (l.value * r.value)

private def rowOK (t : PrimeTree) (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  p == 2 || (lucasCheck p a fs && fs.all fun f => f.1 < p && t.hit f.1)

private def PrimeTree.check (all : PrimeTree) : PrimeTree → Bool
  | .leaf => true
  | .node p a fs l r =>
    rowOK all p a fs && (Nat.gcd p (l.value * r.value) == 1) &&
      (Nat.gcd l.value r.value == 1) && PrimeTree.check all l && PrimeTree.check all r

private theorem row_of_hit {all t : PrimeTree} {p : ℕ}
    (h : PrimeTree.check all t = true) (hh : t.hit p = true) : ∃ a fs, rowOK all p a fs = true := by
  induction t with
  | leaf => simp [PrimeTree.hit] at hh
  | node q a fs l r il ir =>
    simp only [PrimeTree.check, Bool.and_eq_true] at h
    rw [PrimeTree.hit] at hh
    split at hh
    · subst p
      exact ⟨a, fs, h.1.1.1.1⟩
    · split at hh
      · exact il h.1.2 hh
      · exact ir h.2 hh

private theorem prime_of_row {all : PrimeTree} (hc : all.check all = true)
    (p a : ℕ) (fs : List (ℕ × ℕ)) (h : rowOK all p a fs = true) : p.Prime := by
  induction p using Nat.strong_induction_on generalizing a fs with
  | ind p ih =>
    simp only [rowOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨h, ho⟩
    · exact h.symm ▸ Nat.prime_two
    · refine prime_of_lucasCheck ?_ h
      intro f hf
      obtain ⟨lt, hh⟩ := ho f hf
      obtain ⟨a', fs', hk⟩ := row_of_hit hc hh
      exact ih _ lt a' fs' hk

private theorem tree_squarefree {all t : PrimeTree} (hc : all.check all = true)
    (ht : PrimeTree.check all t = true) : Squarefree t.value := by
  induction t with
  | leaf => simp [PrimeTree.value]
  | node p a fs l r il ir =>
    simp only [PrimeTree.check, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨hr, hp⟩, hcop⟩, hl⟩, hrr⟩ := ht
    have hp' := (prime_of_row hc p a fs hr).prime.squarefree
    rw [PrimeTree.value]
    exact (Nat.squarefree_mul hp).mpr ⟨hp', (Nat.squarefree_mul hcop).mpr ⟨il hl, ir hrr⟩⟩

private def allDivide (N : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => ((d+1)*N % (2^(d+1)-1) == 0) && allDivide N d

private theorem dvd_of_allDivide {N D : ℕ} (h : allDivide N D = true)
    {d : ℕ} (hd : 0 < d) (hb : d ≤ D) : (2^d-1) ∣ d*N := by
  induction D with
  | zero => omega
  | succ D ih =>
    simp only [allDivide, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_ne d (D+1) with he|he
    · subst d
      exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 (by omega)


private theorem order_lower_aux (t : PrimeTree) (D : ℕ) (hc : t.check t = true)
    (ha : allDivide t.value D = true) {p : ℕ} (hw : Wieferich p) :
    D < squareOrder p := by
  have hd := squareOrder_pos hw.1 hw.2.1
  have hnp := (wieferich_iff hw.1 hw.2.1).mp hw
  by_contra! h
  have he : 2^(squareOrder p) ≡ 1 [MOD p^2] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact pow_orderOf_eq_one _
  have h1 : 1 ≤ 2^(squareOrder p) := Nat.pow_pos (by decide)
  have hm := (Nat.modEq_iff_dvd' h1).mp he.symm
  have hp := (hw.1.coprime_iff_not_dvd.mpr hnp).pow_left 2
  have hh := hp.dvd_of_dvd_mul_left (hm.trans (dvd_of_allDivide ha hd h))
  rw [pow_two] at hh
  exact Nat.squarefree_iff_prime_squarefree.mp (tree_squarefree hc hc) p hw.1 hh


/- The 2855 nodes include the auxiliary primes used in Lucas tests. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private noncomputable def candidates : PrimeTree :=
  (.node 987143 5 [(2, 1), (13, 1), (37967, 1)]
    (.node 14197 11 [(2, 2), (3, 1), (7, 1), (13, 2)]
      (.node 2963 2 [(2, 1), (1481, 1)]
        (.node 1097 3 [(2, 3), (137, 1)]
          (.node 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)]
            (.node 197 2 [(2, 2), (7, 2)]
              (.node 83 2 [(2, 1), (41, 1)]
                (.node 37 2 [(2, 2), (3, 2)]
                  (.node 13 2 [(2, 2), (3, 1)]
                    (.node 5 2 [(2, 2)]
                      (.node 3 2 [(2, 1)]
                        (.node 2 0 [] .leaf .leaf)
                        .leaf)
                      (.node 11 2 [(2, 1), (5, 1)]
                        (.node 7 3 [(2, 1), (3, 1)] .leaf .leaf)
                        .leaf))
                    (.node 23 5 [(2, 1), (11, 1)]
                      (.node 19 2 [(2, 1), (3, 2)]
                        (.node 17 3 [(2, 4)] .leaf .leaf)
                        .leaf)
                      (.node 31 3 [(2, 1), (3, 1), (5, 1)]
                        (.node 29 2 [(2, 2), (7, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 61 2 [(2, 2), (3, 1), (5, 1)]
                    (.node 47 5 [(2, 1), (23, 1)]
                      (.node 43 3 [(2, 1), (3, 1), (7, 1)]
                        (.node 41 6 [(2, 3), (5, 1)] .leaf .leaf)
                        .leaf)
                      (.node 59 2 [(2, 1), (29, 1)]
                        (.node 53 2 [(2, 2), (13, 1)] .leaf .leaf)
                        .leaf))
                    (.node 73 5 [(2, 3), (3, 2)]
                      (.node 71 7 [(2, 1), (5, 1), (7, 1)]
                        (.node 67 2 [(2, 1), (3, 1), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 79 3 [(2, 1), (3, 1), (13, 1)] .leaf .leaf))))
                (.node 139 2 [(2, 1), (3, 1), (23, 1)]
                  (.node 109 6 [(2, 2), (3, 3)]
                    (.node 101 2 [(2, 2), (5, 2)]
                      (.node 97 5 [(2, 5), (3, 1)]
                        (.node 89 3 [(2, 3), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 107 2 [(2, 1), (53, 1)]
                        (.node 103 5 [(2, 1), (3, 1), (17, 1)] .leaf .leaf)
                        .leaf))
                    (.node 131 2 [(2, 1), (5, 1), (13, 1)]
                      (.node 127 3 [(2, 1), (3, 2), (7, 1)]
                        (.node 113 3 [(2, 4), (7, 1)] .leaf .leaf)
                        .leaf)
                      (.node 137 3 [(2, 3), (17, 1)] .leaf .leaf)))
                  (.node 173 2 [(2, 2), (43, 1)]
                    (.node 157 5 [(2, 2), (3, 1), (13, 1)]
                      (.node 151 6 [(2, 1), (3, 1), (5, 2)]
                        (.node 149 2 [(2, 2), (37, 1)] .leaf .leaf)
                        .leaf)
                      (.node 167 5 [(2, 1), (83, 1)]
                        (.node 163 2 [(2, 1), (3, 4)] .leaf .leaf)
                        .leaf))
                    (.node 191 19 [(2, 1), (5, 1), (19, 1)]
                      (.node 181 2 [(2, 2), (3, 2), (5, 1)]
                        (.node 179 2 [(2, 1), (89, 1)] .leaf .leaf)
                        .leaf)
                      (.node 193 5 [(2, 6), (3, 1)] .leaf .leaf)))))
              (.node 337 10 [(2, 4), (3, 1), (7, 1)]
                (.node 269 2 [(2, 2), (67, 1)]
                  (.node 233 3 [(2, 3), (29, 1)]
                    (.node 223 3 [(2, 1), (3, 1), (37, 1)]
                      (.node 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)]
                        (.node 199 3 [(2, 1), (3, 2), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 229 6 [(2, 2), (3, 1), (19, 1)]
                        (.node 227 2 [(2, 1), (113, 1)] .leaf .leaf)
                        .leaf))
                    (.node 251 6 [(2, 1), (5, 3)]
                      (.node 241 7 [(2, 4), (3, 1), (5, 1)]
                        (.node 239 7 [(2, 1), (7, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 263 5 [(2, 1), (131, 1)]
                        (.node 257 3 [(2, 8)] .leaf .leaf)
                        .leaf)))
                  (.node 307 5 [(2, 1), (3, 2), (17, 1)]
                    (.node 281 3 [(2, 3), (5, 1), (7, 1)]
                      (.node 277 5 [(2, 2), (3, 1), (23, 1)]
                        (.node 271 6 [(2, 1), (3, 3), (5, 1)] .leaf .leaf)
                        .leaf)
                      (.node 293 2 [(2, 2), (73, 1)]
                        (.node 283 3 [(2, 1), (3, 1), (47, 1)] .leaf .leaf)
                        .leaf))
                    (.node 317 2 [(2, 2), (79, 1)]
                      (.node 313 10 [(2, 3), (3, 1), (13, 1)]
                        (.node 311 17 [(2, 1), (5, 1), (31, 1)] .leaf .leaf)
                        .leaf)
                      (.node 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] .leaf .leaf))))
                (.node 401 3 [(2, 4), (5, 2)]
                  (.node 373 2 [(2, 2), (3, 1), (31, 1)]
                    (.node 353 3 [(2, 5), (11, 1)]
                      (.node 349 2 [(2, 2), (3, 1), (29, 1)]
                        (.node 347 2 [(2, 1), (173, 1)] .leaf .leaf)
                        .leaf)
                      (.node 367 6 [(2, 1), (3, 1), (61, 1)]
                        (.node 359 7 [(2, 1), (179, 1)] .leaf .leaf)
                        .leaf))
                    (.node 389 2 [(2, 2), (97, 1)]
                      (.node 383 5 [(2, 1), (191, 1)]
                        (.node 379 2 [(2, 1), (3, 3), (7, 1)] .leaf .leaf)
                        .leaf)
                      (.node 397 5 [(2, 2), (3, 2), (11, 1)] .leaf .leaf)))
                  (.node 439 15 [(2, 1), (3, 1), (73, 1)]
                    (.node 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)]
                      (.node 419 2 [(2, 1), (11, 1), (19, 1)]
                        (.node 409 21 [(2, 3), (3, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 433 5 [(2, 4), (3, 3)]
                        (.node 431 7 [(2, 1), (5, 1), (43, 1)] .leaf .leaf)
                        .leaf))
                    (.node 457 13 [(2, 3), (3, 1), (19, 1)]
                      (.node 449 3 [(2, 6), (7, 1)]
                        (.node 443 2 [(2, 1), (13, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 461 2 [(2, 2), (5, 1), (23, 1)] .leaf .leaf))))))
            (.node 773 2 [(2, 2), (193, 1)]
              (.node 619 2 [(2, 1), (3, 1), (103, 1)]
                (.node 563 2 [(2, 1), (281, 1)]
                  (.node 503 5 [(2, 1), (251, 1)]
                    (.node 487 3 [(2, 1), (3, 5)]
                      (.node 479 13 [(2, 1), (239, 1)]
                        (.node 467 2 [(2, 1), (233, 1)] .leaf .leaf)
                        .leaf)
                      (.node 499 7 [(2, 1), (3, 1), (83, 1)]
                        (.node 491 2 [(2, 1), (5, 1), (7, 2)] .leaf .leaf)
                        .leaf))
                    (.node 523 2 [(2, 1), (3, 2), (29, 1)]
                      (.node 521 3 [(2, 3), (5, 1), (13, 1)]
                        (.node 509 2 [(2, 2), (127, 1)] .leaf .leaf)
                        .leaf)
                      (.node 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)]
                        (.node 541 2 [(2, 2), (3, 3), (5, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 599 7 [(2, 1), (13, 1), (23, 1)]
                    (.node 577 5 [(2, 6), (3, 2)]
                      (.node 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)]
                        (.node 569 3 [(2, 3), (71, 1)] .leaf .leaf)
                        .leaf)
                      (.node 593 3 [(2, 4), (37, 1)]
                        (.node 587 2 [(2, 1), (293, 1)] .leaf .leaf)
                        .leaf))
                    (.node 613 2 [(2, 2), (3, 2), (17, 1)]
                      (.node 607 3 [(2, 1), (3, 1), (101, 1)]
                        (.node 601 7 [(2, 3), (3, 1), (5, 2)] .leaf .leaf)
                        .leaf)
                      (.node 617 3 [(2, 3), (7, 1), (11, 1)] .leaf .leaf))))
                (.node 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)]
                  (.node 659 2 [(2, 1), (7, 1), (47, 1)]
                    (.node 643 11 [(2, 1), (3, 1), (107, 1)]
                      (.node 641 3 [(2, 7), (5, 1)]
                        (.node 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)] .leaf .leaf)
                        .leaf)
                      (.node 653 2 [(2, 2), (163, 1)]
                        (.node 647 5 [(2, 1), (17, 1), (19, 1)] .leaf .leaf)
                        .leaf))
                    (.node 677 2 [(2, 2), (13, 2)]
                      (.node 673 5 [(2, 5), (3, 1), (7, 1)]
                        (.node 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 683 5 [(2, 1), (11, 1), (31, 1)] .leaf .leaf)))
                  (.node 739 3 [(2, 1), (3, 2), (41, 1)]
                    (.node 719 11 [(2, 1), (359, 1)]
                      (.node 709 2 [(2, 2), (3, 1), (59, 1)]
                        (.node 701 2 [(2, 2), (5, 2), (7, 1)] .leaf .leaf)
                        .leaf)
                      (.node 733 6 [(2, 2), (3, 1), (61, 1)]
                        (.node 727 5 [(2, 1), (3, 1), (11, 2)] .leaf .leaf)
                        .leaf))
                    (.node 757 2 [(2, 2), (3, 3), (7, 1)]
                      (.node 751 3 [(2, 1), (3, 1), (5, 3)]
                        (.node 743 5 [(2, 1), (7, 1), (53, 1)] .leaf .leaf)
                        .leaf)
                      (.node 761 6 [(2, 3), (5, 1), (19, 1)] .leaf .leaf)))))
              (.node 941 2 [(2, 2), (5, 1), (47, 1)]
                (.node 857 3 [(2, 3), (107, 1)]
                  (.node 823 3 [(2, 1), (3, 1), (137, 1)]
                    (.node 809 3 [(2, 3), (101, 1)]
                      (.node 797 2 [(2, 2), (199, 1)]
                        (.node 787 2 [(2, 1), (3, 1), (131, 1)] .leaf .leaf)
                        .leaf)
                      (.node 821 2 [(2, 2), (5, 1), (41, 1)]
                        (.node 811 3 [(2, 1), (3, 4), (5, 1)] .leaf .leaf)
                        .leaf))
                    (.node 839 11 [(2, 1), (419, 1)]
                      (.node 829 2 [(2, 2), (3, 2), (23, 1)]
                        (.node 827 2 [(2, 1), (7, 1), (59, 1)] .leaf .leaf)
                        .leaf)
                      (.node 853 2 [(2, 2), (3, 1), (71, 1)] .leaf .leaf)))
                  (.node 887 5 [(2, 1), (443, 1)]
                    (.node 877 2 [(2, 2), (3, 1), (73, 1)]
                      (.node 863 5 [(2, 1), (431, 1)]
                        (.node 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)] .leaf .leaf)
                        .leaf)
                      (.node 883 2 [(2, 1), (3, 2), (7, 2)]
                        (.node 881 3 [(2, 4), (5, 1), (11, 1)] .leaf .leaf)
                        .leaf))
                    (.node 929 3 [(2, 5), (29, 1)]
                      (.node 919 7 [(2, 1), (3, 3), (17, 1)]
                        (.node 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)] .leaf .leaf)
                        .leaf)
                      (.node 937 5 [(2, 3), (3, 2), (13, 1)] .leaf .leaf))))
                (.node 1031 14 [(2, 1), (5, 1), (103, 1)]
                  (.node 997 7 [(2, 2), (3, 1), (83, 1)]
                    (.node 971 6 [(2, 1), (5, 1), (97, 1)]
                      (.node 953 3 [(2, 3), (7, 1), (17, 1)]
                        (.node 947 2 [(2, 1), (11, 1), (43, 1)] .leaf .leaf)
                        .leaf)
                      (.node 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)]
                        (.node 983 5 [(2, 1), (491, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1019 2 [(2, 1), (509, 1)]
                      (.node 1013 3 [(2, 2), (11, 1), (23, 1)]
                        (.node 1009 11 [(2, 4), (3, 2), (7, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)] .leaf .leaf)))
                  (.node 1063 3 [(2, 1), (3, 2), (59, 1)]
                    (.node 1049 3 [(2, 3), (131, 1)]
                      (.node 1039 3 [(2, 1), (3, 1), (173, 1)]
                        (.node 1033 5 [(2, 3), (3, 1), (43, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1061 2 [(2, 2), (5, 1), (53, 1)]
                        (.node 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1091 2 [(2, 1), (5, 1), (109, 1)]
                      (.node 1087 3 [(2, 1), (3, 1), (181, 1)]
                        (.node 1069 6 [(2, 2), (3, 1), (89, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] .leaf .leaf)))))))
          (.node 1873 10 [(2, 4), (3, 2), (13, 1)]
            (.node 1459 3 [(2, 1), (3, 6)]
              (.node 1283 2 [(2, 1), (641, 1)]
                (.node 1193 3 [(2, 3), (149, 1)]
                  (.node 1151 17 [(2, 1), (5, 2), (23, 1)]
                    (.node 1117 2 [(2, 2), (3, 2), (31, 1)]
                      (.node 1109 2 [(2, 2), (277, 1)]
                        (.node 1103 5 [(2, 1), (19, 1), (29, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1129 11 [(2, 3), (3, 1), (47, 1)]
                        (.node 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)]
                      (.node 1163 5 [(2, 1), (7, 1), (83, 1)]
                        (.node 1153 5 [(2, 7), (3, 2)] .leaf .leaf)
                        .leaf)
                      (.node 1187 2 [(2, 1), (593, 1)]
                        (.node 1181 7 [(2, 2), (5, 1), (59, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 1237 2 [(2, 2), (3, 1), (103, 1)]
                    (.node 1223 5 [(2, 1), (13, 1), (47, 1)]
                      (.node 1217 3 [(2, 6), (19, 1)]
                        (.node 1201 11 [(2, 4), (3, 1), (5, 2)] .leaf .leaf)
                        .leaf)
                      (.node 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)]
                        (.node 1229 2 [(2, 2), (307, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1277 2 [(2, 2), (11, 1), (29, 1)]
                      (.node 1259 2 [(2, 1), (17, 1), (37, 1)]
                        (.node 1249 7 [(2, 5), (3, 1), (13, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1279 3 [(2, 1), (3, 2), (71, 1)] .leaf .leaf))))
                (.node 1373 2 [(2, 2), (7, 3)]
                  (.node 1319 13 [(2, 1), (659, 1)]
                    (.node 1301 2 [(2, 2), (5, 2), (13, 1)]
                      (.node 1297 10 [(2, 4), (3, 4)]
                        (.node 1289 6 [(2, 3), (7, 1), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1307 2 [(2, 1), (653, 1)]
                        (.node 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1361 3 [(2, 4), (5, 1), (17, 1)]
                      (.node 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)]
                        (.node 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1367 5 [(2, 1), (683, 1)] .leaf .leaf)))
                  (.node 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)]
                    (.node 1409 3 [(2, 7), (11, 1)]
                      (.node 1399 13 [(2, 1), (3, 1), (233, 1)]
                        (.node 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1427 2 [(2, 1), (23, 1), (31, 1)]
                        (.node 1423 3 [(2, 1), (3, 2), (79, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1451 2 [(2, 1), (5, 2), (29, 1)]
                      (.node 1447 3 [(2, 1), (3, 1), (241, 1)]
                        (.node 1433 3 [(2, 3), (179, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1453 2 [(2, 2), (3, 1), (11, 2)] .leaf .leaf)))))
              (.node 1637 2 [(2, 2), (409, 1)]
                (.node 1553 3 [(2, 4), (97, 1)]
                  (.node 1499 2 [(2, 1), (7, 1), (107, 1)]
                    (.node 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)]
                      (.node 1481 3 [(2, 3), (5, 1), (37, 1)]
                        (.node 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)] .leaf .leaf)
                        .leaf)
                      (.node 1493 2 [(2, 2), (373, 1)]
                        (.node 1487 5 [(2, 1), (743, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1543 5 [(2, 1), (3, 1), (257, 1)]
                      (.node 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)]
                        (.node 1523 2 [(2, 1), (761, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1549 2 [(2, 2), (3, 2), (43, 1)] .leaf .leaf)))
                  (.node 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)]
                    (.node 1571 2 [(2, 1), (5, 1), (157, 1)]
                      (.node 1567 3 [(2, 1), (3, 3), (29, 1)]
                        (.node 1559 19 [(2, 1), (19, 1), (41, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1583 5 [(2, 1), (7, 1), (113, 1)]
                        (.node 1579 3 [(2, 1), (3, 1), (263, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1619 2 [(2, 1), (809, 1)]
                      (.node 1613 3 [(2, 2), (13, 1), (31, 1)]
                        (.node 1609 7 [(2, 3), (3, 1), (67, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1627 3 [(2, 1), (3, 1), (271, 1)] .leaf .leaf))))
                (.node 1753 7 [(2, 3), (3, 1), (73, 1)]
                  (.node 1709 3 [(2, 2), (7, 1), (61, 1)]
                    (.node 1667 2 [(2, 1), (7, 2), (17, 1)]
                      (.node 1663 3 [(2, 1), (3, 1), (277, 1)]
                        (.node 1657 11 [(2, 3), (3, 2), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1699 3 [(2, 1), (3, 1), (283, 1)]
                        (.node 1697 3 [(2, 5), (53, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1733 2 [(2, 2), (433, 1)]
                      (.node 1723 3 [(2, 1), (3, 1), (7, 1), (41, 1)]
                        (.node 1721 3 [(2, 3), (5, 1), (43, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1747 2 [(2, 1), (3, 2), (97, 1)] .leaf .leaf)))
                  (.node 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)]
                    (.node 1787 2 [(2, 1), (19, 1), (47, 1)]
                      (.node 1783 10 [(2, 1), (3, 4), (11, 1)]
                        (.node 1777 5 [(2, 4), (3, 1), (37, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1811 6 [(2, 1), (5, 1), (181, 1)]
                        (.node 1801 11 [(2, 3), (3, 2), (5, 2)] .leaf .leaf)
                        .leaf))
                    (.node 1867 2 [(2, 1), (3, 1), (311, 1)]
                      (.node 1861 2 [(2, 2), (3, 1), (5, 1), (31, 1)]
                        (.node 1847 5 [(2, 1), (13, 1), (71, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)] .leaf .leaf))))))
            (.node 2399 11 [(2, 1), (11, 1), (109, 1)]
              (.node 2137 10 [(2, 3), (3, 1), (89, 1)]
                (.node 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)]
                  (.node 1933 5 [(2, 2), (3, 1), (7, 1), (23, 1)]
                    (.node 1907 2 [(2, 1), (953, 1)]
                      (.node 1901 2 [(2, 2), (5, 2), (19, 1)]
                        (.node 1889 3 [(2, 5), (59, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1931 2 [(2, 1), (5, 1), (193, 1)]
                        (.node 1913 3 [(2, 3), (239, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1987 2 [(2, 1), (3, 1), (331, 1)]
                      (.node 1973 2 [(2, 2), (17, 1), (29, 1)]
                        (.node 1951 3 [(2, 1), (3, 1), (5, 2), (13, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2003 5 [(2, 1), (7, 1), (11, 1), (13, 1)]
                        (.node 1999 3 [(2, 1), (3, 3), (37, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 2087 5 [(2, 1), (7, 1), (149, 1)]
                    (.node 2039 7 [(2, 1), (1019, 1)]
                      (.node 2029 2 [(2, 2), (3, 1), (13, 2)]
                        (.node 2017 5 [(2, 5), (3, 2), (7, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2081 3 [(2, 5), (5, 1), (13, 1)]
                        (.node 2063 5 [(2, 1), (1031, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2113 5 [(2, 6), (3, 1), (11, 1)]
                      (.node 2111 7 [(2, 1), (5, 1), (211, 1)]
                        (.node 2089 7 [(2, 3), (3, 2), (29, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2129 3 [(2, 4), (7, 1), (19, 1)] .leaf .leaf))))
                (.node 2293 2 [(2, 2), (3, 1), (191, 1)]
                  (.node 2207 5 [(2, 1), (1103, 1)]
                    (.node 2153 3 [(2, 3), (269, 1)]
                      (.node 2143 3 [(2, 1), (3, 2), (7, 1), (17, 1)]
                        (.node 2141 2 [(2, 2), (5, 1), (107, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2203 5 [(2, 1), (3, 1), (367, 1)]
                        (.node 2179 7 [(2, 1), (3, 2), (11, 2)] .leaf .leaf)
                        .leaf))
                    (.node 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)]
                      (.node 2273 3 [(2, 5), (71, 1)]
                        (.node 2239 3 [(2, 1), (3, 1), (373, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2287 19 [(2, 1), (3, 2), (127, 1)] .leaf .leaf)))
                  (.node 2347 3 [(2, 1), (3, 1), (17, 1), (23, 1)]
                    (.node 2311 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]
                      (.node 2309 2 [(2, 2), (577, 1)]
                        (.node 2297 5 [(2, 3), (7, 1), (41, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2341 7 [(2, 2), (3, 2), (5, 1), (13, 1)]
                        (.node 2333 2 [(2, 2), (11, 1), (53, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2377 5 [(2, 3), (3, 3), (11, 1)]
                      (.node 2371 2 [(2, 1), (3, 1), (5, 1), (79, 1)]
                        (.node 2351 13 [(2, 1), (5, 2), (47, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2389 2 [(2, 2), (3, 1), (199, 1)] .leaf .leaf)))))
              (.node 2689 19 [(2, 7), (3, 1), (7, 1)]
                (.node 2543 5 [(2, 1), (31, 1), (41, 1)]
                  (.node 2447 5 [(2, 1), (1223, 1)]
                    (.node 2423 5 [(2, 1), (7, 1), (173, 1)]
                      (.node 2417 3 [(2, 4), (151, 1)]
                        (.node 2411 6 [(2, 1), (5, 1), (241, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2441 6 [(2, 3), (5, 1), (61, 1)]
                        (.node 2437 2 [(2, 2), (3, 1), (7, 1), (29, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)]
                      (.node 2521 17 [(2, 3), (3, 2), (5, 1), (7, 1)]
                        (.node 2503 3 [(2, 1), (3, 2), (139, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2539 2 [(2, 1), (3, 3), (47, 1)] .leaf .leaf)))
                  (.node 2647 3 [(2, 1), (3, 3), (7, 2)]
                    (.node 2609 3 [(2, 4), (163, 1)]
                      (.node 2593 7 [(2, 5), (3, 4)]
                        (.node 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2633 3 [(2, 3), (7, 1), (47, 1)]
                        (.node 2621 2 [(2, 2), (5, 1), (131, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2677 2 [(2, 2), (3, 1), (223, 1)]
                      (.node 2663 5 [(2, 1), (11, 3)]
                        (.node 2657 3 [(2, 5), (83, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2687 5 [(2, 1), (17, 1), (79, 1)] .leaf .leaf))))
                (.node 2837 2 [(2, 2), (709, 1)]
                  (.node 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]
                    (.node 2711 7 [(2, 1), (5, 1), (271, 1)]
                      (.node 2707 2 [(2, 1), (3, 1), (11, 1), (41, 1)]
                        (.node 2699 2 [(2, 1), (19, 1), (71, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2729 3 [(2, 3), (11, 1), (31, 1)]
                        (.node 2713 5 [(2, 3), (3, 1), (113, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2819 2 [(2, 1), (1409, 1)]
                      (.node 2753 3 [(2, 6), (43, 1)]
                        (.node 2749 6 [(2, 2), (3, 1), (229, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2833 5 [(2, 4), (3, 1), (59, 1)] .leaf .leaf)))
                  (.node 2897 3 [(2, 4), (181, 1)]
                    (.node 2857 11 [(2, 3), (3, 1), (7, 1), (17, 1)]
                      (.node 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)]
                        (.node 2843 2 [(2, 1), (7, 2), (29, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2887 5 [(2, 1), (3, 1), (13, 1), (37, 1)]
                        (.node 2861 2 [(2, 2), (5, 1), (11, 1), (13, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2953 13 [(2, 3), (3, 2), (41, 1)]
                      (.node 2909 2 [(2, 2), (727, 1)]
                        (.node 2903 5 [(2, 1), (1451, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2957 2 [(2, 2), (739, 1)] .leaf .leaf))))))))
        (.node 6473 3 [(2, 3), (809, 1)]
          (.node 4423 3 [(2, 1), (3, 1), (11, 1), (67, 1)]
            (.node 3623 5 [(2, 1), (1811, 1)]
              (.node 3361 22 [(2, 5), (3, 1), (5, 1), (7, 1)]
                (.node 3217 5 [(2, 4), (3, 1), (67, 1)]
                  (.node 3121 7 [(2, 4), (3, 1), (5, 1), (13, 1)]
                    (.node 3037 2 [(2, 2), (3, 1), (11, 1), (23, 1)]
                      (.node 2999 17 [(2, 1), (1499, 1)]
                        (.node 2971 10 [(2, 1), (3, 3), (5, 1), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3079 6 [(2, 1), (3, 4), (19, 1)]
                        (.node 3061 6 [(2, 2), (3, 2), (5, 1), (17, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3181 7 [(2, 2), (3, 1), (5, 1), (53, 1)]
                      (.node 3163 3 [(2, 1), (3, 1), (17, 1), (31, 1)]
                        (.node 3137 3 [(2, 6), (7, 2)] .leaf .leaf)
                        .leaf)
                      (.node 3191 11 [(2, 1), (5, 1), (11, 1), (29, 1)]
                        (.node 3187 2 [(2, 1), (3, 3), (59, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 3301 6 [(2, 2), (3, 1), (5, 2), (11, 1)]
                    (.node 3259 3 [(2, 1), (3, 2), (181, 1)]
                      (.node 3229 6 [(2, 2), (3, 1), (269, 1)]
                        (.node 3221 10 [(2, 2), (5, 1), (7, 1), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3299 2 [(2, 1), (17, 1), (97, 1)]
                        (.node 3271 3 [(2, 1), (3, 1), (5, 1), (109, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3323 2 [(2, 1), (11, 1), (151, 1)]
                      (.node 3313 10 [(2, 4), (3, 2), (23, 1)]
                        (.node 3307 2 [(2, 1), (3, 1), (19, 1), (29, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3331 3 [(2, 1), (3, 2), (5, 1), (37, 1)] .leaf .leaf))))
                (.node 3469 2 [(2, 2), (3, 1), (17, 2)]
                  (.node 3433 5 [(2, 3), (3, 1), (11, 1), (13, 1)]
                    (.node 3391 3 [(2, 1), (3, 1), (5, 1), (113, 1)]
                      (.node 3389 3 [(2, 2), (7, 1), (11, 2)]
                        (.node 3373 5 [(2, 2), (3, 1), (281, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3413 2 [(2, 2), (853, 1)]
                        (.node 3407 5 [(2, 1), (13, 1), (131, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3461 2 [(2, 2), (5, 1), (173, 1)]
                      (.node 3457 7 [(2, 7), (3, 3)]
                        (.node 3449 3 [(2, 3), (431, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3467 2 [(2, 1), (1733, 1)] .leaf .leaf)))
                  (.node 3541 7 [(2, 2), (3, 1), (5, 1), (59, 1)]
                    (.node 3527 5 [(2, 1), (41, 1), (43, 1)]
                      (.node 3517 2 [(2, 2), (3, 1), (293, 1)]
                        (.node 3511 7 [(2, 1), (3, 3), (5, 1), (13, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3539 2 [(2, 1), (29, 1), (61, 1)]
                        (.node 3529 17 [(2, 3), (3, 2), (7, 2)] .leaf .leaf)
                        .leaf))
                    (.node 3581 2 [(2, 2), (5, 1), (179, 1)]
                      (.node 3557 2 [(2, 2), (7, 1), (127, 1)]
                        (.node 3547 2 [(2, 1), (3, 2), (197, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3583 3 [(2, 1), (3, 2), (199, 1)] .leaf .leaf)))))
              (.node 4049 3 [(2, 4), (11, 1), (23, 1)]
                (.node 3779 2 [(2, 1), (1889, 1)]
                  (.node 3701 2 [(2, 2), (5, 2), (37, 1)]
                    (.node 3677 2 [(2, 2), (919, 1)]
                      (.node 3673 5 [(2, 3), (3, 3), (17, 1)]
                        (.node 3643 2 [(2, 1), (3, 1), (607, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3697 5 [(2, 4), (3, 1), (7, 1), (11, 1)]
                        (.node 3691 2 [(2, 1), (3, 2), (5, 1), (41, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3761 3 [(2, 4), (5, 1), (47, 1)]
                      (.node 3739 7 [(2, 1), (3, 1), (7, 1), (89, 1)]
                        (.node 3727 3 [(2, 1), (3, 4), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3769 7 [(2, 3), (3, 1), (157, 1)]
                        (.node 3767 5 [(2, 1), (7, 1), (269, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 3911 13 [(2, 1), (5, 1), (17, 1), (23, 1)]
                    (.node 3853 2 [(2, 2), (3, 2), (107, 1)]
                      (.node 3821 3 [(2, 2), (5, 1), (191, 1)]
                        (.node 3797 2 [(2, 2), (13, 1), (73, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3889 11 [(2, 4), (3, 5)]
                        (.node 3863 5 [(2, 1), (1931, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4007 5 [(2, 1), (2003, 1)]
                      (.node 3943 3 [(2, 1), (3, 3), (73, 1)]
                        (.node 3923 2 [(2, 1), (37, 1), (53, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)] .leaf .leaf))))
                (.node 4219 2 [(2, 1), (3, 1), (19, 1), (37, 1)]
                  (.node 4153 5 [(2, 3), (3, 1), (173, 1)]
                    (.node 4079 11 [(2, 1), (2039, 1)]
                      (.node 4057 5 [(2, 3), (3, 1), (13, 2)]
                        (.node 4051 10 [(2, 1), (3, 4), (5, 2)] .leaf .leaf)
                        .leaf)
                      (.node 4133 2 [(2, 2), (1033, 1)]
                        (.node 4127 5 [(2, 1), (2063, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4211 6 [(2, 1), (5, 1), (421, 1)]
                      (.node 4177 5 [(2, 4), (3, 2), (29, 1)]
                        (.node 4157 2 [(2, 2), (1039, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4217 3 [(2, 3), (17, 1), (31, 1)] .leaf .leaf)))
                  (.node 4327 3 [(2, 1), (3, 1), (7, 1), (103, 1)]
                    (.node 4271 7 [(2, 1), (5, 1), (7, 1), (61, 1)]
                      (.node 4243 2 [(2, 1), (3, 1), (7, 1), (101, 1)]
                        (.node 4241 3 [(2, 4), (5, 1), (53, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4289 3 [(2, 6), (67, 1)]
                        (.node 4273 5 [(2, 4), (3, 1), (89, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4409 3 [(2, 3), (19, 1), (29, 1)]
                      (.node 4373 2 [(2, 2), (1093, 1)]
                        (.node 4357 2 [(2, 2), (3, 2), (11, 2)] .leaf .leaf)
                        .leaf)
                      (.node 4421 3 [(2, 2), (5, 1), (13, 1), (17, 1)] .leaf .leaf))))))
            (.node 5399 7 [(2, 1), (2699, 1)]
              (.node 4871 11 [(2, 1), (5, 1), (487, 1)]
                (.node 4643 5 [(2, 1), (11, 1), (211, 1)]
                  (.node 4523 5 [(2, 1), (7, 1), (17, 1), (19, 1)]
                    (.node 4481 3 [(2, 7), (5, 1), (7, 1)]
                      (.node 4463 5 [(2, 1), (23, 1), (97, 1)]
                        (.node 4441 21 [(2, 3), (3, 1), (5, 1), (37, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4517 2 [(2, 2), (1129, 1)]
                        (.node 4513 7 [(2, 5), (3, 1), (47, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4603 2 [(2, 1), (3, 1), (13, 1), (59, 1)]
                      (.node 4567 3 [(2, 1), (3, 1), (761, 1)]
                        (.node 4549 6 [(2, 2), (3, 1), (379, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4639 3 [(2, 1), (3, 1), (773, 1)]
                        (.node 4637 2 [(2, 2), (19, 1), (61, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 4733 5 [(2, 2), (7, 1), (13, 2)]
                    (.node 4703 5 [(2, 1), (2351, 1)]
                      (.node 4663 3 [(2, 1), (3, 2), (7, 1), (37, 1)]
                        (.node 4657 15 [(2, 4), (3, 1), (97, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4729 17 [(2, 3), (3, 1), (197, 1)]
                        (.node 4721 6 [(2, 4), (5, 1), (59, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4813 2 [(2, 2), (3, 1), (401, 1)]
                      (.node 4799 7 [(2, 1), (2399, 1)]
                        (.node 4793 3 [(2, 3), (599, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4861 11 [(2, 2), (3, 5), (5, 1)] .leaf .leaf))))
                (.node 5153 5 [(2, 5), (7, 1), (23, 1)]
                  (.node 4999 3 [(2, 1), (3, 1), (7, 2), (17, 1)]
                    (.node 4951 6 [(2, 1), (3, 2), (5, 2), (11, 1)]
                      (.node 4933 2 [(2, 2), (3, 2), (137, 1)]
                        (.node 4889 3 [(2, 3), (13, 1), (47, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4993 5 [(2, 7), (3, 1), (13, 1)]
                        (.node 4973 2 [(2, 2), (11, 1), (113, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5059 2 [(2, 1), (3, 2), (281, 1)]
                      (.node 5051 2 [(2, 1), (5, 2), (101, 1)]
                        (.node 5003 2 [(2, 1), (41, 1), (61, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5077 2 [(2, 2), (3, 3), (47, 1)] .leaf .leaf)))
                  (.node 5303 5 [(2, 1), (11, 1), (241, 1)]
                    (.node 5233 10 [(2, 4), (3, 1), (109, 1)]
                      (.node 5209 17 [(2, 3), (3, 1), (7, 1), (31, 1)]
                        (.node 5197 7 [(2, 2), (3, 1), (433, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5281 7 [(2, 5), (3, 1), (5, 1), (11, 1)]
                        (.node 5279 7 [(2, 1), (7, 1), (13, 1), (29, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5347 3 [(2, 1), (3, 5), (11, 1)]
                      (.node 5333 2 [(2, 2), (31, 1), (43, 1)]
                        (.node 5309 2 [(2, 2), (1327, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5381 3 [(2, 2), (5, 1), (269, 1)] .leaf .leaf)))))
              (.node 5807 5 [(2, 1), (2903, 1)]
                (.node 5623 5 [(2, 1), (3, 1), (937, 1)]
                  (.node 5503 3 [(2, 1), (3, 1), (7, 1), (131, 1)]
                    (.node 5431 3 [(2, 1), (3, 1), (5, 1), (181, 1)]
                      (.node 5419 3 [(2, 1), (3, 2), (7, 1), (43, 1)]
                        (.node 5417 3 [(2, 3), (677, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5479 3 [(2, 1), (3, 1), (11, 1), (83, 1)]
                        (.node 5449 7 [(2, 3), (3, 1), (227, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5569 13 [(2, 6), (3, 1), (29, 1)]
                      (.node 5531 10 [(2, 1), (5, 1), (7, 1), (79, 1)]
                        (.node 5527 5 [(2, 1), (3, 2), (307, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5581 6 [(2, 2), (3, 2), (5, 1), (31, 1)] .leaf .leaf)))
                  (.node 5693 2 [(2, 2), (1423, 1)]
                    (.node 5653 5 [(2, 2), (3, 2), (157, 1)]
                      (.node 5641 14 [(2, 3), (3, 1), (5, 1), (47, 1)]
                        (.node 5639 7 [(2, 1), (2819, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5689 11 [(2, 3), (3, 2), (79, 1)]
                        (.node 5683 2 [(2, 1), (3, 1), (947, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5741 2 [(2, 2), (5, 1), (7, 1), (41, 1)]
                      (.node 5737 5 [(2, 3), (3, 1), (239, 1)]
                        (.node 5711 19 [(2, 1), (5, 1), (571, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5779 2 [(2, 1), (3, 3), (107, 1)] .leaf .leaf))))
                (.node 6199 3 [(2, 1), (3, 1), (1033, 1)]
                  (.node 5981 3 [(2, 2), (5, 1), (13, 1), (23, 1)]
                    (.node 5857 7 [(2, 5), (3, 1), (61, 1)]
                      (.node 5849 3 [(2, 3), (17, 1), (43, 1)]
                        (.node 5813 2 [(2, 2), (1453, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5881 31 [(2, 3), (3, 1), (5, 1), (7, 2)]
                        (.node 5861 3 [(2, 2), (5, 1), (293, 1)] .leaf .leaf)
                        .leaf))
                    (.node 6113 3 [(2, 5), (191, 1)]
                      (.node 6043 5 [(2, 1), (3, 1), (19, 1), (53, 1)]
                        (.node 6037 5 [(2, 2), (3, 1), (503, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6133 5 [(2, 2), (3, 1), (7, 1), (73, 1)] .leaf .leaf)))
                  (.node 6299 2 [(2, 1), (47, 1), (67, 1)]
                    (.node 6263 5 [(2, 1), (31, 1), (101, 1)]
                      (.node 6247 5 [(2, 1), (3, 2), (347, 1)]
                        (.node 6203 2 [(2, 1), (7, 1), (443, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6277 2 [(2, 2), (3, 1), (523, 1)]
                        (.node 6269 2 [(2, 2), (1567, 1)] .leaf .leaf)
                        .leaf))
                    (.node 6367 3 [(2, 1), (3, 1), (1061, 1)]
                      (.node 6361 19 [(2, 3), (3, 1), (5, 1), (53, 1)]
                        (.node 6337 10 [(2, 6), (3, 2), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6451 3 [(2, 1), (3, 1), (5, 2), (43, 1)] .leaf .leaf)))))))
          (.node 9463 3 [(2, 1), (3, 1), (19, 1), (83, 1)]
            (.node 7649 3 [(2, 5), (239, 1)]
              (.node 7027 2 [(2, 1), (3, 1), (1171, 1)]
                (.node 6737 3 [(2, 4), (421, 1)]
                  (.node 6637 2 [(2, 2), (3, 1), (7, 1), (79, 1)]
                    (.node 6553 10 [(2, 3), (3, 2), (7, 1), (13, 1)]
                      (.node 6551 17 [(2, 1), (5, 2), (131, 1)]
                        (.node 6529 7 [(2, 7), (3, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6619 2 [(2, 1), (3, 1), (1103, 1)]
                        (.node 6599 13 [(2, 1), (3299, 1)] .leaf .leaf)
                        .leaf))
                    (.node 6691 2 [(2, 1), (3, 1), (5, 1), (223, 1)]
                      (.node 6689 3 [(2, 5), (11, 1), (19, 1)]
                        (.node 6679 7 [(2, 1), (3, 2), (7, 1), (53, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6709 2 [(2, 2), (3, 1), (13, 1), (43, 1)]
                        (.node 6703 5 [(2, 1), (3, 1), (1117, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 6883 2 [(2, 1), (3, 1), (31, 1), (37, 1)]
                    (.node 6827 2 [(2, 1), (3413, 1)]
                      (.node 6803 2 [(2, 1), (19, 1), (179, 1)]
                        (.node 6779 2 [(2, 1), (3389, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6869 2 [(2, 2), (17, 1), (101, 1)]
                        (.node 6863 5 [(2, 1), (47, 1), (73, 1)] .leaf .leaf)
                        .leaf))
                    (.node 7001 3 [(2, 3), (5, 3), (7, 1)]
                      (.node 6949 2 [(2, 2), (3, 2), (193, 1)]
                        (.node 6947 2 [(2, 1), (23, 1), (151, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7013 2 [(2, 2), (1753, 1)] .leaf .leaf))))
                (.node 7297 5 [(2, 7), (3, 1), (19, 1)]
                  (.node 7127 5 [(2, 1), (7, 1), (509, 1)]
                    (.node 7103 5 [(2, 1), (53, 1), (67, 1)]
                      (.node 7079 7 [(2, 1), (3539, 1)]
                        (.node 7043 2 [(2, 1), (7, 1), (503, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7121 3 [(2, 4), (5, 1), (89, 1)]
                        (.node 7109 2 [(2, 2), (1777, 1)] .leaf .leaf)
                        .leaf))
                    (.node 7237 2 [(2, 2), (3, 3), (67, 1)]
                      (.node 7159 3 [(2, 1), (3, 1), (1193, 1)]
                        (.node 7151 7 [(2, 1), (5, 2), (11, 1), (13, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7243 2 [(2, 1), (3, 1), (17, 1), (71, 1)] .leaf .leaf)))
                  (.node 7417 5 [(2, 3), (3, 2), (103, 1)]
                    (.node 7331 2 [(2, 1), (5, 1), (733, 1)]
                      (.node 7321 7 [(2, 3), (3, 1), (5, 1), (61, 1)]
                        (.node 7307 2 [(2, 1), (13, 1), (281, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7393 5 [(2, 5), (3, 1), (7, 1), (11, 1)]
                        (.node 7349 2 [(2, 2), (11, 1), (167, 1)] .leaf .leaf)
                        .leaf))
                    (.node 7541 2 [(2, 2), (5, 1), (13, 1), (29, 1)]
                      (.node 7487 5 [(2, 1), (19, 1), (197, 1)]
                        (.node 7451 2 [(2, 1), (5, 2), (149, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7559 13 [(2, 1), (3779, 1)] .leaf .leaf)))))
              (.node 8501 7 [(2, 2), (5, 3), (17, 1)]
                (.node 8093 2 [(2, 2), (7, 1), (17, 2)]
                  (.node 7883 2 [(2, 1), (7, 1), (563, 1)]
                    (.node 7753 10 [(2, 3), (3, 1), (17, 1), (19, 1)]
                      (.node 7723 3 [(2, 1), (3, 3), (11, 1), (13, 1)]
                        (.node 7673 3 [(2, 3), (7, 1), (137, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7823 5 [(2, 1), (3911, 1)]
                        (.node 7789 2 [(2, 2), (3, 1), (11, 1), (59, 1)] .leaf .leaf)
                        .leaf))
                    (.node 7951 6 [(2, 1), (3, 1), (5, 2), (53, 1)]
                      (.node 7949 2 [(2, 2), (1987, 1)]
                        (.node 7901 2 [(2, 2), (5, 2), (79, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8081 3 [(2, 4), (5, 1), (101, 1)] .leaf .leaf)))
                  (.node 8221 2 [(2, 2), (3, 1), (5, 1), (137, 1)]
                    (.node 8117 2 [(2, 2), (2029, 1)]
                      (.node 8111 11 [(2, 1), (5, 1), (811, 1)]
                        (.node 8101 6 [(2, 2), (3, 4), (5, 2)] .leaf .leaf)
                        .leaf)
                      (.node 8219 2 [(2, 1), (7, 1), (587, 1)]
                        (.node 8191 17 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)] .leaf .leaf)
                        .leaf))
                    (.node 8387 2 [(2, 1), (7, 1), (599, 1)]
                      (.node 8317 6 [(2, 2), (3, 3), (7, 1), (11, 1)]
                        (.node 8311 3 [(2, 1), (3, 1), (5, 1), (277, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8443 2 [(2, 1), (3, 2), (7, 1), (67, 1)] .leaf .leaf))))
                (.node 8819 2 [(2, 1), (4409, 1)]
                  (.node 8707 5 [(2, 1), (3, 1), (1451, 1)]
                    (.node 8597 2 [(2, 2), (7, 1), (307, 1)]
                      (.node 8563 2 [(2, 1), (3, 1), (1427, 1)]
                        (.node 8539 2 [(2, 1), (3, 1), (1423, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8681 15 [(2, 3), (5, 1), (7, 1), (31, 1)]
                        (.node 8641 17 [(2, 6), (3, 3), (5, 1)] .leaf .leaf)
                        .leaf))
                    (.node 8731 2 [(2, 1), (3, 2), (5, 1), (97, 1)]
                      (.node 8719 3 [(2, 1), (3, 1), (1453, 1)]
                        (.node 8713 5 [(2, 3), (3, 2), (11, 2)] .leaf .leaf)
                        .leaf)
                      (.node 8779 11 [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)] .leaf .leaf)))
                  (.node 9151 3 [(2, 1), (3, 1), (5, 2), (61, 1)]
                    (.node 8969 3 [(2, 3), (19, 1), (59, 1)]
                      (.node 8963 2 [(2, 1), (4481, 1)]
                        (.node 8893 5 [(2, 2), (3, 2), (13, 1), (19, 1)] .leaf .leaf)
                        .leaf)
                      (.node 9137 3 [(2, 4), (571, 1)]
                        (.node 8999 7 [(2, 1), (11, 1), (409, 1)] .leaf .leaf)
                        .leaf))
                    (.node 9377 3 [(2, 5), (293, 1)]
                      (.node 9311 7 [(2, 1), (5, 1), (7, 2), (19, 1)]
                        (.node 9277 5 [(2, 2), (3, 1), (773, 1)] .leaf .leaf)
                        .leaf)
                      (.node 9439 22 [(2, 1), (3, 1), (11, 2), (13, 1)] .leaf .leaf))))))
            (.node 11717 2 [(2, 2), (29, 1), (101, 1)]
              (.node 10567 6 [(2, 1), (3, 2), (587, 1)]
                (.node 9929 3 [(2, 3), (17, 1), (73, 1)]
                  (.node 9689 3 [(2, 3), (7, 1), (173, 1)]
                    (.node 9547 2 [(2, 1), (3, 1), (37, 1), (43, 1)]
                      (.node 9511 3 [(2, 1), (3, 1), (5, 1), (317, 1)]
                        (.node 9497 3 [(2, 3), (1187, 1)] .leaf .leaf)
                        .leaf)
                      (.node 9623 5 [(2, 1), (17, 1), (283, 1)]
                        (.node 9601 13 [(2, 7), (3, 1), (5, 2)] .leaf .leaf)
                        .leaf))
                    (.node 9833 3 [(2, 3), (1229, 1)]
                      (.node 9767 5 [(2, 1), (19, 1), (257, 1)]
                        (.node 9719 17 [(2, 1), (43, 1), (113, 1)] .leaf .leaf)
                        .leaf)
                      (.node 9901 2 [(2, 2), (3, 2), (5, 2), (11, 1)]
                        (.node 9871 3 [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 10223 5 [(2, 1), (19, 1), (269, 1)]
                    (.node 10061 3 [(2, 2), (5, 1), (503, 1)]
                      (.node 9949 2 [(2, 2), (3, 1), (829, 1)]
                        (.node 9931 10 [(2, 1), (3, 1), (5, 1), (331, 1)] .leaf .leaf)
                        .leaf)
                      (.node 10169 3 [(2, 3), (31, 1), (41, 1)]
                        (.node 10103 5 [(2, 1), (5051, 1)] .leaf .leaf)
                        .leaf))
                    (.node 10513 7 [(2, 4), (3, 2), (73, 1)]
                      (.node 10457 3 [(2, 3), (1307, 1)]
                        (.node 10357 2 [(2, 2), (3, 1), (863, 1)] .leaf .leaf)
                        .leaf)
                      (.node 10559 23 [(2, 1), (5279, 1)] .leaf .leaf))))
                (.node 11161 7 [(2, 3), (3, 2), (5, 1), (31, 1)]
                  (.node 10657 7 [(2, 5), (3, 2), (37, 1)]
                    (.node 10627 5 [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]
                      (.node 10607 5 [(2, 1), (5303, 1)]
                        (.node 10589 2 [(2, 2), (2647, 1)] .leaf .leaf)
                        .leaf)
                      (.node 10651 7 [(2, 1), (3, 1), (5, 2), (71, 1)]
                        (.node 10639 6 [(2, 1), (3, 3), (197, 1)] .leaf .leaf)
                        .leaf))
                    (.node 11047 3 [(2, 1), (3, 1), (7, 1), (263, 1)]
                      (.node 10937 3 [(2, 3), (1367, 1)]
                        (.node 10889 3 [(2, 3), (1361, 1)] .leaf .leaf)
                        .leaf)
                      (.node 11119 3 [(2, 1), (3, 1), (17, 1), (109, 1)] .leaf .leaf)))
                  (.node 11467 5 [(2, 1), (3, 2), (7, 2), (13, 1)]
                    (.node 11329 7 [(2, 6), (3, 1), (59, 1)]
                      (.node 11279 7 [(2, 1), (5639, 1)]
                        (.node 11177 3 [(2, 3), (11, 1), (127, 1)] .leaf .leaf)
                        .leaf)
                      (.node 11447 5 [(2, 1), (59, 1), (97, 1)]
                        (.node 11411 7 [(2, 1), (5, 1), (7, 1), (163, 1)] .leaf .leaf)
                        .leaf))
                    (.node 11491 3 [(2, 1), (3, 1), (5, 1), (383, 1)]
                      (.node 11483 2 [(2, 1), (5741, 1)]
                        (.node 11471 11 [(2, 1), (5, 1), (31, 1), (37, 1)] .leaf .leaf)
                        .leaf)
                      (.node 11701 6 [(2, 2), (3, 2), (5, 2), (13, 1)] .leaf .leaf)))))
              (.node 12973 14 [(2, 2), (3, 1), (23, 1), (47, 1)]
                (.node 12329 3 [(2, 3), (23, 1), (67, 1)]
                  (.node 11969 3 [(2, 6), (11, 1), (17, 1)]
                    (.node 11783 5 [(2, 1), (43, 1), (137, 1)]
                      (.node 11779 2 [(2, 1), (3, 1), (13, 1), (151, 1)]
                        (.node 11777 3 [(2, 9), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 11953 5 [(2, 4), (3, 2), (83, 1)]
                        (.node 11813 2 [(2, 2), (2953, 1)] .leaf .leaf)
                        .leaf))
                    (.node 12253 2 [(2, 2), (3, 1), (1021, 1)]
                      (.node 12149 2 [(2, 2), (3037, 1)]
                        (.node 12011 2 [(2, 1), (5, 1), (1201, 1)] .leaf .leaf)
                        .leaf)
                      (.node 12289 11 [(2, 12), (3, 1)] .leaf .leaf)))
                  (.node 12739 2 [(2, 1), (3, 1), (11, 1), (193, 1)]
                    (.node 12497 3 [(2, 4), (11, 1), (71, 1)]
                      (.node 12479 23 [(2, 1), (17, 1), (367, 1)]
                        (.node 12377 6 [(2, 3), (7, 1), (13, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 12527 5 [(2, 1), (6263, 1)]
                        (.node 12503 5 [(2, 1), (7, 1), (19, 1), (47, 1)] .leaf .leaf)
                        .leaf))
                    (.node 12953 3 [(2, 3), (1619, 1)]
                      (.node 12823 3 [(2, 1), (3, 1), (2137, 1)]
                        (.node 12757 2 [(2, 2), (3, 1), (1063, 1)] .leaf .leaf)
                        .leaf)
                      (.node 12959 7 [(2, 1), (11, 1), (19, 1), (31, 1)] .leaf .leaf))))
                (.node 13669 6 [(2, 2), (3, 1), (17, 1), (67, 1)]
                  (.node 13313 3 [(2, 10), (13, 1)]
                    (.node 13121 7 [(2, 6), (5, 1), (41, 1)]
                      (.node 13099 3 [(2, 1), (3, 1), (37, 1), (59, 1)]
                        (.node 13049 3 [(2, 3), (7, 1), (233, 1)] .leaf .leaf)
                        .leaf)
                      (.node 13267 3 [(2, 1), (3, 2), (11, 1), (67, 1)]
                        (.node 13229 2 [(2, 2), (3307, 1)] .leaf .leaf)
                        .leaf))
                    (.node 13469 2 [(2, 2), (7, 1), (13, 1), (37, 1)]
                      (.node 13463 5 [(2, 1), (53, 1), (127, 1)]
                        (.node 13367 5 [(2, 1), (41, 1), (163, 1)] .leaf .leaf)
                        .leaf)
                      (.node 13633 5 [(2, 6), (3, 1), (71, 1)] .leaf .leaf)))
                  (.node 14087 5 [(2, 1), (7043, 1)]
                    (.node 14009 3 [(2, 3), (17, 1), (103, 1)]
                      (.node 13921 7 [(2, 5), (3, 1), (5, 1), (29, 1)]
                        (.node 13859 2 [(2, 1), (13, 2), (41, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14057 3 [(2, 3), (7, 1), (251, 1)]
                        (.node 14051 2 [(2, 1), (5, 2), (281, 1)] .leaf .leaf)
                        .leaf))
                    (.node 14159 13 [(2, 1), (7079, 1)]
                      (.node 14153 3 [(2, 3), (29, 1), (61, 1)]
                        (.node 14107 2 [(2, 1), (3, 1), (2351, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14177 3 [(2, 5), (443, 1)] .leaf .leaf)))))))))
      (.node 91591 3 [(2, 1), (3, 1), (5, 1), (43, 1), (71, 1)]
        (.node 37691 6 [(2, 1), (5, 1), (3769, 1)]
          (.node 22079 7 [(2, 1), (7, 1), (19, 1), (83, 1)]
            (.node 17093 2 [(2, 2), (4273, 1)]
              (.node 15319 3 [(2, 1), (3, 2), (23, 1), (37, 1)]
                (.node 14951 19 [(2, 1), (5, 2), (13, 1), (23, 1)]
                  (.node 14437 5 [(2, 2), (3, 2), (401, 1)]
                    (.node 14303 5 [(2, 1), (7151, 1)]
                      (.node 14221 2 [(2, 2), (3, 2), (5, 1), (79, 1)]
                        (.node 14207 5 [(2, 1), (7103, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14411 2 [(2, 1), (5, 1), (11, 1), (131, 1)]
                        (.node 14341 2 [(2, 2), (3, 1), (5, 1), (239, 1)] .leaf .leaf)
                        .leaf))
                    (.node 14713 5 [(2, 3), (3, 1), (613, 1)]
                      (.node 14537 3 [(2, 3), (23, 1), (79, 1)]
                        (.node 14449 22 [(2, 4), (3, 1), (7, 1), (43, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14897 3 [(2, 4), (7, 2), (19, 1)]
                        (.node 14879 7 [(2, 1), (43, 1), (173, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 15161 3 [(2, 3), (5, 1), (379, 1)]
                    (.node 15107 2 [(2, 1), (7, 1), (13, 1), (83, 1)]
                      (.node 15073 5 [(2, 5), (3, 1), (157, 1)]
                        (.node 15053 2 [(2, 2), (53, 1), (71, 1)] .leaf .leaf)
                        .leaf)
                      (.node 15131 2 [(2, 1), (5, 1), (17, 1), (89, 1)]
                        (.node 15121 11 [(2, 4), (3, 3), (5, 1), (7, 1)] .leaf .leaf)
                        .leaf))
                    (.node 15271 11 [(2, 1), (3, 1), (5, 1), (509, 1)]
                      (.node 15217 10 [(2, 4), (3, 1), (317, 1)]
                        (.node 15193 5 [(2, 3), (3, 2), (211, 1)] .leaf .leaf)
                        .leaf)
                      (.node 15299 2 [(2, 1), (7649, 1)] .leaf .leaf))))
                (.node 15973 7 [(2, 2), (3, 1), (11, 3)]
                  (.node 15767 5 [(2, 1), (7883, 1)]
                    (.node 15619 7 [(2, 1), (3, 1), (19, 1), (137, 1)]
                      (.node 15427 2 [(2, 1), (3, 2), (857, 1)]
                        (.node 15401 6 [(2, 3), (5, 2), (7, 1), (11, 1)] .leaf .leaf)
                        .leaf)
                      (.node 15739 2 [(2, 1), (3, 1), (43, 1), (61, 1)]
                        (.node 15727 3 [(2, 1), (3, 1), (2621, 1)] .leaf .leaf)
                        .leaf))
                    (.node 15809 3 [(2, 6), (13, 1), (19, 1)]
                      (.node 15803 2 [(2, 1), (7901, 1)]
                        (.node 15773 2 [(2, 2), (3943, 1)] .leaf .leaf)
                        .leaf)
                      (.node 15823 3 [(2, 1), (3, 3), (293, 1)] .leaf .leaf)))
                  (.node 16631 19 [(2, 1), (5, 1), (1663, 1)]
                    (.node 16477 2 [(2, 2), (3, 1), (1373, 1)]
                      (.node 16223 5 [(2, 1), (8111, 1)]
                        (.node 16183 3 [(2, 1), (3, 2), (29, 1), (31, 1)] .leaf .leaf)
                        .leaf)
                      (.node 16619 2 [(2, 1), (7, 1), (1187, 1)]
                        (.node 16481 6 [(2, 5), (5, 1), (103, 1)] .leaf .leaf)
                        .leaf))
                    (.node 16889 3 [(2, 3), (2111, 1)]
                      (.node 16657 5 [(2, 4), (3, 1), (347, 1)]
                        (.node 16649 3 [(2, 3), (2081, 1)] .leaf .leaf)
                        .leaf)
                      (.node 17029 10 [(2, 2), (3, 2), (11, 1), (43, 1)] .leaf .leaf)))))
              (.node 19457 3 [(2, 10), (19, 1)]
                (.node 18149 2 [(2, 2), (13, 1), (349, 1)]
                  (.node 17539 3 [(2, 1), (3, 1), (37, 1), (79, 1)]
                    (.node 17291 6 [(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]
                      (.node 17191 3 [(2, 1), (3, 2), (5, 1), (191, 1)]
                        (.node 17117 3 [(2, 2), (11, 1), (389, 1)] .leaf .leaf)
                        .leaf)
                      (.node 17467 3 [(2, 1), (3, 1), (41, 1), (71, 1)]
                        (.node 17449 14 [(2, 3), (3, 1), (727, 1)] .leaf .leaf)
                        .leaf))
                    (.node 17863 6 [(2, 1), (3, 1), (13, 1), (229, 1)]
                      (.node 17681 3 [(2, 4), (5, 1), (13, 1), (17, 1)]
                        (.node 17657 3 [(2, 3), (2207, 1)] .leaf .leaf)
                        .leaf)
                      (.node 18121 23 [(2, 3), (3, 1), (5, 1), (151, 1)]
                        (.node 18061 6 [(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 18617 3 [(2, 3), (13, 1), (179, 1)]
                    (.node 18287 5 [(2, 1), (41, 1), (223, 1)]
                      (.node 18251 2 [(2, 1), (5, 3), (73, 1)]
                        (.node 18199 11 [(2, 1), (3, 3), (337, 1)] .leaf .leaf)
                        .leaf)
                      (.node 18503 5 [(2, 1), (11, 1), (29, 2)]
                        (.node 18401 3 [(2, 5), (5, 2), (23, 1)] .leaf .leaf)
                        .leaf))
                    (.node 19333 2 [(2, 2), (3, 3), (179, 1)]
                      (.node 19273 5 [(2, 3), (3, 1), (11, 1), (73, 1)]
                        (.node 19141 2 [(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)] .leaf .leaf)
                        .leaf)
                      (.node 19379 2 [(2, 1), (9689, 1)] .leaf .leaf))))
                (.node 20897 3 [(2, 5), (653, 1)]
                  (.node 20261 2 [(2, 2), (5, 1), (1013, 1)]
                    (.node 19919 7 [(2, 1), (23, 1), (433, 1)]
                      (.node 19603 2 [(2, 1), (3, 4), (11, 2)]
                        (.node 19469 2 [(2, 2), (31, 1), (157, 1)] .leaf .leaf)
                        .leaf)
                      (.node 20231 29 [(2, 1), (5, 1), (7, 1), (17, 2)]
                        (.node 20011 12 [(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)] .leaf .leaf)
                        .leaf))
                    (.node 20857 10 [(2, 3), (3, 1), (11, 1), (79, 1)]
                      (.node 20707 5 [(2, 1), (3, 1), (7, 1), (17, 1), (29, 1)]
                        (.node 20599 3 [(2, 1), (3, 1), (3433, 1)] .leaf .leaf)
                        .leaf)
                      (.node 20873 3 [(2, 3), (2609, 1)] .leaf .leaf)))
                  (.node 21283 11 [(2, 1), (3, 1), (3547, 1)]
                    (.node 21139 2 [(2, 1), (3, 1), (13, 1), (271, 1)]
                      (.node 20963 2 [(2, 1), (47, 1), (223, 1)]
                        (.node 20921 3 [(2, 3), (5, 1), (523, 1)] .leaf .leaf)
                        .leaf)
                      (.node 21221 2 [(2, 2), (5, 1), (1061, 1)]
                        (.node 21211 2 [(2, 1), (3, 1), (5, 1), (7, 1), (101, 1)] .leaf .leaf)
                        .leaf))
                    (.node 21647 5 [(2, 1), (79, 1), (137, 1)]
                      (.node 21487 3 [(2, 1), (3, 1), (3581, 1)]
                        (.node 21433 5 [(2, 3), (3, 1), (19, 1), (47, 1)] .leaf .leaf)
                        .leaf)
                      (.node 21841 11 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)] .leaf .leaf))))))
            (.node 29021 2 [(2, 2), (5, 1), (1451, 1)]
              (.node 24971 2 [(2, 1), (5, 1), (11, 1), (227, 1)]
                (.node 23539 2 [(2, 1), (3, 1), (3923, 1)]
                  (.node 22769 3 [(2, 4), (1423, 1)]
                    (.node 22247 5 [(2, 1), (7, 2), (227, 1)]
                      (.node 22111 6 [(2, 1), (3, 1), (5, 1), (11, 1), (67, 1)]
                        (.node 22109 2 [(2, 2), (5527, 1)] .leaf .leaf)
                        .leaf)
                      (.node 22541 3 [(2, 2), (5, 1), (7, 2), (23, 1)]
                        (.node 22453 5 [(2, 2), (3, 1), (1871, 1)] .leaf .leaf)
                        .leaf))
                    (.node 23173 5 [(2, 2), (3, 1), (1931, 1)]
                      (.node 23117 2 [(2, 2), (5779, 1)]
                        (.node 22943 5 [(2, 1), (11471, 1)] .leaf .leaf)
                        .leaf)
                      (.node 23311 3 [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]
                        (.node 23279 7 [(2, 1), (103, 1), (113, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 23977 5 [(2, 3), (3, 4), (37, 1)]
                    (.node 23627 2 [(2, 1), (11813, 1)]
                      (.node 23609 6 [(2, 3), (13, 1), (227, 1)]
                        (.node 23563 2 [(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 23761 7 [(2, 4), (3, 3), (5, 1), (11, 1)]
                        (.node 23671 3 [(2, 1), (3, 2), (5, 1), (263, 1)] .leaf .leaf)
                        .leaf))
                    (.node 24517 5 [(2, 2), (3, 3), (227, 1)]
                      (.node 24379 2 [(2, 1), (3, 1), (17, 1), (239, 1)]
                        (.node 24169 11 [(2, 3), (3, 1), (19, 1), (53, 1)] .leaf .leaf)
                        .leaf)
                      (.node 24631 3 [(2, 1), (3, 1), (5, 1), (821, 1)] .leaf .leaf))))
                (.node 27067 2 [(2, 1), (3, 1), (13, 1), (347, 1)]
                  (.node 26339 2 [(2, 1), (13, 1), (1013, 1)]
                    (.node 26099 2 [(2, 1), (13049, 1)]
                      (.node 25849 7 [(2, 3), (3, 2), (359, 1)]
                        (.node 25321 19 [(2, 3), (3, 1), (5, 1), (211, 1)] .leaf .leaf)
                        .leaf)
                      (.node 26317 6 [(2, 2), (3, 2), (17, 1), (43, 1)]
                        (.node 26113 7 [(2, 9), (3, 1), (17, 1)] .leaf .leaf)
                        .leaf))
                    (.node 26627 2 [(2, 1), (13313, 1)]
                      (.node 26573 2 [(2, 2), (7, 1), (13, 1), (73, 1)]
                        (.node 26539 2 [(2, 1), (3, 1), (4423, 1)] .leaf .leaf)
                        .leaf)
                      (.node 26641 7 [(2, 4), (3, 2), (5, 1), (37, 1)] .leaf .leaf)))
                  (.node 28109 2 [(2, 2), (7027, 1)]
                    (.node 27791 7 [(2, 1), (5, 1), (7, 1), (397, 1)]
                      (.node 27409 13 [(2, 4), (3, 1), (571, 1)]
                        (.node 27361 7 [(2, 5), (3, 2), (5, 1), (19, 1)] .leaf .leaf)
                        .leaf)
                      (.node 27953 3 [(2, 4), (1747, 1)]
                        (.node 27943 5 [(2, 1), (3, 1), (4657, 1)] .leaf .leaf)
                        .leaf))
                    (.node 28793 3 [(2, 3), (59, 1), (61, 1)]
                      (.node 28751 14 [(2, 1), (5, 4), (23, 1)]
                        (.node 28571 2 [(2, 1), (5, 1), (2857, 1)] .leaf .leaf)
                        .leaf)
                      (.node 28859 2 [(2, 1), (47, 1), (307, 1)] .leaf .leaf)))))
              (.node 31981 6 [(2, 2), (3, 1), (5, 1), (13, 1), (41, 1)]
                (.node 29959 6 [(2, 1), (3, 1), (4993, 1)]
                  (.node 29401 13 [(2, 3), (3, 1), (5, 2), (7, 2)]
                    (.node 29251 2 [(2, 1), (3, 2), (5, 3), (13, 1)]
                      (.node 29191 7 [(2, 1), (3, 1), (5, 1), (7, 1), (139, 1)]
                        (.node 29167 3 [(2, 1), (3, 1), (4861, 1)] .leaf .leaf)
                        .leaf)
                      (.node 29327 5 [(2, 1), (11, 1), (31, 1), (43, 1)]
                        (.node 29287 5 [(2, 1), (3, 2), (1627, 1)] .leaf .leaf)
                        .leaf))
                    (.node 29581 10 [(2, 2), (3, 1), (5, 1), (17, 1), (29, 1)]
                      (.node 29573 2 [(2, 2), (7393, 1)]
                        (.node 29527 3 [(2, 1), (3, 1), (7, 1), (19, 1), (37, 1)] .leaf .leaf)
                        .leaf)
                      (.node 29669 2 [(2, 2), (7417, 1)] .leaf .leaf)))
                  (.node 31513 7 [(2, 3), (3, 1), (13, 1), (101, 1)]
                    (.node 30803 2 [(2, 1), (15401, 1)]
                      (.node 30427 5 [(2, 1), (3, 1), (11, 1), (461, 1)]
                        (.node 30269 3 [(2, 2), (7, 1), (23, 1), (47, 1)] .leaf .leaf)
                        .leaf)
                      (.node 31147 2 [(2, 1), (3, 1), (29, 1), (179, 1)]
                        (.node 30893 2 [(2, 2), (7723, 1)] .leaf .leaf)
                        .leaf))
                    (.node 31769 6 [(2, 3), (11, 1), (19, 2)]
                      (.node 31751 11 [(2, 1), (5, 3), (127, 1)]
                        (.node 31607 5 [(2, 1), (15803, 1)] .leaf .leaf)
                        .leaf)
                      (.node 31817 3 [(2, 3), (41, 1), (97, 1)] .leaf .leaf))))
                (.node 34337 3 [(2, 5), (29, 1), (37, 1)]
                  (.node 33617 3 [(2, 4), (11, 1), (191, 1)]
                    (.node 32377 5 [(2, 3), (3, 1), (19, 1), (71, 1)]
                      (.node 32089 13 [(2, 3), (3, 1), (7, 1), (191, 1)]
                        (.node 32057 3 [(2, 3), (4007, 1)] .leaf .leaf)
                        .leaf)
                      (.node 32633 3 [(2, 3), (4079, 1)]
                        (.node 32381 2 [(2, 2), (5, 1), (1619, 1)] .leaf .leaf)
                        .leaf))
                    (.node 34039 3 [(2, 1), (3, 2), (31, 1), (61, 1)]
                      (.node 33791 7 [(2, 1), (5, 1), (31, 1), (109, 1)]
                        (.node 33773 2 [(2, 2), (8443, 1)] .leaf .leaf)
                        .leaf)
                      (.node 34061 2 [(2, 2), (5, 1), (13, 1), (131, 1)] .leaf .leaf)))
                  (.node 35521 7 [(2, 6), (3, 1), (5, 1), (37, 1)]
                    (.node 34693 6 [(2, 2), (3, 1), (7, 2), (59, 1)]
                      (.node 34673 3 [(2, 4), (11, 1), (197, 1)]
                        (.node 34487 5 [(2, 1), (43, 1), (401, 1)] .leaf .leaf)
                        .leaf)
                      (.node 35363 2 [(2, 1), (17681, 1)]
                        (.node 35317 5 [(2, 2), (3, 4), (109, 1)] .leaf .leaf)
                        .leaf))
                    (.node 36767 5 [(2, 1), (31, 1), (593, 1)]
                      (.node 36643 3 [(2, 1), (3, 1), (31, 1), (197, 1)]
                        (.node 36457 5 [(2, 3), (3, 1), (7, 2), (31, 1)] .leaf .leaf)
                        .leaf)
                      (.node 37171 3 [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1)] .leaf .leaf)))))))
          (.node 59497 15 [(2, 3), (3, 1), (37, 1), (67, 1)]
            (.node 48539 2 [(2, 1), (7, 1), (3467, 1)]
              (.node 41131 10 [(2, 1), (3, 2), (5, 1), (457, 1)]
                (.node 39041 3 [(2, 7), (5, 1), (61, 1)]
                  (.node 38039 7 [(2, 1), (7, 1), (11, 1), (13, 1), (19, 1)]
                    (.node 37987 5 [(2, 1), (3, 1), (13, 1), (487, 1)]
                      (.node 37967 5 [(2, 1), (41, 1), (463, 1)]
                        (.node 37853 2 [(2, 2), (9463, 1)] .leaf .leaf)
                        .leaf)
                      (.node 37993 10 [(2, 3), (3, 1), (1583, 1)]
                        (.node 37991 7 [(2, 1), (5, 1), (29, 1), (131, 1)] .leaf .leaf)
                        .leaf))
                    (.node 38707 2 [(2, 1), (3, 1), (6451, 1)]
                      (.node 38317 2 [(2, 2), (3, 1), (31, 1), (103, 1)]
                        (.node 38189 2 [(2, 2), (9547, 1)] .leaf .leaf)
                        .leaf)
                      (.node 38767 5 [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]
                        (.node 38737 5 [(2, 4), (3, 2), (269, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 39703 5 [(2, 1), (3, 1), (13, 1), (509, 1)]
                    (.node 39371 2 [(2, 1), (5, 1), (31, 1), (127, 1)]
                      (.node 39343 3 [(2, 1), (3, 1), (79, 1), (83, 1)]
                        (.node 39181 6 [(2, 2), (3, 1), (5, 1), (653, 1)] .leaf .leaf)
                        .leaf)
                      (.node 39551 7 [(2, 1), (5, 2), (7, 1), (113, 1)]
                        (.node 39443 2 [(2, 1), (13, 1), (37, 1), (41, 1)] .leaf .leaf)
                        .leaf))
                    (.node 40529 3 [(2, 4), (17, 1), (149, 1)]
                      (.node 40429 14 [(2, 2), (3, 2), (1123, 1)]
                        (.node 39839 7 [(2, 1), (19919, 1)] .leaf .leaf)
                        .leaf)
                      (.node 41051 2 [(2, 1), (5, 2), (821, 1)] .leaf .leaf))))
                (.node 44449 13 [(2, 5), (3, 1), (463, 1)]
                  (.node 43441 11 [(2, 4), (3, 1), (5, 1), (181, 1)]
                    (.node 42793 5 [(2, 3), (3, 1), (1783, 1)]
                      (.node 41843 2 [(2, 1), (20921, 1)]
                        (.node 41179 3 [(2, 1), (3, 1), (6863, 1)] .leaf .leaf)
                        .leaf)
                      (.node 43399 13 [(2, 1), (3, 2), (2411, 1)]
                        (.node 42923 2 [(2, 1), (11, 1), (1951, 1)] .leaf .leaf)
                        .leaf))
                    (.node 43987 2 [(2, 1), (3, 1), (7331, 1)]
                      (.node 43793 3 [(2, 4), (7, 1), (17, 1), (23, 1)]
                        (.node 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)] .leaf .leaf)
                        .leaf)
                      (.node 44029 6 [(2, 2), (3, 2), (1223, 1)] .leaf .leaf)))
                  (.node 45697 10 [(2, 7), (3, 1), (7, 1), (17, 1)]
                    (.node 44983 3 [(2, 1), (3, 3), (7, 2), (17, 1)]
                      (.node 44953 5 [(2, 3), (3, 1), (1873, 1)]
                        (.node 44909 2 [(2, 2), (103, 1), (109, 1)] .leaf .leaf)
                        .leaf)
                      (.node 45317 2 [(2, 2), (11329, 1)]
                        (.node 45263 5 [(2, 1), (7, 1), (53, 1), (61, 1)] .leaf .leaf)
                        .leaf))
                    (.node 47111 7 [(2, 1), (5, 1), (7, 1), (673, 1)]
                      (.node 46889 3 [(2, 3), (5861, 1)]
                        (.node 45887 5 [(2, 1), (22943, 1)] .leaf .leaf)
                        .leaf)
                      (.node 48221 2 [(2, 2), (5, 1), (2411, 1)] .leaf .leaf)))))
              (.node 52673 3 [(2, 6), (823, 1)]
                (.node 50993 3 [(2, 4), (3187, 1)]
                  (.node 49481 3 [(2, 3), (5, 1), (1237, 1)]
                    (.node 49297 5 [(2, 4), (3, 1), (13, 1), (79, 1)]
                      (.node 48817 5 [(2, 4), (3, 3), (113, 1)]
                        (.node 48787 2 [(2, 1), (3, 1), (47, 1), (173, 1)] .leaf .leaf)
                        .leaf)
                      (.node 49477 11 [(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]
                        (.node 49391 11 [(2, 1), (5, 1), (11, 1), (449, 1)] .leaf .leaf)
                        .leaf))
                    (.node 50033 5 [(2, 4), (53, 1), (59, 1)]
                      (.node 49613 2 [(2, 2), (79, 1), (157, 1)]
                        (.node 49547 2 [(2, 1), (7, 1), (3539, 1)] .leaf .leaf)
                        .leaf)
                      (.node 50857 19 [(2, 3), (3, 1), (13, 1), (163, 1)] .leaf .leaf)))
                  (.node 51871 7 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1)]
                    (.node 51481 17 [(2, 3), (3, 2), (5, 1), (11, 1), (13, 1)]
                      (.node 51341 2 [(2, 2), (5, 1), (17, 1), (151, 1)]
                        (.node 51151 3 [(2, 1), (3, 1), (5, 2), (11, 1), (31, 1)] .leaf .leaf)
                        .leaf)
                      (.node 51517 6 [(2, 2), (3, 5), (53, 1)]
                        (.node 51503 5 [(2, 1), (11, 1), (2341, 1)] .leaf .leaf)
                        .leaf))
                    (.node 52121 3 [(2, 3), (5, 1), (1303, 1)]
                      (.node 52051 2 [(2, 1), (3, 1), (5, 2), (347, 1)]
                        (.node 51893 2 [(2, 2), (12973, 1)] .leaf .leaf)
                        .leaf)
                      (.node 52249 13 [(2, 3), (3, 1), (7, 1), (311, 1)] .leaf .leaf))))
                (.node 55633 5 [(2, 4), (3, 1), (19, 1), (61, 1)]
                  (.node 54001 11 [(2, 4), (3, 3), (5, 3)]
                    (.node 53549 2 [(2, 2), (11, 1), (1217, 1)]
                      (.node 53299 2 [(2, 1), (3, 4), (7, 1), (47, 1)]
                        (.node 52999 3 [(2, 1), (3, 1), (11, 2), (73, 1)] .leaf .leaf)
                        .leaf)
                      (.node 53639 11 [(2, 1), (13, 1), (2063, 1)]
                        (.node 53593 5 [(2, 3), (3, 1), (7, 1), (11, 1), (29, 1)] .leaf .leaf)
                        .leaf))
                    (.node 54631 6 [(2, 1), (3, 2), (5, 1), (607, 1)]
                      (.node 54319 3 [(2, 1), (3, 1), (11, 1), (823, 1)]
                        (.node 54217 5 [(2, 3), (3, 3), (251, 1)] .leaf .leaf)
                        .leaf)
                      (.node 55457 3 [(2, 5), (1733, 1)] .leaf .leaf)))
                  (.node 57719 7 [(2, 1), (28859, 1)]
                    (.node 56377 5 [(2, 3), (3, 5), (29, 1)]
                      (.node 55871 7 [(2, 1), (5, 1), (37, 1), (151, 1)]
                        (.node 55829 2 [(2, 2), (17, 1), (821, 1)] .leaf .leaf)
                        .leaf)
                      (.node 57587 2 [(2, 1), (28793, 1)]
                        (.node 57503 5 [(2, 1), (28751, 1)] .leaf .leaf)
                        .leaf))
                    (.node 59197 2 [(2, 2), (3, 1), (4933, 1)]
                      (.node 58481 6 [(2, 4), (5, 1), (17, 1), (43, 1)]
                        (.node 58043 2 [(2, 1), (29021, 1)] .leaf .leaf)
                        .leaf)
                      (.node 59393 5 [(2, 11), (29, 1)] .leaf .leaf))))))
            (.node 74161 7 [(2, 4), (3, 2), (5, 1), (103, 1)]
              (.node 66373 2 [(2, 2), (3, 1), (5531, 1)]
                (.node 63901 7 [(2, 2), (3, 2), (5, 2), (71, 1)]
                  (.node 62131 2 [(2, 1), (3, 1), (5, 1), (19, 1), (109, 1)]
                    (.node 60889 21 [(2, 3), (3, 1), (43, 1), (59, 1)]
                      (.node 60661 2 [(2, 2), (3, 2), (5, 1), (337, 1)]
                        (.node 59957 2 [(2, 2), (13, 1), (1153, 1)] .leaf .leaf)
                        .leaf)
                      (.node 61813 2 [(2, 2), (3, 2), (17, 1), (101, 1)]
                        (.node 61681 29 [(2, 4), (3, 1), (5, 1), (257, 1)] .leaf .leaf)
                        .leaf))
                    (.node 62869 2 [(2, 2), (3, 1), (13, 2), (31, 1)]
                      (.node 62497 10 [(2, 5), (3, 2), (7, 1), (31, 1)]
                        (.node 62143 3 [(2, 1), (3, 1), (10357, 1)] .leaf .leaf)
                        .leaf)
                      (.node 63691 15 [(2, 1), (3, 1), (5, 1), (11, 1), (193, 1)]
                        (.node 63097 5 [(2, 3), (3, 1), (11, 1), (239, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 65437 6 [(2, 2), (3, 1), (7, 1), (19, 1), (41, 1)]
                    (.node 64439 7 [(2, 1), (11, 1), (29, 1), (101, 1)]
                      (.node 63913 13 [(2, 3), (3, 1), (2663, 1)]
                        (.node 63907 2 [(2, 1), (3, 1), (10651, 1)] .leaf .leaf)
                        .leaf)
                      (.node 65101 2 [(2, 2), (3, 1), (5, 2), (7, 1), (31, 1)]
                        (.node 64609 35 [(2, 5), (3, 1), (673, 1)] .leaf .leaf)
                        .leaf))
                    (.node 65993 3 [(2, 3), (73, 1), (113, 1)]
                      (.node 65899 3 [(2, 1), (3, 2), (7, 1), (523, 1)]
                        (.node 65537 3 [(2, 16)] .leaf .leaf)
                        .leaf)
                      (.node 66037 2 [(2, 2), (3, 1), (5503, 1)] .leaf .leaf))))
                (.node 69431 13 [(2, 1), (5, 1), (53, 1), (131, 1)]
                  (.node 68611 2 [(2, 1), (3, 1), (5, 1), (2287, 1)]
                    (.node 67187 2 [(2, 1), (7, 1), (4799, 1)]
                      (.node 66863 5 [(2, 1), (101, 1), (331, 1)]
                        (.node 66457 5 [(2, 3), (3, 2), (13, 1), (71, 1)] .leaf .leaf)
                        .leaf)
                      (.node 67547 2 [(2, 1), (33773, 1)]
                        (.node 67213 2 [(2, 2), (3, 2), (1867, 1)] .leaf .leaf)
                        .leaf))
                    (.node 68821 14 [(2, 2), (3, 1), (5, 1), (31, 1), (37, 1)]
                      (.node 68777 3 [(2, 3), (8597, 1)]
                        (.node 68771 10 [(2, 1), (5, 1), (13, 1), (23, 2)] .leaf .leaf)
                        .leaf)
                      (.node 68909 2 [(2, 2), (7, 1), (23, 1), (107, 1)] .leaf .leaf)))
                  (.node 71453 2 [(2, 2), (17863, 1)]
                    (.node 70687 5 [(2, 1), (3, 3), (7, 1), (11, 1), (17, 1)]
                      (.node 70663 3 [(2, 1), (3, 1), (11777, 1)]
                        (.node 70271 11 [(2, 1), (5, 1), (7027, 1)] .leaf .leaf)
                        .leaf)
                      (.node 71429 2 [(2, 2), (7, 1), (2551, 1)]
                        (.node 71119 3 [(2, 1), (3, 4), (439, 1)] .leaf .leaf)
                        .leaf))
                    (.node 72271 3 [(2, 1), (3, 2), (5, 1), (11, 1), (73, 1)]
                      (.node 71963 2 [(2, 1), (11, 1), (3271, 1)]
                        (.node 71593 5 [(2, 3), (3, 1), (19, 1), (157, 1)] .leaf .leaf)
                        .leaf)
                      (.node 73471 3 [(2, 1), (3, 1), (5, 1), (31, 1), (79, 1)] .leaf .leaf)))))
              (.node 81331 12 [(2, 1), (3, 1), (5, 1), (2711, 1)]
                (.node 76831 29 [(2, 1), (3, 1), (5, 1), (13, 1), (197, 1)]
                  (.node 75707 2 [(2, 1), (37853, 1)]
                    (.node 74779 2 [(2, 1), (3, 1), (11, 2), (103, 1)]
                      (.node 74713 10 [(2, 3), (3, 1), (11, 1), (283, 1)]
                        (.node 74587 2 [(2, 1), (3, 1), (31, 1), (401, 1)] .leaf .leaf)
                        .leaf)
                      (.node 74959 3 [(2, 1), (3, 1), (13, 1), (31, 2)]
                        (.node 74929 17 [(2, 4), (3, 1), (7, 1), (223, 1)] .leaf .leaf)
                        .leaf))
                    (.node 75983 5 [(2, 1), (37991, 1)]
                      (.node 75979 2 [(2, 1), (3, 4), (7, 1), (67, 1)]
                        (.node 75913 5 [(2, 3), (3, 1), (3163, 1)] .leaf .leaf)
                        .leaf)
                      (.node 76511 7 [(2, 1), (5, 1), (7, 1), (1093, 1)] .leaf .leaf)))
                  (.node 79241 3 [(2, 3), (5, 1), (7, 1), (283, 1)]
                    (.node 78577 5 [(2, 4), (3, 1), (1637, 1)]
                      (.node 78233 3 [(2, 3), (7, 1), (11, 1), (127, 1)]
                        (.node 78059 2 [(2, 1), (31, 1), (1259, 1)] .leaf .leaf)
                        .leaf)
                      (.node 79087 3 [(2, 1), (3, 1), (7, 2), (269, 1)]
                        (.node 78697 5 [(2, 3), (3, 2), (1093, 1)] .leaf .leaf)
                        .leaf))
                    (.node 80929 19 [(2, 5), (3, 2), (281, 1)]
                      (.node 80279 11 [(2, 1), (11, 1), (41, 1), (89, 1)]
                        (.node 79903 3 [(2, 1), (3, 2), (23, 1), (193, 1)] .leaf .leaf)
                        .leaf)
                      (.node 81197 2 [(2, 2), (53, 1), (383, 1)] .leaf .leaf))))
                (.node 86171 7 [(2, 1), (5, 1), (7, 1), (1231, 1)]
                  (.node 83761 11 [(2, 4), (3, 1), (5, 1), (349, 1)]
                    (.node 81943 5 [(2, 1), (3, 1), (7, 1), (1951, 1)]
                      (.node 81937 5 [(2, 4), (3, 2), (569, 1)]
                        (.node 81349 2 [(2, 2), (3, 1), (6779, 1)] .leaf .leaf)
                        .leaf)
                      (.node 82903 3 [(2, 1), (3, 1), (41, 1), (337, 1)]
                        (.node 82031 11 [(2, 1), (5, 1), (13, 1), (631, 1)] .leaf .leaf)
                        .leaf))
                    (.node 85733 2 [(2, 2), (21433, 1)]
                      (.node 85607 5 [(2, 1), (23, 1), (1861, 1)]
                        (.node 84701 2 [(2, 2), (5, 2), (7, 1), (11, 2)] .leaf .leaf)
                        .leaf)
                      (.node 86113 5 [(2, 5), (3, 2), (13, 1), (23, 1)] .leaf .leaf)))
                  (.node 89653 17 [(2, 2), (3, 1), (31, 1), (241, 1)]
                    (.node 86861 2 [(2, 2), (5, 1), (43, 1), (101, 1)]
                      (.node 86743 3 [(2, 1), (3, 2), (61, 1), (79, 1)]
                        (.node 86573 2 [(2, 2), (23, 1), (941, 1)] .leaf .leaf)
                        .leaf)
                      (.node 87743 5 [(2, 1), (19, 1), (2309, 1)]
                        (.node 87211 13 [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)] .leaf .leaf)
                        .leaf))
                    (.node 90841 17 [(2, 3), (3, 1), (5, 1), (757, 1)]
                      (.node 90527 5 [(2, 1), (45263, 1)]
                        (.node 89819 2 [(2, 1), (44909, 1)] .leaf .leaf)
                        .leaf)
                      (.node 91127 5 [(2, 1), (7, 1), (23, 1), (283, 1)] .leaf .leaf))))))))
        (.node 278557 2 [(2, 2), (3, 1), (139, 1), (167, 1)]
          (.node 168643 2 [(2, 1), (3, 5), (347, 1)]
            (.node 123931 3 [(2, 1), (3, 6), (5, 1), (17, 1)]
              (.node 108643 5 [(2, 1), (3, 1), (19, 1), (953, 1)]
                (.node 101839 15 [(2, 1), (3, 1), (11, 1), (1543, 1)]
                  (.node 100801 11 [(2, 6), (3, 2), (5, 2), (7, 1)]
                    (.node 94603 5 [(2, 1), (3, 1), (15767, 1)]
                      (.node 94561 14 [(2, 5), (3, 1), (5, 1), (197, 1)]
                        (.node 92737 5 [(2, 6), (3, 2), (7, 1), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 99133 2 [(2, 2), (3, 1), (11, 1), (751, 1)]
                        (.node 98897 3 [(2, 4), (7, 1), (883, 1)] .leaf .leaf)
                        .leaf))
                    (.node 101161 13 [(2, 3), (3, 2), (5, 1), (281, 1)]
                      (.node 101089 31 [(2, 5), (3, 5), (13, 1)]
                        (.node 100981 7 [(2, 2), (3, 3), (5, 1), (11, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 101653 5 [(2, 2), (3, 1), (43, 1), (197, 1)]
                        (.node 101503 5 [(2, 1), (3, 2), (5639, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 106363 2 [(2, 1), (3, 2), (19, 1), (311, 1)]
                    (.node 104147 2 [(2, 1), (7, 1), (43, 1), (173, 1)]
                      (.node 102611 2 [(2, 1), (5, 1), (31, 1), (331, 1)]
                        (.node 102103 5 [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 106219 7 [(2, 1), (3, 3), (7, 1), (281, 1)]
                        (.node 105943 3 [(2, 1), (3, 1), (17657, 1)] .leaf .leaf)
                        .leaf))
                    (.node 106681 23 [(2, 3), (3, 1), (5, 1), (7, 1), (127, 1)]
                      (.node 106669 19 [(2, 2), (3, 2), (2963, 1)]
                        (.node 106591 3 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (19, 1)] .leaf .leaf)
                        .leaf)
                      (.node 107621 2 [(2, 2), (5, 1), (5381, 1)] .leaf .leaf))))
                (.node 115903 3 [(2, 1), (3, 2), (47, 1), (137, 1)]
                  (.node 110567 5 [(2, 1), (59, 1), (937, 1)]
                    (.node 109097 3 [(2, 3), (13, 1), (1049, 1)]
                      (.node 108943 3 [(2, 1), (3, 1), (67, 1), (271, 1)]
                        (.node 108893 3 [(2, 2), (7, 1), (3889, 1)] .leaf .leaf)
                        .leaf)
                      (.node 110491 2 [(2, 1), (3, 1), (5, 1), (29, 1), (127, 1)]
                        (.node 110251 7 [(2, 1), (3, 2), (5, 3), (7, 2)] .leaf .leaf)
                        .leaf))
                    (.node 114973 6 [(2, 2), (3, 1), (11, 1), (13, 1), (67, 1)]
                      (.node 114281 6 [(2, 3), (5, 1), (2857, 1)]
                        (.node 111773 2 [(2, 2), (27943, 1)] .leaf .leaf)
                        .leaf)
                      (.node 115201 23 [(2, 9), (3, 2), (5, 2)] .leaf .leaf)))
                  (.node 119611 2 [(2, 1), (3, 3), (5, 1), (443, 1)]
                    (.node 117371 7 [(2, 1), (5, 1), (11, 2), (97, 1)]
                      (.node 116329 13 [(2, 3), (3, 1), (37, 1), (131, 1)]
                        (.node 116131 2 [(2, 1), (3, 1), (5, 1), (7, 2), (79, 1)] .leaf .leaf)
                        .leaf)
                      (.node 119237 2 [(2, 2), (13, 1), (2293, 1)]
                        (.node 119173 2 [(2, 2), (3, 1), (9931, 1)] .leaf .leaf)
                        .leaf))
                    (.node 123341 3 [(2, 2), (5, 1), (7, 1), (881, 1)]
                      (.node 122921 3 [(2, 3), (5, 1), (7, 1), (439, 1)]
                        (.node 121369 7 [(2, 3), (3, 1), (13, 1), (389, 1)] .leaf .leaf)
                        .leaf)
                      (.node 123517 2 [(2, 2), (3, 2), (47, 1), (73, 1)] .leaf .leaf)))))
              (.node 147449 3 [(2, 3), (7, 1), (2633, 1)]
                (.node 135607 3 [(2, 1), (3, 1), (97, 1), (233, 1)]
                  (.node 131071 3 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)]
                    (.node 128831 17 [(2, 1), (5, 1), (13, 1), (991, 1)]
                      (.node 127973 2 [(2, 2), (13, 1), (23, 1), (107, 1)]
                        (.node 124679 7 [(2, 1), (17, 1), (19, 1), (193, 1)] .leaf .leaf)
                        .leaf)
                      (.node 130267 5 [(2, 1), (3, 2), (7237, 1)]
                        (.node 129401 3 [(2, 3), (5, 2), (647, 1)] .leaf .leaf)
                        .leaf))
                    (.node 132751 3 [(2, 1), (3, 2), (5, 3), (59, 1)]
                      (.node 131497 5 [(2, 3), (3, 1), (5479, 1)]
                        (.node 131101 17 [(2, 2), (3, 1), (5, 2), (19, 1), (23, 1)] .leaf .leaf)
                        .leaf)
                      (.node 135433 5 [(2, 3), (3, 4), (11, 1), (19, 1)]
                        (.node 135173 2 [(2, 2), (47, 1), (719, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 138763 2 [(2, 1), (3, 2), (13, 1), (593, 1)]
                    (.node 137089 11 [(2, 7), (3, 2), (7, 1), (17, 1)]
                      (.node 136421 3 [(2, 2), (5, 1), (19, 1), (359, 1)]
                        (.node 136417 5 [(2, 5), (3, 1), (7, 2), (29, 1)] .leaf .leaf)
                        .leaf)
                      (.node 138241 7 [(2, 10), (3, 3), (5, 1)]
                        (.node 137737 5 [(2, 3), (3, 2), (1913, 1)] .leaf .leaf)
                        .leaf))
                    (.node 143261 7 [(2, 2), (5, 1), (13, 1), (19, 1), (29, 1)]
                      (.node 142907 2 [(2, 1), (71453, 1)]
                        (.node 141443 2 [(2, 1), (7, 1), (10103, 1)] .leaf .leaf)
                        .leaf)
                      (.node 145193 3 [(2, 3), (18149, 1)] .leaf .leaf))))
                (.node 156679 3 [(2, 1), (3, 1), (26113, 1)]
                  (.node 150287 5 [(2, 1), (163, 1), (461, 1)]
                    (.node 148471 3 [(2, 1), (3, 1), (5, 1), (7, 2), (101, 1)]
                      (.node 147787 3 [(2, 1), (3, 1), (24631, 1)]
                        (.node 147629 2 [(2, 2), (13, 1), (17, 1), (167, 1)] .leaf .leaf)
                        .leaf)
                      (.node 149057 3 [(2, 6), (17, 1), (137, 1)]
                        (.node 148961 3 [(2, 5), (5, 1), (7, 2), (19, 1)] .leaf .leaf)
                        .leaf))
                    (.node 155377 5 [(2, 4), (3, 2), (13, 1), (83, 1)]
                      (.node 153649 7 [(2, 4), (3, 2), (11, 1), (97, 1)]
                        (.node 152041 11 [(2, 3), (3, 1), (5, 1), (7, 1), (181, 1)] .leaf .leaf)
                        .leaf)
                      (.node 155539 2 [(2, 1), (3, 2), (8641, 1)] .leaf .leaf)))
                  (.node 164963 2 [(2, 1), (7, 1), (11783, 1)]
                    (.node 157649 3 [(2, 4), (59, 1), (167, 1)]
                      (.node 156941 2 [(2, 2), (5, 1), (7, 1), (19, 1), (59, 1)]
                        (.node 156841 14 [(2, 3), (3, 1), (5, 1), (1307, 1)] .leaf .leaf)
                        .leaf)
                      (.node 160969 11 [(2, 3), (3, 1), (19, 1), (353, 1)]
                        (.node 159721 17 [(2, 3), (3, 1), (5, 1), (11, 3)] .leaf .leaf)
                        .leaf))
                    (.node 166363 3 [(2, 1), (3, 1), (7, 1), (17, 1), (233, 1)]
                      (.node 165799 7 [(2, 1), (3, 2), (61, 1), (151, 1)]
                        (.node 165313 5 [(2, 6), (3, 2), (7, 1), (41, 1)] .leaf .leaf)
                        .leaf)
                      (.node 166571 2 [(2, 1), (5, 1), (16657, 1)] .leaf .leaf))))))
            (.node 220783 5 [(2, 1), (3, 1), (31, 1), (1187, 1)]
              (.node 195241 11 [(2, 3), (3, 1), (5, 1), (1627, 1)]
                (.node 177679 6 [(2, 1), (3, 2), (9871, 1)]
                  (.node 174763 17 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]
                    (.node 171467 2 [(2, 1), (85733, 1)]
                      (.node 170047 5 [(2, 1), (3, 3), (47, 1), (67, 1)]
                        (.node 169831 7 [(2, 1), (3, 3), (5, 1), (17, 1), (37, 1)] .leaf .leaf)
                        .leaf)
                      (.node 174281 3 [(2, 3), (5, 1), (4357, 1)]
                        (.node 172213 6 [(2, 2), (3, 1), (113, 1), (127, 1)] .leaf .leaf)
                        .leaf))
                    (.node 175949 2 [(2, 2), (43987, 1)]
                      (.node 175673 5 [(2, 3), (7, 1), (3137, 1)]
                        (.node 174877 5 [(2, 2), (3, 1), (13, 1), (19, 1), (59, 1)] .leaf .leaf)
                        .leaf)
                      (.node 176383 3 [(2, 1), (3, 2), (41, 1), (239, 1)]
                        (.node 175963 2 [(2, 1), (3, 1), (29327, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 184711 3 [(2, 1), (3, 1), (5, 1), (47, 1), (131, 1)]
                    (.node 180233 3 [(2, 3), (13, 1), (1733, 1)]
                      (.node 179951 7 [(2, 1), (5, 2), (59, 1), (61, 1)]
                        (.node 178481 3 [(2, 4), (5, 1), (23, 1), (97, 1)] .leaf .leaf)
                        .leaf)
                      (.node 184081 22 [(2, 4), (3, 1), (5, 1), (13, 1), (59, 1)]
                        (.node 181549 6 [(2, 2), (3, 3), (41, 2)] .leaf .leaf)
                        .leaf))
                    (.node 190763 11 [(2, 1), (11, 1), (13, 1), (23, 1), (29, 1)]
                      (.node 190699 2 [(2, 1), (3, 1), (37, 1), (859, 1)]
                        (.node 188519 7 [(2, 1), (11, 2), (19, 1), (41, 1)] .leaf .leaf)
                        .leaf)
                      (.node 192817 5 [(2, 4), (3, 2), (13, 1), (103, 1)] .leaf .leaf))))
                (.node 203429 2 [(2, 2), (50857, 1)]
                  (.node 196687 3 [(2, 1), (3, 2), (7, 2), (223, 1)]
                    (.node 195869 2 [(2, 2), (23, 1), (2129, 1)]
                      (.node 195677 2 [(2, 2), (13, 1), (53, 1), (71, 1)]
                        (.node 195593 3 [(2, 3), (23, 1), (1063, 1)] .leaf .leaf)
                        .leaf)
                      (.node 196271 11 [(2, 1), (5, 1), (19, 1), (1033, 1)]
                        (.node 196181 3 [(2, 2), (5, 1), (17, 1), (577, 1)] .leaf .leaf)
                        .leaf))
                    (.node 201701 2 [(2, 2), (5, 2), (2017, 1)]
                      (.node 200033 3 [(2, 5), (7, 1), (19, 1), (47, 1)]
                        (.node 197773 2 [(2, 2), (3, 1), (16481, 1)] .leaf .leaf)
                        .leaf)
                      (.node 201961 13 [(2, 3), (3, 3), (5, 1), (11, 1), (17, 1)] .leaf .leaf)))
                  (.node 217933 5 [(2, 2), (3, 1), (11, 1), (13, 1), (127, 1)]
                    (.node 217003 3 [(2, 1), (3, 1), (59, 1), (613, 1)]
                      (.node 214499 2 [(2, 1), (23, 1), (4663, 1)]
                        (.node 211657 5 [(2, 3), (3, 1), (8819, 1)] .leaf .leaf)
                        .leaf)
                      (.node 217823 5 [(2, 1), (11, 1), (9901, 1)]
                        (.node 217697 3 [(2, 5), (6803, 1)] .leaf .leaf)
                        .leaf))
                    (.node 219881 3 [(2, 3), (5, 1), (23, 1), (239, 1)]
                      (.node 219647 15 [(2, 1), (7, 1), (29, 1), (541, 1)]
                        (.node 218083 2 [(2, 1), (3, 1), (19, 1), (1913, 1)] .leaf .leaf)
                        .leaf)
                      (.node 220553 3 [(2, 3), (19, 1), (1451, 1)] .leaf .leaf)))))
              (.node 253567 5 [(2, 1), (3, 2), (14087, 1)]
                (.node 235099 2 [(2, 1), (3, 2), (37, 1), (353, 1)]
                  (.node 227453 2 [(2, 2), (101, 1), (563, 1)]
                    (.node 224771 6 [(2, 1), (5, 1), (7, 1), (13, 2), (19, 1)]
                      (.node 223969 13 [(2, 5), (3, 1), (2333, 1)]
                        (.node 221603 2 [(2, 1), (179, 1), (619, 1)] .leaf .leaf)
                        .leaf)
                      (.node 226433 3 [(2, 7), (29, 1), (61, 1)]
                        (.node 225299 2 [(2, 1), (127, 1), (887, 1)] .leaf .leaf)
                        .leaf))
                    (.node 229153 15 [(2, 5), (3, 1), (7, 1), (11, 1), (31, 1)]
                      (.node 228479 11 [(2, 1), (71, 1), (1609, 1)]
                        (.node 227489 3 [(2, 5), (7109, 1)] .leaf .leaf)
                        .leaf)
                      (.node 229693 2 [(2, 2), (3, 1), (19141, 1)] .leaf .leaf)))
                  (.node 243473 3 [(2, 4), (15217, 1)]
                    (.node 239597 3 [(2, 2), (7, 1), (43, 1), (199, 1)]
                      (.node 236659 10 [(2, 1), (3, 1), (39443, 1)]
                        (.node 235241 3 [(2, 3), (5, 1), (5881, 1)] .leaf .leaf)
                        .leaf)
                      (.node 242483 2 [(2, 1), (31, 1), (3911, 1)]
                        (.node 241321 13 [(2, 3), (3, 1), (5, 1), (2011, 1)] .leaf .leaf)
                        .leaf))
                    (.node 252313 5 [(2, 3), (3, 1), (10513, 1)]
                      (.node 251257 7 [(2, 3), (3, 1), (19, 2), (29, 1)]
                        (.node 246241 11 [(2, 5), (3, 4), (5, 1), (19, 1)] .leaf .leaf)
                        .leaf)
                      (.node 253501 2 [(2, 2), (3, 1), (5, 3), (13, 2)] .leaf .leaf))))
                (.node 266701 2 [(2, 2), (3, 1), (5, 2), (7, 1), (127, 1)]
                  (.node 262657 5 [(2, 9), (3, 3), (19, 1)]
                    (.node 258437 2 [(2, 2), (64609, 1)]
                      (.node 257219 2 [(2, 1), (13, 2), (761, 1)]
                        (.node 255869 2 [(2, 2), (47, 1), (1361, 1)] .leaf .leaf)
                        .leaf)
                      (.node 261389 2 [(2, 2), (101, 1), (647, 1)]
                        (.node 258803 2 [(2, 1), (129401, 1)] .leaf .leaf)
                        .leaf))
                    (.node 265381 14 [(2, 2), (3, 1), (5, 1), (4423, 1)]
                      (.node 265273 5 [(2, 3), (3, 1), (7, 1), (1579, 1)]
                        (.node 264331 7 [(2, 1), (3, 3), (5, 1), (11, 1), (89, 1)] .leaf .leaf)
                        .leaf)
                      (.node 266411 10 [(2, 1), (5, 1), (26641, 1)] .leaf .leaf)))
                  (.node 271919 7 [(2, 1), (79, 1), (1721, 1)]
                    (.node 268937 3 [(2, 3), (33617, 1)]
                      (.node 268501 6 [(2, 2), (3, 1), (5, 3), (179, 1)]
                        (.node 266837 2 [(2, 2), (19, 1), (3511, 1)] .leaf .leaf)
                        .leaf)
                      (.node 270841 17 [(2, 3), (3, 1), (5, 1), (37, 1), (61, 1)]
                        (.node 269327 5 [(2, 1), (311, 1), (433, 1)] .leaf .leaf)
                        .leaf))
                    (.node 274177 5 [(2, 8), (3, 2), (7, 1), (17, 1)]
                      (.node 273653 2 [(2, 2), (37, 1), (43, 2)]
                        (.node 272959 3 [(2, 1), (3, 1), (7, 1), (67, 1), (97, 1)] .leaf .leaf)
                        .leaf)
                      (.node 277751 11 [(2, 1), (5, 3), (11, 1), (101, 1)] .leaf .leaf)))))))
          (.node 526429 2 [(2, 2), (3, 2), (7, 1), (2089, 1)]
            (.node 390347 2 [(2, 1), (11, 2), (1613, 1)]
              (.node 348031 3 [(2, 1), (3, 3), (5, 1), (1289, 1)]
                (.node 307451 7 [(2, 1), (5, 2), (11, 1), (13, 1), (43, 1)]
                  (.node 284561 3 [(2, 4), (5, 1), (3557, 1)]
                    (.node 281527 7 [(2, 1), (3, 1), (7, 1), (6703, 1)]
                      (.node 281317 2 [(2, 2), (3, 1), (7, 1), (17, 1), (197, 1)]
                        (.node 279073 10 [(2, 5), (3, 3), (17, 1), (19, 1)] .leaf .leaf)
                        .leaf)
                      (.node 284041 19 [(2, 3), (3, 3), (5, 1), (263, 1)]
                        (.node 281651 6 [(2, 1), (5, 2), (43, 1), (131, 1)] .leaf .leaf)
                        .leaf))
                    (.node 290657 3 [(2, 5), (31, 1), (293, 1)]
                      (.node 288403 3 [(2, 1), (3, 1), (71, 1), (677, 1)]
                        (.node 285101 2 [(2, 2), (5, 2), (2851, 1)] .leaf .leaf)
                        .leaf)
                      (.node 299371 7 [(2, 1), (3, 1), (5, 1), (17, 1), (587, 1)]
                        (.node 292231 11 [(2, 1), (3, 2), (5, 1), (17, 1), (191, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 321679 3 [(2, 1), (3, 3), (7, 1), (23, 1), (37, 1)]
                    (.node 312709 7 [(2, 2), (3, 1), (11, 1), (23, 1), (103, 1)]
                      (.node 309929 3 [(2, 3), (19, 1), (2039, 1)]
                        (.node 308551 6 [(2, 1), (3, 1), (5, 2), (11, 2), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 314953 13 [(2, 3), (3, 1), (11, 1), (1193, 1)]
                        (.node 314747 2 [(2, 1), (241, 1), (653, 1)] .leaf .leaf)
                        .leaf))
                    (.node 344263 6 [(2, 1), (3, 1), (181, 1), (317, 1)]
                      (.node 340801 11 [(2, 6), (3, 1), (5, 2), (71, 1)]
                        (.node 329201 3 [(2, 4), (5, 2), (823, 1)] .leaf .leaf)
                        .leaf)
                      (.node 346399 3 [(2, 1), (3, 1), (13, 1), (4441, 1)] .leaf .leaf))))
                (.node 361843 2 [(2, 1), (3, 1), (13, 1), (4639, 1)]
                  (.node 354689 3 [(2, 7), (17, 1), (163, 1)]
                    (.node 352459 2 [(2, 1), (3, 3), (61, 1), (107, 1)]
                      (.node 350887 5 [(2, 1), (3, 1), (58481, 1)]
                        (.node 348937 5 [(2, 3), (3, 1), (7, 1), (31, 1), (67, 1)] .leaf .leaf)
                        .leaf)
                      (.node 354251 7 [(2, 1), (5, 3), (13, 1), (109, 1)]
                        (.node 353819 2 [(2, 1), (19, 1), (9311, 1)] .leaf .leaf)
                        .leaf))
                    (.node 359753 5 [(2, 3), (193, 1), (233, 1)]
                      (.node 359291 2 [(2, 1), (5, 1), (19, 1), (31, 1), (61, 1)]
                        (.node 355909 2 [(2, 2), (3, 1), (7, 1), (19, 1), (223, 1)] .leaf .leaf)
                        .leaf)
                      (.node 361223 5 [(2, 1), (179, 1), (1009, 1)] .leaf .leaf)))
                  (.node 376889 3 [(2, 3), (47111, 1)]
                    (.node 370451 7 [(2, 1), (5, 2), (31, 1), (239, 1)]
                      (.node 366461 2 [(2, 2), (5, 1), (73, 1), (251, 1)]
                        (.node 362233 5 [(2, 3), (3, 4), (13, 1), (43, 1)] .leaf .leaf)
                        .leaf)
                      (.node 376153 5 [(2, 3), (3, 1), (7, 1), (2239, 1)]
                        (.node 370879 6 [(2, 1), (3, 1), (61813, 1)] .leaf .leaf)
                        .leaf))
                    (.node 383521 11 [(2, 5), (3, 1), (5, 1), (17, 1), (47, 1)]
                      (.node 382021 6 [(2, 2), (3, 1), (5, 1), (6367, 1)]
                        (.node 378167 5 [(2, 1), (23, 1), (8221, 1)] .leaf .leaf)
                        .leaf)
                      (.node 384773 3 [(2, 2), (29, 1), (31, 1), (107, 1)] .leaf .leaf)))))
              (.node 440753 3 [(2, 4), (13, 2), (163, 1)]
                (.node 414721 13 [(2, 10), (3, 4), (5, 1)]
                  (.node 409891 14 [(2, 1), (3, 1), (5, 1), (13, 1), (1051, 1)]
                    (.node 398143 3 [(2, 1), (3, 3), (73, 1), (101, 1)]
                      (.node 397073 3 [(2, 4), (13, 1), (23, 1), (83, 1)]
                        (.node 392363 2 [(2, 1), (196181, 1)] .leaf .leaf)
                        .leaf)
                      (.node 406859 2 [(2, 1), (203429, 1)]
                        (.node 403241 7 [(2, 3), (5, 1), (17, 1), (593, 1)] .leaf .leaf)
                        .leaf))
                    (.node 412627 2 [(2, 1), (3, 1), (68771, 1)]
                      (.node 411743 10 [(2, 1), (29, 1), (31, 1), (229, 1)]
                        (.node 411233 3 [(2, 5), (71, 1), (181, 1)] .leaf .leaf)
                        .leaf)
                      (.node 412987 2 [(2, 1), (3, 1), (7, 1), (9833, 1)] .leaf .leaf)))
                  (.node 426211 3 [(2, 1), (3, 1), (5, 1), (14207, 1)]
                    (.node 419527 5 [(2, 1), (3, 3), (17, 1), (457, 1)]
                      (.node 416399 7 [(2, 1), (17, 1), (37, 1), (331, 1)]
                        (.node 414991 6 [(2, 1), (3, 3), (5, 1), (29, 1), (53, 1)] .leaf .leaf)
                        .leaf)
                      (.node 423991 6 [(2, 1), (3, 2), (5, 1), (7, 1), (673, 1)]
                        (.node 423281 3 [(2, 4), (5, 1), (11, 1), (13, 1), (37, 1)] .leaf .leaf)
                        .leaf))
                    (.node 435647 5 [(2, 1), (217823, 1)]
                      (.node 433627 2 [(2, 1), (3, 1), (72271, 1)]
                        (.node 432589 2 [(2, 2), (3, 1), (13, 1), (47, 1), (59, 1)] .leaf .leaf)
                        .leaf)
                      (.node 436097 3 [(2, 7), (3407, 1)] .leaf .leaf))))
                (.node 486833 3 [(2, 4), (30427, 1)]
                  (.node 462437 2 [(2, 2), (13, 1), (8893, 1)]
                    (.node 447001 17 [(2, 3), (3, 1), (5, 3), (149, 1)]
                      (.node 446473 5 [(2, 3), (3, 4), (13, 1), (53, 1)]
                        (.node 445789 10 [(2, 2), (3, 2), (7, 1), (29, 1), (61, 1)] .leaf .leaf)
                        .leaf)
                      (.node 458377 10 [(2, 3), (3, 1), (71, 1), (269, 1)]
                        (.node 454907 2 [(2, 1), (227453, 1)] .leaf .leaf)
                        .leaf))
                    (.node 473257 5 [(2, 3), (3, 3), (7, 1), (313, 1)]
                      (.node 465317 2 [(2, 2), (116329, 1)]
                        (.node 464311 3 [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (67, 1)] .leaf .leaf)
                        .leaf)
                      (.node 483869 2 [(2, 2), (7, 1), (11, 1), (1571, 1)] .leaf .leaf)))
                  (.node 519787 2 [(2, 1), (3, 2), (67, 1), (431, 1)]
                    (.node 499801 23 [(2, 3), (3, 1), (5, 2), (7, 2), (17, 1)]
                      (.node 490631 7 [(2, 1), (5, 1), (7, 1), (43, 1), (163, 1)]
                        (.node 489977 3 [(2, 3), (73, 1), (839, 1)] .leaf .leaf)
                        .leaf)
                      (.node 510931 2 [(2, 1), (3, 2), (5, 1), (7, 1), (811, 1)]
                        (.node 500177 3 [(2, 4), (43, 1), (727, 1)] .leaf .leaf)
                        .leaf))
                    (.node 524287 3 [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)]
                      (.node 523333 5 [(2, 2), (3, 2), (14537, 1)]
                        (.node 521981 2 [(2, 2), (5, 1), (26099, 1)] .leaf .leaf)
                        .leaf)
                      (.node 525313 5 [(2, 10), (3, 3), (19, 1)] .leaf .leaf))))))
            (.node 702773 2 [(2, 2), (7, 1), (19, 1), (1321, 1)]
              (.node 599479 6 [(2, 1), (3, 1), (11, 1), (31, 1), (293, 1)]
                (.node 567863 5 [(2, 1), (499, 1), (569, 1)]
                  (.node 548221 2 [(2, 2), (3, 1), (5, 1), (9137, 1)]
                    (.node 532823 5 [(2, 1), (266411, 1)]
                      (.node 531623 5 [(2, 1), (7, 1), (13, 1), (23, 1), (127, 1)]
                        (.node 527921 3 [(2, 4), (5, 1), (6599, 1)] .leaf .leaf)
                        .leaf)
                      (.node 540437 2 [(2, 2), (13, 1), (19, 1), (547, 1)]
                        (.node 537919 3 [(2, 1), (3, 1), (89653, 1)] .leaf .leaf)
                        .leaf))
                    (.node 555053 2 [(2, 2), (138763, 1)]
                      (.node 553873 7 [(2, 4), (3, 1), (11, 1), (1049, 1)]
                        (.node 550801 19 [(2, 4), (3, 4), (5, 2), (17, 1)] .leaf .leaf)
                        .leaf)
                      (.node 567067 2 [(2, 1), (3, 1), (29, 1), (3259, 1)]
                        (.node 562301 2 [(2, 2), (5, 2), (5623, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 582971 2 [(2, 1), (5, 1), (97, 1), (601, 1)]
                    (.node 577043 2 [(2, 1), (29, 1), (9949, 1)]
                      (.node 569479 3 [(2, 1), (3, 1), (7, 2), (13, 1), (149, 1)]
                        (.node 568679 11 [(2, 1), (11, 1), (25849, 1)] .leaf .leaf)
                        .leaf)
                      (.node 582689 3 [(2, 5), (131, 1), (139, 1)]
                        (.node 580231 3 [(2, 1), (3, 3), (5, 1), (7, 1), (307, 1)] .leaf .leaf)
                        .leaf))
                    (.node 587897 3 [(2, 3), (43, 1), (1709, 1)]
                      (.node 587123 2 [(2, 1), (43, 1), (6827, 1)]
                        (.node 586367 5 [(2, 1), (11, 2), (2423, 1)] .leaf .leaf)
                        .leaf)
                      (.node 591181 2 [(2, 2), (3, 1), (5, 1), (59, 1), (167, 1)] .leaf .leaf))))
                (.node 640837 6 [(2, 2), (3, 2), (7, 1), (2543, 1)]
                  (.node 617189 2 [(2, 2), (11, 1), (13, 2), (83, 1)]
                    (.node 612671 11 [(2, 1), (5, 1), (197, 1), (311, 1)]
                      (.node 603563 2 [(2, 1), (307, 1), (983, 1)]
                        (.node 602999 11 [(2, 1), (11, 1), (27409, 1)] .leaf .leaf)
                        .leaf)
                      (.node 616387 2 [(2, 1), (3, 1), (17, 1), (6043, 1)]
                        (.node 613813 2 [(2, 2), (3, 1), (51151, 1)] .leaf .leaf)
                        .leaf))
                    (.node 623531 2 [(2, 1), (5, 1), (23, 1), (2711, 1)]
                      (.node 622577 3 [(2, 4), (167, 1), (233, 1)]
                        (.node 617401 13 [(2, 3), (3, 2), (5, 2), (7, 3)] .leaf .leaf)
                        .leaf)
                      (.node 635021 2 [(2, 2), (5, 1), (31751, 1)] .leaf .leaf)))
                  (.node 664441 23 [(2, 3), (3, 1), (5, 1), (7, 2), (113, 1)]
                    (.node 650833 5 [(2, 4), (3, 1), (7, 1), (13, 1), (149, 1)]
                      (.node 650099 2 [(2, 1), (53, 1), (6133, 1)]
                        (.node 649657 5 [(2, 3), (3, 2), (7, 1), (1289, 1)] .leaf .leaf)
                        .leaf)
                      (.node 660071 11 [(2, 1), (5, 1), (149, 1), (443, 1)]
                        (.node 654931 7 [(2, 1), (3, 2), (5, 1), (19, 1), (383, 1)] .leaf .leaf)
                        .leaf))
                    (.node 684857 3 [(2, 3), (85607, 1)]
                      (.node 674273 3 [(2, 5), (19, 1), (1109, 1)]
                        (.node 672127 5 [(2, 1), (3, 1), (7, 1), (13, 1), (1231, 1)] .leaf .leaf)
                        .leaf)
                      (.node 699053 2 [(2, 2), (174763, 1)] .leaf .leaf)))))
              (.node 805327 3 [(2, 1), (3, 1), (79, 1), (1699, 1)]
                (.node 749423 5 [(2, 1), (97, 1), (3863, 1)]
                  (.node 732923 2 [(2, 1), (366461, 1)]
                    (.node 724153 5 [(2, 3), (3, 1), (11, 1), (13, 1), (211, 1)]
                      (.node 707983 3 [(2, 1), (3, 1), (11, 1), (17, 1), (631, 1)]
                        (.node 704161 19 [(2, 5), (3, 3), (5, 1), (163, 1)] .leaf .leaf)
                        .leaf)
                      (.node 730753 5 [(2, 7), (3, 1), (11, 1), (173, 1)]
                        (.node 727183 3 [(2, 1), (3, 2), (71, 1), (569, 1)] .leaf .leaf)
                        .leaf))
                    (.node 747619 17 [(2, 1), (3, 1), (53, 1), (2351, 1)]
                      (.node 747529 14 [(2, 3), (3, 1), (31147, 1)]
                        (.node 740359 3 [(2, 1), (3, 2), (41131, 1)] .leaf .leaf)
                        .leaf)
                      (.node 748819 3 [(2, 1), (3, 3), (7, 2), (283, 1)] .leaf .leaf)))
                  (.node 790333 2 [(2, 2), (3, 1), (67, 1), (983, 1)]
                    (.node 772843 2 [(2, 1), (3, 1), (7, 1), (18401, 1)]
                      (.node 769259 2 [(2, 1), (7, 1), (23, 1), (2389, 1)]
                        (.node 765577 5 [(2, 3), (3, 2), (7, 3), (31, 1)] .leaf .leaf)
                        .leaf)
                      (.node 779899 3 [(2, 1), (3, 1), (7, 1), (31, 1), (599, 1)]
                        (.node 776749 2 [(2, 2), (3, 1), (7, 2), (1321, 1)] .leaf .leaf)
                        .leaf))
                    (.node 803921 3 [(2, 4), (5, 1), (13, 1), (773, 1)]
                      (.node 799573 5 [(2, 2), (3, 1), (23, 1), (2897, 1)]
                        (.node 797021 2 [(2, 2), (5, 1), (7, 1), (5693, 1)] .leaf .leaf)
                        .leaf)
                      (.node 804259 2 [(2, 1), (3, 2), (7, 1), (13, 1), (491, 1)] .leaf .leaf))))
                (.node 859259 2 [(2, 1), (31, 1), (13859, 1)]
                  (.node 842887 3 [(2, 1), (3, 4), (11, 2), (43, 1)]
                    (.node 815251 2 [(2, 1), (3, 1), (5, 3), (1087, 1)]
                      (.node 811039 3 [(2, 1), (3, 1), (135173, 1)]
                        (.node 806483 2 [(2, 1), (403241, 1)] .leaf .leaf)
                        .leaf)
                      (.node 838631 31 [(2, 1), (5, 1), (13, 1), (6451, 1)]
                        (.node 826541 2 [(2, 2), (5, 1), (11, 1), (13, 1), (17, 2)] .leaf .leaf)
                        .leaf))
                    (.node 856549 6 [(2, 2), (3, 3), (7, 1), (11, 1), (103, 1)]
                      (.node 855857 3 [(2, 4), (149, 1), (359, 1)]
                        (.node 846563 2 [(2, 1), (423281, 1)] .leaf .leaf)
                        .leaf)
                      (.node 858001 17 [(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)] .leaf .leaf)))
                  (.node 889901 2 [(2, 2), (5, 2), (11, 1), (809, 1)]
                    (.node 882703 3 [(2, 1), (3, 2), (19, 1), (29, 1), (89, 1)]
                      (.node 870031 6 [(2, 1), (3, 2), (5, 1), (7, 1), (1381, 1)]
                        (.node 860969 3 [(2, 3), (107621, 1)] .leaf .leaf)
                        .leaf)
                      (.node 889039 3 [(2, 1), (3, 2), (49391, 1)]
                        (.node 887191 3 [(2, 1), (3, 1), (5, 1), (29573, 1)] .leaf .leaf)
                        .leaf))
                    (.node 949111 6 [(2, 1), (3, 1), (5, 1), (17, 1), (1861, 1)]
                      (.node 940019 2 [(2, 1), (89, 1), (5281, 1)]
                        (.node 931921 47 [(2, 4), (3, 1), (5, 1), (11, 1), (353, 1)] .leaf .leaf)
                        .leaf)
                      (.node 983431 14 [(2, 1), (3, 2), (5, 1), (7, 2), (223, 1)] .leaf .leaf))))))))))
    (.node 62228099977 5 [(2, 3), (3, 1), (7, 4), (41, 1), (26339, 1)]
      (.node 69233797 5 [(2, 2), (3, 2), (19, 1), (127, 1), (797, 1)]
        (.node 6546961 13 [(2, 4), (3, 3), (5, 1), (7, 1), (433, 1)]
          (.node 2220971 6 [(2, 1), (5, 1), (41, 1), (5417, 1)]
            (.node 1466449 7 [(2, 4), (3, 1), (137, 1), (223, 1)]
              (.node 1238789 2 [(2, 2), (61, 1), (5077, 1)]
                (.node 1146511 3 [(2, 1), (3, 2), (5, 1), (12739, 1)]
                  (.node 1058389 2 [(2, 2), (3, 1), (89, 1), (991, 1)]
                    (.node 1042333 5 [(2, 2), (3, 1), (86861, 1)]
                      (.node 1032839 11 [(2, 1), (23, 1), (22453, 1)]
                        (.node 1020797 2 [(2, 2), (7, 1), (36457, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1054267 2 [(2, 1), (3, 1), (29, 1), (73, 1), (83, 1)]
                        (.node 1050151 7 [(2, 1), (3, 1), (5, 2), (7001, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1084219 2 [(2, 1), (3, 1), (137, 1), (1319, 1)]
                      (.node 1071379 2 [(2, 1), (3, 2), (7, 1), (11, 1), (773, 1)]
                        (.node 1060513 5 [(2, 5), (3, 1), (11047, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1124603 2 [(2, 1), (562301, 1)]
                        (.node 1121297 3 [(2, 4), (11, 1), (23, 1), (277, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 1205951 13 [(2, 1), (5, 2), (89, 1), (271, 1)]
                    (.node 1164193 5 [(2, 5), (3, 1), (67, 1), (181, 1)]
                      (.node 1153613 2 [(2, 2), (288403, 1)]
                        (.node 1147621 6 [(2, 2), (3, 1), (5, 1), (31, 1), (617, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1197187 2 [(2, 1), (3, 1), (61, 1), (3271, 1)]
                        (.node 1174247 5 [(2, 1), (587123, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1217423 5 [(2, 1), (127, 1), (4793, 1)]
                      (.node 1212847 5 [(2, 1), (3, 1), (19, 1), (10639, 1)]
                        (.node 1210483 5 [(2, 1), (3, 2), (7, 1), (13, 1), (739, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1238761 11 [(2, 3), (3, 3), (5, 1), (31, 1), (37, 1)] .leaf .leaf))))
                (.node 1346341 2 [(2, 2), (3, 1), (5, 1), (19, 1), (1181, 1)]
                  (.node 1289557 6 [(2, 2), (3, 2), (113, 1), (317, 1)]
                    (.node 1247063 5 [(2, 1), (623531, 1)]
                      (.node 1242221 2 [(2, 2), (5, 1), (7, 1), (19, 1), (467, 1)]
                        (.node 1239551 11 [(2, 1), (5, 2), (13, 1), (1907, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1287691 14 [(2, 1), (3, 1), (5, 1), (42923, 1)]
                        (.node 1280789 2 [(2, 2), (97, 1), (3301, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1326449 3 [(2, 4), (82903, 1)]
                      (.node 1310329 7 [(2, 3), (3, 2), (18199, 1)]
                        (.node 1301297 3 [(2, 4), (81331, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1329619 2 [(2, 1), (3, 1), (221603, 1)] .leaf .leaf)))
                  (.node 1423637 2 [(2, 2), (355909, 1)]
                    (.node 1394711 26 [(2, 1), (5, 1), (211, 1), (661, 1)]
                      (.node 1362421 10 [(2, 2), (3, 4), (5, 1), (29, 2)]
                        (.node 1348547 2 [(2, 1), (674273, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1418077 7 [(2, 2), (3, 2), (11, 1), (3581, 1)]
                        (.node 1406443 19 [(2, 1), (3, 1), (29, 1), (59, 1), (137, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1464901 6 [(2, 2), (3, 1), (5, 2), (19, 1), (257, 1)]
                      (.node 1441883 2 [(2, 1), (13, 1), (55457, 1)]
                        (.node 1437967 5 [(2, 1), (3, 3), (31, 1), (859, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1465847 5 [(2, 1), (732923, 1)] .leaf .leaf)))))
              (.node 1681973 2 [(2, 2), (59, 1), (7127, 1)]
                (.node 1564921 13 [(2, 3), (3, 5), (5, 1), (7, 1), (23, 1)]
                  (.node 1514063 10 [(2, 1), (11, 1), (68821, 1)]
                    (.node 1493537 3 [(2, 5), (11, 1), (4243, 1)]
                      (.node 1481951 7 [(2, 1), (5, 2), (107, 1), (277, 1)]
                        (.node 1468561 7 [(2, 4), (3, 1), (5, 1), (29, 1), (211, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1505447 5 [(2, 1), (19, 1), (173, 1), (229, 1)]
                        (.node 1504073 3 [(2, 3), (229, 1), (821, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1538519 11 [(2, 1), (769259, 1)]
                      (.node 1527703 3 [(2, 1), (3, 1), (11, 1), (79, 1), (293, 1)]
                        (.node 1523849 3 [(2, 3), (67, 1), (2843, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1560007 6 [(2, 1), (3, 3), (7, 1), (4127, 1)]
                        (.node 1547939 2 [(2, 1), (7, 1), (110567, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 1609403 2 [(2, 1), (23, 1), (59, 1), (593, 1)]
                    (.node 1578727 3 [(2, 1), (3, 2), (229, 1), (383, 1)]
                      (.node 1574029 2 [(2, 2), (3, 2), (23, 1), (1901, 1)]
                        (.node 1566953 3 [(2, 3), (195869, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1607791 3 [(2, 1), (3, 1), (5, 1), (53593, 1)]
                        (.node 1581869 2 [(2, 2), (31, 1), (12757, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1676281 7 [(2, 3), (3, 1), (5, 1), (61, 1), (229, 1)]
                      (.node 1668629 2 [(2, 2), (13, 1), (32089, 1)]
                        (.node 1639241 6 [(2, 3), (5, 1), (107, 1), (383, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1681003 11 [(2, 1), (3, 2), (47, 1), (1987, 1)] .leaf .leaf))))
                (.node 1868569 11 [(2, 3), (3, 1), (13, 1), (53, 1), (113, 1)]
                  (.node 1789649 3 [(2, 4), (7, 1), (19, 1), (29, 2)]
                    (.node 1759049 3 [(2, 3), (219881, 1)]
                      (.node 1746139 3 [(2, 1), (3, 1), (17, 2), (19, 1), (53, 1)]
                        (.node 1730357 2 [(2, 2), (432589, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1777483 5 [(2, 1), (3, 2), (7, 1), (14107, 1)]
                        (.node 1766399 13 [(2, 1), (151, 1), (5849, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1806113 3 [(2, 5), (7, 1), (11, 1), (733, 1)]
                      (.node 1805701 2 [(2, 2), (3, 1), (5, 2), (13, 1), (463, 1)]
                        (.node 1803127 3 [(2, 1), (3, 1), (13, 1), (23117, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1848503 5 [(2, 1), (101, 1), (9151, 1)] .leaf .leaf)))
                  (.node 2120227 2 [(2, 1), (3, 1), (97, 1), (3643, 1)]
                    (.node 1896229 2 [(2, 2), (3, 2), (52673, 1)]
                      (.node 1895627 2 [(2, 1), (281, 1), (3373, 1)]
                        (.node 1893029 2 [(2, 2), (473257, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2099863 3 [(2, 1), (3, 2), (43, 1), (2713, 1)]
                        (.node 1973971 2 [(2, 1), (3, 4), (5, 1), (2437, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2185103 5 [(2, 1), (227, 1), (4813, 1)]
                      (.node 2175353 3 [(2, 3), (271919, 1)]
                        (.node 2172761 3 [(2, 3), (5, 1), (54319, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2216897 3 [(2, 6), (11, 1), (47, 1), (67, 1)] .leaf .leaf))))))
            (.node 3635377 13 [(2, 4), (3, 1), (53, 1), (1429, 1)]
              (.node 2827469 2 [(2, 2), (7, 1), (100981, 1)]
                (.node 2489947 3 [(2, 1), (3, 1), (414991, 1)]
                  (.node 2332951 21 [(2, 1), (3, 1), (5, 2), (103, 1), (151, 1)]
                    (.node 2281057 5 [(2, 5), (3, 1), (23761, 1)]
                      (.node 2247541 10 [(2, 2), (3, 1), (5, 1), (47, 1), (797, 1)]
                        (.node 2234417 3 [(2, 4), (359, 1), (389, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2298041 13 [(2, 3), (5, 1), (73, 1), (787, 1)]
                        (.node 2293751 11 [(2, 1), (5, 5), (367, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2369303 5 [(2, 1), (13, 1), (91127, 1)]
                      (.node 2350291 17 [(2, 1), (3, 1), (5, 1), (157, 1), (499, 1)]
                        (.node 2349023 5 [(2, 1), (13, 1), (167, 1), (541, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2489477 3 [(2, 2), (11, 1), (29, 1), (1951, 1)]
                        (.node 2473813 2 [(2, 2), (3, 2), (11, 1), (6247, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 2741779 2 [(2, 1), (3, 2), (13, 1), (11717, 1)]
                    (.node 2678551 3 [(2, 1), (3, 1), (5, 2), (7, 1), (2551, 1)]
                      (.node 2653801 7 [(2, 3), (3, 1), (5, 2), (4423, 1)]
                        (.node 2613883 5 [(2, 1), (3, 1), (435647, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2741009 3 [(2, 4), (163, 1), (1051, 1)]
                        (.node 2716159 3 [(2, 1), (3, 1), (17, 1), (31, 1), (859, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2796203 5 [(2, 1), (23, 1), (89, 1), (683, 1)]
                      (.node 2787601 7 [(2, 4), (3, 1), (5, 2), (23, 1), (101, 1)]
                        (.node 2775067 2 [(2, 1), (3, 1), (7, 2), (9439, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2806537 5 [(2, 3), (3, 1), (337, 1), (347, 1)] .leaf .leaf))))
                (.node 3200413 5 [(2, 2), (3, 1), (266701, 1)]
                  (.node 2991673 7 [(2, 3), (3, 2), (37, 1), (1123, 1)]
                    (.node 2961437 2 [(2, 2), (740359, 1)]
                      (.node 2940521 3 [(2, 3), (5, 1), (11, 1), (41, 1), (163, 1)]
                        (.node 2916841 13 [(2, 3), (3, 1), (5, 1), (109, 1), (223, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2973161 15 [(2, 3), (5, 1), (239, 1), (311, 1)]
                        (.node 2963903 5 [(2, 1), (1481951, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3163739 2 [(2, 1), (1581869, 1)]
                      (.node 3033169 7 [(2, 4), (3, 1), (29, 1), (2179, 1)]
                        (.node 2998279 3 [(2, 1), (3, 2), (166571, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3188767 7 [(2, 1), (3, 1), (7, 1), (23, 1), (3301, 1)] .leaf .leaf)))
                  (.node 3415403 2 [(2, 1), (17, 2), (19, 1), (311, 1)]
                    (.node 3289327 3 [(2, 1), (3, 1), (548221, 1)]
                      (.node 3277721 3 [(2, 3), (5, 1), (81943, 1)]
                        (.node 3242623 3 [(2, 1), (3, 1), (540437, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3393713 3 [(2, 4), (7, 1), (157, 1), (193, 1)]
                        (.node 3393367 3 [(2, 1), (3, 1), (79, 1), (7159, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3612227 2 [(2, 1), (1806113, 1)]
                      (.node 3602561 3 [(2, 7), (5, 1), (13, 1), (433, 1)]
                        (.node 3456749 3 [(2, 2), (31, 1), (61, 1), (457, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3618757 11 [(2, 2), (3, 6), (17, 1), (73, 1)] .leaf .leaf)))))
              (.node 5304641 3 [(2, 6), (5, 1), (11, 2), (137, 1)]
                (.node 4387013 2 [(2, 2), (7, 1), (156679, 1)]
                  (.node 3887047 17 [(2, 1), (3, 2), (23, 1), (41, 1), (229, 1)]
                    (.node 3784103 5 [(2, 1), (7, 1), (89, 1), (3037, 1)]
                      (.node 3762709 2 [(2, 2), (3, 1), (23, 1), (13633, 1)]
                        (.node 3690437 2 [(2, 2), (173, 1), (5333, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3786059 2 [(2, 1), (1893029, 1)]
                        (.node 3785651 7 [(2, 1), (5, 2), (11, 1), (6883, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4327489 7 [(2, 6), (3, 2), (11, 1), (683, 1)]
                      (.node 4285651 2 [(2, 1), (3, 1), (5, 2), (28571, 1)]
                        (.node 4036961 3 [(2, 5), (5, 1), (23, 1), (1097, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4350707 2 [(2, 1), (2175353, 1)] .leaf .leaf)))
                  (.node 4684123 3 [(2, 1), (3, 3), (86743, 1)]
                    (.node 4506937 11 [(2, 3), (3, 1), (7, 1), (139, 1), (193, 1)]
                      (.node 4478777 3 [(2, 3), (37, 1), (15131, 1)]
                        (.node 4468609 7 [(2, 7), (3, 4), (431, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4639133 2 [(2, 2), (101, 1), (11483, 1)]
                        (.node 4531829 2 [(2, 2), (7, 1), (23, 1), (31, 1), (227, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5084171 2 [(2, 1), (5, 1), (7, 1), (13, 1), (37, 1), (151, 1)]
                      (.node 4774559 11 [(2, 1), (31, 1), (53, 1), (1453, 1)]
                        (.node 4744297 5 [(2, 3), (3, 2), (131, 1), (503, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5265961 17 [(2, 3), (3, 1), (5, 1), (7, 1), (6269, 1)] .leaf .leaf))))
                (.node 5688127 3 [(2, 1), (3, 2), (43, 1), (7349, 1)]
                  (.node 5521693 5 [(2, 2), (3, 1), (11, 1), (59, 1), (709, 1)]
                    (.node 5344847 5 [(2, 1), (13, 1), (311, 1), (661, 1)]
                      (.node 5337349 2 [(2, 2), (3, 1), (239, 1), (1861, 1)]
                        (.node 5323147 2 [(2, 1), (3, 1), (887191, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5429251 2 [(2, 1), (3, 2), (5, 3), (19, 1), (127, 1)]
                        (.node 5409427 3 [(2, 1), (3, 1), (11, 2), (7451, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5625773 2 [(2, 2), (1406443, 1)]
                      (.node 5623567 3 [(2, 1), (3, 1), (13, 1), (17, 1), (4241, 1)]
                        (.node 5577023 5 [(2, 1), (11, 1), (253501, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5654939 2 [(2, 1), (2827469, 1)] .leaf .leaf)))
                  (.node 6080131 12 [(2, 1), (3, 3), (5, 1), (7, 1), (3217, 1)]
                    (.node 5794391 7 [(2, 1), (5, 1), (7, 1), (23, 1), (59, 1), (61, 1)]
                      (.node 5749957 2 [(2, 2), (3, 2), (159721, 1)]
                        (.node 5722891 2 [(2, 1), (3, 1), (5, 1), (190763, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6073159 17 [(2, 1), (3, 1), (7, 3), (13, 1), (227, 1)]
                        (.node 6042277 2 [(2, 2), (3, 4), (17, 1), (1097, 1)] .leaf .leaf)
                        .leaf))
                    (.node 6488389 2 [(2, 2), (3, 2), (180233, 1)]
                      (.node 6096383 5 [(2, 1), (179, 1), (17029, 1)]
                        (.node 6088153 5 [(2, 3), (3, 1), (7, 2), (31, 1), (167, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6539497 5 [(2, 3), (3, 1), (19, 1), (14341, 1)] .leaf .leaf)))))))
          (.node 22184593 5 [(2, 4), (3, 1), (17, 1), (31, 1), (877, 1)]
            (.node 13264529 3 [(2, 4), (31, 1), (47, 1), (569, 1)]
              (.node 9071791 7 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (3323, 1)]
                (.node 7623851 6 [(2, 1), (5, 2), (13, 1), (37, 1), (317, 1)]
                  (.node 7327657 19 [(2, 3), (3, 2), (7, 2), (31, 1), (67, 1)]
                    (.node 6939437 2 [(2, 2), (7, 1), (139, 1), (1783, 1)]
                      (.node 6700417 5 [(2, 7), (3, 1), (17449, 1)]
                        (.node 6555443 2 [(2, 1), (3277721, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7097723 2 [(2, 1), (1493, 1), (2377, 1)]
                        (.node 6994333 6 [(2, 2), (3, 2), (37, 1), (59, 1), (89, 1)] .leaf .leaf)
                        .leaf))
                    (.node 7553921 3 [(2, 7), (5, 1), (11, 1), (29, 1), (37, 1)]
                      (.node 7416361 11 [(2, 3), (3, 5), (5, 1), (7, 1), (109, 1)]
                        (.node 7370903 7 [(2, 1), (7, 1), (11, 1), (23, 1), (2081, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7593961 17 [(2, 3), (3, 1), (5, 1), (11, 2), (523, 1)]
                        (.node 7571303 5 [(2, 1), (3785651, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 8583937 7 [(2, 8), (3, 1), (11177, 1)]
                    (.node 7872521 3 [(2, 3), (5, 1), (97, 1), (2029, 1)]
                      (.node 7812551 13 [(2, 1), (5, 2), (37, 1), (41, 1), (103, 1)]
                        (.node 7648337 3 [(2, 4), (19, 1), (139, 1), (181, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8060489 3 [(2, 3), (23, 1), (71, 1), (617, 1)]
                        (.node 7972141 2 [(2, 2), (3, 1), (5, 1), (11, 1), (47, 1), (257, 1)] .leaf .leaf)
                        .leaf))
                    (.node 8950393 15 [(2, 3), (3, 3), (11, 1), (3767, 1)]
                      (.node 8847733 5 [(2, 2), (3, 1), (23, 1), (32057, 1)]
                        (.node 8620289 3 [(2, 8), (151, 1), (223, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8961223 3 [(2, 1), (3, 1), (1493537, 1)] .leaf .leaf))))
                (.node 10884469 2 [(2, 2), (3, 1), (7, 2), (107, 1), (173, 1)]
                  (.node 10113049 13 [(2, 3), (3, 2), (11, 1), (113, 2)]
                    (.node 9266197 2 [(2, 2), (3, 1), (29, 1), (26627, 1)]
                      (.node 9166219 2 [(2, 1), (3, 1), (1527703, 1)]
                        (.node 9106063 5 [(2, 1), (3, 1), (7, 2), (47, 1), (659, 1)] .leaf .leaf)
                        .leaf)
                      (.node 9376643 2 [(2, 1), (11, 1), (426211, 1)]
                        (.node 9341359 3 [(2, 1), (3, 1), (13, 1), (23, 1), (41, 1), (127, 1)] .leaf .leaf)
                        .leaf))
                    (.node 10410377 3 [(2, 3), (1301297, 1)]
                      (.node 10406723 2 [(2, 1), (61, 1), (197, 1), (433, 1)]
                        (.node 10285291 2 [(2, 1), (3, 2), (5, 1), (114281, 1)] .leaf .leaf)
                        .leaf)
                      (.node 10567201 11 [(2, 5), (3, 1), (5, 2), (7, 1), (17, 1), (37, 1)] .leaf .leaf)))
                  (.node 12249233 3 [(2, 4), (765577, 1)]
                    (.node 11331659 2 [(2, 1), (13, 1), (59, 1), (83, 1), (89, 1)]
                      (.node 11101061 7 [(2, 2), (5, 1), (555053, 1)]
                        (.node 10960009 13 [(2, 3), (3, 1), (313, 1), (1459, 1)] .leaf .leaf)
                        .leaf)
                      (.node 12112549 6 [(2, 2), (3, 1), (7, 1), (41, 1), (3517, 1)]
                        (.node 11540861 2 [(2, 2), (5, 1), (577043, 1)] .leaf .leaf)
                        .leaf))
                    (.node 12968821 2 [(2, 2), (3, 2), (5, 1), (109, 1), (661, 1)]
                      (.node 12761663 5 [(2, 1), (17, 2), (22079, 1)]
                        (.node 12684083 2 [(2, 1), (79, 1), (80279, 1)] .leaf .leaf)
                        .leaf)
                      (.node 13063537 5 [(2, 4), (3, 2), (83, 1), (1093, 1)] .leaf .leaf)))))
              (.node 17735177 3 [(2, 3), (2216897, 1)]
                (.node 14780071 3 [(2, 1), (3, 4), (5, 1), (71, 1), (257, 1)]
                  (.node 14038183 3 [(2, 1), (3, 2), (779899, 1)]
                    (.node 13822297 5 [(2, 3), (3, 1), (269, 1), (2141, 1)]
                      (.node 13821503 5 [(2, 1), (61, 1), (193, 1), (587, 1)]
                        (.node 13334701 6 [(2, 2), (3, 1), (5, 2), (44449, 1)] .leaf .leaf)
                        .leaf)
                      (.node 13960201 7 [(2, 3), (3, 1), (5, 2), (53, 1), (439, 1)]
                        (.node 13883549 2 [(2, 2), (7, 1), (109, 1), (4549, 1)] .leaf .leaf)
                        .leaf))
                    (.node 14526353 3 [(2, 4), (31, 1), (29287, 1)]
                      (.node 14523001 7 [(2, 3), (3, 1), (5, 3), (47, 1), (103, 1)]
                        (.node 14216929 7 [(2, 5), (3, 1), (11, 1), (13463, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14608903 3 [(2, 1), (3, 1), (7, 1), (11, 1), (103, 1), (307, 1)] .leaf .leaf)))
                  (.node 16124599 3 [(2, 1), (3, 2), (7, 1), (127973, 1)]
                    (.node 15285323 2 [(2, 1), (13, 1), (587897, 1)]
                      (.node 15152453 11 [(2, 2), (7, 1), (41, 1), (67, 1), (197, 1)]
                        (.node 15058159 7 [(2, 1), (3, 1), (17, 1), (147629, 1)] .leaf .leaf)
                        .leaf)
                      (.node 15790321 19 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)]
                        (.node 15358129 7 [(2, 4), (3, 1), (53, 1), (6037, 1)] .leaf .leaf)
                        .leaf))
                    (.node 16583201 3 [(2, 5), (5, 2), (19, 1), (1091, 1)]
                      (.node 16452031 13 [(2, 1), (3, 1), (5, 1), (7, 1), (157, 1), (499, 1)]
                        (.node 16412467 3 [(2, 1), (3, 1), (7, 1), (19, 1), (131, 1), (157, 1)] .leaf .leaf)
                        .leaf)
                      (.node 17661023 5 [(2, 1), (1171, 1), (7541, 1)] .leaf .leaf))))
                (.node 20394401 3 [(2, 5), (5, 2), (13, 1), (37, 1), (53, 1)]
                  (.node 19259281 13 [(2, 4), (3, 2), (5, 1), (23, 1), (1163, 1)]
                    (.node 18074327 5 [(2, 1), (2417, 1), (3739, 1)]
                      (.node 17875337 3 [(2, 3), (2234417, 1)]
                        (.node 17783419 2 [(2, 1), (3, 1), (2963903, 1)] .leaf .leaf)
                        .leaf)
                      (.node 18837001 19 [(2, 3), (3, 2), (5, 3), (7, 1), (13, 1), (23, 1)]
                        (.node 18142297 5 [(2, 3), (3, 1), (229, 1), (3301, 1)] .leaf .leaf)
                        .leaf))
                    (.node 19628971 2 [(2, 1), (3, 1), (5, 1), (73, 1), (8963, 1)]
                      (.node 19539523 2 [(2, 1), (3, 3), (361843, 1)]
                        (.node 19473427 3 [(2, 1), (3, 3), (7, 1), (51517, 1)] .leaf .leaf)
                        .leaf)
                      (.node 19917467 2 [(2, 1), (73, 1), (136421, 1)] .leaf .leaf)))
                  (.node 21321481 7 [(2, 3), (3, 1), (5, 1), (177679, 1)]
                    (.node 20543143 5 [(2, 1), (3, 1), (19, 1), (31, 1), (5813, 1)]
                      (.node 20492753 3 [(2, 4), (7, 1), (17, 1), (47, 1), (229, 1)]
                        (.node 20407993 5 [(2, 3), (3, 1), (11, 1), (23, 1), (3361, 1)] .leaf .leaf)
                        .leaf)
                      (.node 21292589 2 [(2, 2), (5323147, 1)]
                        (.node 20813447 5 [(2, 1), (10406723, 1)] .leaf .leaf)
                        .leaf))
                    (.node 21976309 6 [(2, 2), (3, 2), (17, 1), (149, 1), (241, 1)]
                      (.node 21671147 2 [(2, 1), (7, 1), (1547939, 1)]
                        (.node 21427369 7 [(2, 3), (3, 1), (251, 1), (3557, 1)] .leaf .leaf)
                        .leaf)
                      (.node 22000409 3 [(2, 3), (241, 1), (11411, 1)] .leaf .leaf))))))
            (.node 35178371 2 [(2, 1), (5, 1), (71, 1), (49547, 1)]
              (.node 28417087 3 [(2, 1), (3, 2), (1578727, 1)]
                (.node 25683803 2 [(2, 1), (223, 1), (57587, 1)]
                  (.node 23650061 3 [(2, 2), (5, 1), (7, 1), (17, 1), (19, 1), (523, 1)]
                    (.node 22366891 3 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (2731, 1)]
                      (.node 22253377 5 [(2, 6), (3, 1), (115903, 1)]
                        (.node 22248301 2 [(2, 2), (3, 1), (5, 2), (74161, 1)] .leaf .leaf)
                        .leaf)
                      (.node 23262667 2 [(2, 1), (3, 1), (7, 1), (553873, 1)]
                        (.node 22795511 7 [(2, 1), (5, 1), (149, 1), (15299, 1)] .leaf .leaf)
                        .leaf))
                    (.node 24169109 2 [(2, 2), (6042277, 1)]
                      (.node 24146761 13 [(2, 3), (3, 1), (5, 1), (11, 2), (1663, 1)]
                        (.node 24024271 3 [(2, 1), (3, 1), (5, 1), (71, 1), (11279, 1)] .leaf .leaf)
                        .leaf)
                      (.node 24352613 2 [(2, 2), (6088153, 1)]
                        (.node 24200861 2 [(2, 2), (5, 1), (17, 2), (53, 1), (79, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 26970941 2 [(2, 2), (5, 1), (1348547, 1)]
                    (.node 26304689 3 [(2, 4), (787, 1), (2089, 1)]
                      (.node 26295457 5 [(2, 5), (3, 1), (11, 1), (37, 1), (673, 1)]
                        (.node 25781083 5 [(2, 1), (3, 1), (37, 1), (116131, 1)] .leaf .leaf)
                        .leaf)
                      (.node 26538011 6 [(2, 1), (5, 1), (2653801, 1)]
                        (.node 26443799 7 [(2, 1), (47, 1), (281317, 1)] .leaf .leaf)
                        .leaf))
                    (.node 27767099 2 [(2, 1), (13883549, 1)]
                      (.node 27644251 2 [(2, 1), (3, 1), (5, 3), (29, 1), (31, 1), (41, 1)]
                        (.node 27315599 11 [(2, 1), (151, 2), (599, 1)] .leaf .leaf)
                        .leaf)
                      (.node 27977333 2 [(2, 2), (6994333, 1)] .leaf .leaf))))
                (.node 31675363 3 [(2, 1), (3, 1), (181, 1), (29167, 1)]
                  (.node 29491321 17 [(2, 3), (3, 1), (5, 1), (53, 1), (4637, 1)]
                    (.node 29061797 2 [(2, 2), (191, 1), (38039, 1)]
                      (.node 29052707 2 [(2, 1), (14526353, 1)]
                        (.node 28634849 3 [(2, 5), (11, 1), (81349, 1)] .leaf .leaf)
                        .leaf)
                      (.node 29247661 14 [(2, 2), (3, 2), (5, 1), (13, 1), (29, 1), (431, 1)]
                        (.node 29121769 11 [(2, 3), (3, 4), (13, 1), (3457, 1)] .leaf .leaf)
                        .leaf))
                    (.node 30532883 5 [(2, 1), (29, 1), (526429, 1)]
                      (.node 30252863 5 [(2, 1), (947, 1), (15973, 1)]
                        (.node 30126827 5 [(2, 1), (23, 1), (654931, 1)] .leaf .leaf)
                        .leaf)
                      (.node 30595577 3 [(2, 3), (11, 2), (31607, 1)] .leaf .leaf)))
                  (.node 33885769 13 [(2, 3), (3, 1), (7, 1), (201701, 1)]
                    (.node 32591093 2 [(2, 2), (23, 1), (354251, 1)]
                      (.node 32456563 3 [(2, 1), (3, 1), (5409427, 1)]
                        (.node 32117863 3 [(2, 1), (3, 1), (7, 1), (17, 1), (44983, 1)] .leaf .leaf)
                        .leaf)
                      (.node 33268033 5 [(2, 6), (3, 2), (7, 1), (37, 1), (223, 1)]
                        (.node 32717621 3 [(2, 2), (5, 1), (13, 1), (19, 1), (37, 1), (179, 1)] .leaf .leaf)
                        .leaf))
                    (.node 34110701 15 [(2, 2), (5, 2), (13, 1), (19, 1), (1381, 1)]
                      (.node 33975937 5 [(2, 7), (3, 4), (29, 1), (113, 1)]
                        (.node 33923633 3 [(2, 4), (2120227, 1)] .leaf .leaf)
                        .leaf)
                      (.node 34270993 5 [(2, 4), (3, 3), (7, 2), (1619, 1)] .leaf .leaf)))))
              (.node 48912491 10 [(2, 1), (5, 1), (11, 1), (23, 1), (19333, 1)]
                (.node 42985993 10 [(2, 3), (3, 1), (7, 1), (255869, 1)]
                  (.node 37064789 2 [(2, 2), (9266197, 1)]
                    (.node 36452047 3 [(2, 1), (3, 1), (17, 1), (43, 1), (8311, 1)]
                      (.node 36358649 3 [(2, 3), (17, 1), (83, 1), (3221, 1)]
                        (.node 36085879 3 [(2, 1), (3, 3), (37, 1), (18061, 1)] .leaf .leaf)
                        .leaf)
                      (.node 37038077 2 [(2, 2), (59, 1), (156941, 1)]
                        (.node 36558773 2 [(2, 2), (17, 1), (43, 1), (12503, 1)] .leaf .leaf)
                        .leaf))
                    (.node 40115077 2 [(2, 2), (3, 1), (307, 1), (10889, 1)]
                      (.node 38381927 5 [(2, 1), (11, 2), (199, 1), (797, 1)]
                        (.node 38369587 3 [(2, 1), (3, 1), (149, 1), (167, 1), (257, 1)] .leaf .leaf)
                        .leaf)
                      (.node 42875177 3 [(2, 3), (41, 1), (67, 1), (1951, 1)] .leaf .leaf)))
                  (.node 45591023 5 [(2, 1), (22795511, 1)]
                    (.node 44272187 7 [(2, 1), (7, 2), (271, 1), (1667, 1)]
                      (.node 43892911 21 [(2, 1), (3, 2), (5, 1), (71, 1), (6869, 1)]
                        (.node 43249589 3 [(2, 2), (31, 1), (41, 1), (47, 1), (181, 1)] .leaf .leaf)
                        .leaf)
                      (.node 45216517 2 [(2, 2), (3, 1), (37, 1), (101839, 1)]
                        (.node 45008489 6 [(2, 3), (7, 1), (41, 1), (19603, 1)] .leaf .leaf)
                        .leaf))
                    (.node 48094147 2 [(2, 1), (3, 2), (107, 1), (24971, 1)]
                      (.node 47889007 3 [(2, 1), (3, 1), (11, 1), (19, 1), (38189, 1)]
                        (.node 47392381 6 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (1297, 1)] .leaf .leaf)
                        .leaf)
                      (.node 48544121 3 [(2, 3), (5, 1), (71, 1), (17093, 1)] .leaf .leaf))))
                (.node 59535601 19 [(2, 4), (3, 1), (5, 2), (49613, 1)]
                  (.node 55515497 3 [(2, 3), (6939437, 1)]
                    (.node 51397399 3 [(2, 1), (3, 2), (13, 1), (219647, 1)]
                      (.node 51339727 3 [(2, 1), (3, 2), (23, 1), (269, 1), (461, 1)]
                        (.node 49203307 2 [(2, 1), (3, 2), (103, 1), (26539, 1)] .leaf .leaf)
                        .leaf)
                      (.node 53970481 7 [(2, 4), (3, 2), (5, 1), (74959, 1)]
                        (.node 53941883 2 [(2, 1), (26970941, 1)] .leaf .leaf)
                        .leaf))
                    (.node 57140821 6 [(2, 2), (3, 2), (5, 1), (11, 1), (28859, 1)]
                      (.node 56409643 3 [(2, 1), (3, 3), (71, 1), (14713, 1)]
                        (.node 55843999 3 [(2, 1), (3, 1), (7, 1), (1329619, 1)] .leaf .leaf)
                        .leaf)
                      (.node 57391363 5 [(2, 1), (3, 3), (7, 1), (19, 1), (61, 1), (131, 1)] .leaf .leaf)))
                  (.node 64095791 7 [(2, 1), (5, 1), (11, 1), (582689, 1)]
                    (.node 60816001 29 [(2, 7), (3, 1), (5, 3), (7, 1), (181, 1)]
                      (.node 60193061 2 [(2, 2), (5, 1), (659, 1), (4567, 1)]
                        (.node 60152023 6 [(2, 1), (3, 2), (7, 1), (79, 1), (6043, 1)] .leaf .leaf)
                        .leaf)
                      (.node 63445607 5 [(2, 1), (7, 1), (4531829, 1)]
                        (.node 62020897 15 [(2, 5), (3, 1), (7, 1), (17, 1), (61, 1), (89, 1)] .leaf .leaf)
                        .leaf))
                    (.node 65802697 5 [(2, 3), (3, 1), (2741779, 1)]
                      (.node 65435243 2 [(2, 1), (32717621, 1)]
                        (.node 64875199 3 [(2, 1), (3, 1), (877, 1), (12329, 1)] .leaf .leaf)
                        .leaf)
                      (.node 67254877 2 [(2, 2), (3, 2), (13, 1), (131, 1), (1097, 1)] .leaf .leaf))))))))
        (.node 1185604711 3 [(2, 1), (3, 1), (5, 1), (179, 1), (220783, 1)]
          (.node 236898703 3 [(2, 1), (3, 3), (4387013, 1)]
            (.node 143498837 3 [(2, 2), (13, 1), (17, 1), (271, 1), (599, 1)]
              (.node 104827273 5 [(2, 3), (3, 1), (11, 1), (397073, 1)]
                (.node 85880051 2 [(2, 1), (5, 2), (823, 1), (2087, 1)]
                  (.node 78226831 6 [(2, 1), (3, 3), (5, 1), (11, 1), (26339, 1)]
                    (.node 71901637 2 [(2, 2), (3, 1), (17, 1), (352459, 1)]
                      (.node 70431197 2 [(2, 2), (11, 3), (13229, 1)]
                        (.node 69581623 5 [(2, 1), (3, 1), (11, 1), (1054267, 1)] .leaf .leaf)
                        .leaf)
                      (.node 77555939 2 [(2, 1), (17, 1), (2281057, 1)]
                        (.node 75829477 5 [(2, 2), (3, 1), (1361, 1), (4643, 1)] .leaf .leaf)
                        .leaf))
                    (.node 78903841 17 [(2, 5), (3, 1), (5, 1), (89, 1), (1847, 1)]
                      (.node 78610603 2 [(2, 1), (3, 1), (7, 2), (47, 1), (5689, 1)]
                        (.node 78563533 2 [(2, 2), (3, 1), (6546961, 1)] .leaf .leaf)
                        .leaf)
                      (.node 85798519 7 [(2, 1), (3, 1), (13, 1), (307, 1), (3583, 1)]
                        (.node 82015873 5 [(2, 7), (3, 1), (137, 1), (1559, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 97609007 5 [(2, 1), (11, 2), (149, 1), (2707, 1)]
                    (.node 93507247 6 [(2, 1), (3, 2), (7, 1), (19, 1), (139, 1), (281, 1)]
                      (.node 88736771 2 [(2, 1), (5, 1), (17, 1), (521981, 1)]
                        (.node 88611629 2 [(2, 2), (7, 1), (59, 1), (53639, 1)] .leaf .leaf)
                        .leaf)
                      (.node 96204299 2 [(2, 1), (991, 1), (48539, 1)]
                        (.node 93630827 2 [(2, 1), (6737, 1), (6949, 1)] .leaf .leaf)
                        .leaf))
                    (.node 103418899 2 [(2, 1), (3, 1), (11, 1), (1566953, 1)]
                      (.node 102794431 12 [(2, 1), (3, 1), (5, 1), (887, 1), (3863, 1)]
                        (.node 97685839 6 [(2, 1), (3, 4), (602999, 1)] .leaf .leaf)
                        .leaf)
                      (.node 104124649 7 [(2, 3), (3, 1), (53, 1), (109, 1), (751, 1)] .leaf .leaf))))
                (.node 119782433 3 [(2, 5), (7, 1), (11, 1), (173, 1), (281, 1)]
                  (.node 110211473 3 [(2, 4), (7, 1), (163, 1), (6037, 1)]
                    (.node 106979941 6 [(2, 2), (3, 4), (5, 1), (66037, 1)]
                      (.node 105856693 2 [(2, 2), (3, 1), (31, 1), (284561, 1)]
                        (.node 105465631 3 [(2, 1), (3, 1), (5, 1), (263, 1), (13367, 1)] .leaf .leaf)
                        .leaf)
                      (.node 108749551 6 [(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (31, 1), (257, 1)]
                        (.node 107367629 3 [(2, 2), (29, 1), (113, 1), (8191, 1)] .leaf .leaf)
                        .leaf))
                    (.node 114823243 3 [(2, 1), (3, 2), (271, 1), (23539, 1)]
                      (.node 113515231 7 [(2, 1), (3, 1), (5, 1), (107, 1), (35363, 1)]
                        (.node 112901153 3 [(2, 5), (7, 1), (13, 1), (137, 1), (283, 1)] .leaf .leaf)
                        .leaf)
                      (.node 118263623 5 [(2, 1), (1459, 1), (40529, 1)] .leaf .leaf)))
                  (.node 130375633 5 [(2, 4), (3, 1), (2716159, 1)]
                    (.node 122440127 5 [(2, 1), (73, 1), (838631, 1)]
                      (.node 121793911 15 [(2, 1), (3, 1), (5, 1), (7, 2), (29, 1), (2857, 1)]
                        (.node 120444451 15 [(2, 1), (3, 1), (5, 2), (7, 3), (2341, 1)] .leaf .leaf)
                        .leaf)
                      (.node 128818831 14 [(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (59, 1), (281, 1)]
                        (.node 128579677 6 [(2, 2), (3, 1), (2903, 1), (3691, 1)] .leaf .leaf)
                        .leaf))
                    (.node 138103711 3 [(2, 1), (3, 1), (5, 1), (359, 1), (12823, 1)]
                      (.node 134000609 11 [(2, 5), (7, 1), (239, 1), (2503, 1)]
                        (.node 133212733 2 [(2, 2), (3, 1), (11101061, 1)] .leaf .leaf)
                        .leaf)
                      (.node 143132629 6 [(2, 2), (3, 1), (181, 1), (65899, 1)] .leaf .leaf)))))
              (.node 176926093 2 [(2, 2), (3, 1), (7, 1), (421, 1), (5003, 1)]
                (.node 162716683 3 [(2, 1), (3, 1), (1907, 1), (14221, 1)]
                  (.node 152963347 2 [(2, 1), (3, 1), (239, 1), (106669, 1)]
                    (.node 148452257 3 [(2, 5), (4639133, 1)]
                      (.node 148125737 3 [(2, 3), (11, 1), (29, 1), (58043, 1)]
                        (.node 145230011 2 [(2, 1), (5, 1), (14523001, 1)] .leaf .leaf)
                        .leaf)
                      (.node 152208997 6 [(2, 2), (3, 1), (12684083, 1)]
                        (.node 148587949 6 [(2, 2), (3, 2), (61, 1), (71, 1), (953, 1)] .leaf .leaf)
                        .leaf))
                    (.node 155542661 2 [(2, 2), (5, 1), (7, 2), (13, 1), (29, 1), (421, 1)]
                      (.node 154799371 2 [(2, 1), (3, 3), (5, 1), (11, 1), (52121, 1)]
                        (.node 153590323 2 [(2, 1), (3, 1), (29, 1), (882703, 1)] .leaf .leaf)
                        .leaf)
                      (.node 160465489 17 [(2, 4), (3, 1), (19, 1), (175949, 1)]
                        (.node 158138191 6 [(2, 1), (3, 3), (5, 1), (7, 2), (11953, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 168513931 2 [(2, 1), (3, 2), (5, 1), (13, 1), (73, 1), (1973, 1)]
                    (.node 166669457 3 [(2, 4), (163, 1), (63907, 1)]
                      (.node 164511353 3 [(2, 3), (41, 1), (59, 1), (8501, 1)]
                        (.node 162744311 7 [(2, 1), (5, 1), (19, 1), (856549, 1)] .leaf .leaf)
                        .leaf)
                      (.node 168410989 7 [(2, 2), (3, 4), (519787, 1)]
                        (.node 166696247 5 [(2, 1), (97, 1), (859259, 1)] .leaf .leaf)
                        .leaf))
                    (.node 173716541 2 [(2, 2), (5, 1), (17, 1), (510931, 1)]
                      (.node 171895777 5 [(2, 5), (3, 1), (13, 1), (137737, 1)]
                        (.node 171736181 3 [(2, 2), (5, 1), (7, 2), (11, 1), (89, 1), (179, 1)] .leaf .leaf)
                        .leaf)
                      (.node 174775259 2 [(2, 1), (7, 2), (83, 1), (21487, 1)] .leaf .leaf))))
                (.node 196853879 19 [(2, 1), (13, 1), (7571303, 1)]
                  (.node 192118351 3 [(2, 1), (3, 1), (5, 2), (1280789, 1)]
                    (.node 180689251 2 [(2, 1), (3, 1), (5, 3), (7, 1), (127, 1), (271, 1)]
                      (.node 178978823 5 [(2, 1), (11, 1), (17, 1), (19, 1), (89, 1), (283, 1)]
                        (.node 177223259 2 [(2, 1), (88611629, 1)] .leaf .leaf)
                        .leaf)
                      (.node 184481113 15 [(2, 3), (3, 1), (37, 1), (83, 1), (2503, 1)]
                        (.node 183076097 3 [(2, 8), (7, 1), (19, 2), (283, 1)] .leaf .leaf)
                        .leaf))
                    (.node 193707721 59 [(2, 3), (3, 3), (5, 1), (67, 1), (2677, 1)]
                      (.node 193396319 7 [(2, 1), (17, 1), (5688127, 1)]
                        (.node 192981163 3 [(2, 1), (3, 1), (11, 1), (43, 1), (53, 1), (1283, 1)] .leaf .leaf)
                        .leaf)
                      (.node 195942793 10 [(2, 3), (3, 1), (29, 1), (281527, 1)] .leaf .leaf)))
                  (.node 222483011 2 [(2, 1), (5, 1), (22248301, 1)]
                    (.node 203459639 11 [(2, 1), (17, 1), (19, 1), (314953, 1)]
                      (.node 202029703 3 [(2, 1), (3, 1), (7, 1), (79, 1), (60889, 1)]
                        (.node 199381087 3 [(2, 1), (3, 2), (37, 1), (299371, 1)] .leaf .leaf)
                        .leaf)
                      (.node 212885833 11 [(2, 3), (3, 1), (17, 1), (71, 1), (7349, 1)]
                        (.node 211932277 5 [(2, 2), (3, 1), (17661023, 1)] .leaf .leaf)
                        .leaf))
                    (.node 231769777 5 [(2, 4), (3, 1), (7, 1), (37, 1), (103, 1), (181, 1)]
                      (.node 229668251 7 [(2, 1), (5, 3), (7, 1), (37, 1), (3547, 1)]
                        (.node 224968241 6 [(2, 4), (5, 1), (7, 1), (31, 1), (12959, 1)] .leaf .leaf)
                        .leaf)
                      (.node 235147459 2 [(2, 1), (3, 1), (7, 1), (13, 1), (19, 2), (1193, 1)] .leaf .leaf))))))
            (.node 536903681 7 [(2, 15), (5, 1), (29, 1), (113, 1)]
              (.node 348317429 2 [(2, 2), (23, 1), (3786059, 1)]
                (.node 283330547 2 [(2, 1), (19, 1), (103, 1), (191, 1), (379, 1)]
                  (.node 261579881 3 [(2, 3), (5, 1), (6539497, 1)]
                    (.node 251906329 7 [(2, 3), (3, 3), (83, 1), (14051, 1)]
                      (.node 244764617 3 [(2, 3), (30595577, 1)]
                        (.node 242906129 3 [(2, 4), (23, 1), (660071, 1)] .leaf .leaf)
                        .leaf)
                      (.node 256395049 17 [(2, 3), (3, 1), (7, 2), (13, 1), (31, 1), (541, 1)]
                        (.node 253791887 5 [(2, 1), (41, 1), (383, 1), (8081, 1)] .leaf .leaf)
                        .leaf))
                    (.node 269504783 5 [(2, 1), (71, 1), (457, 1), (4153, 1)]
                      (.node 262712897 3 [(2, 6), (67, 1), (197, 1), (311, 1)]
                        (.node 261936473 3 [(2, 3), (7, 1), (97, 1), (48221, 1)] .leaf .leaf)
                        .leaf)
                      (.node 272010961 11 [(2, 4), (3, 4), (5, 1), (13, 1), (3229, 1)]
                        (.node 270447871 13 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (47, 2), (53, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 308761441 17 [(2, 5), (3, 1), (5, 1), (13, 1), (49481, 1)]
                    (.node 296370463 3 [(2, 1), (3, 1), (859, 1), (57503, 1)]
                      (.node 295985357 2 [(2, 2), (379, 1), (195241, 1)]
                        (.node 294634721 6 [(2, 5), (5, 1), (131, 1), (14057, 1)] .leaf .leaf)
                        .leaf)
                      (.node 307055417 3 [(2, 3), (38381927, 1)]
                        (.node 302284583 5 [(2, 1), (17, 1), (43, 1), (199, 1), (1039, 1)] .leaf .leaf)
                        .leaf))
                    (.node 344913929 3 [(2, 3), (157, 1), (311, 1), (883, 1)]
                      (.node 326562679 3 [(2, 1), (3, 4), (13, 1), (29, 1), (5347, 1)]
                        (.node 319020217 5 [(2, 3), (3, 1), (37, 1), (101, 1), (3557, 1)] .leaf .leaf)
                        .leaf)
                      (.node 347433083 2 [(2, 1), (173716541, 1)] .leaf .leaf))))
                (.node 420778751 7 [(2, 1), (5, 4), (7, 1), (19, 1), (2531, 1)]
                  (.node 408485041 14 [(2, 4), (3, 1), (5, 1), (643, 1), (2647, 1)]
                    (.node 388667231 14 [(2, 1), (5, 1), (7, 1), (19, 1), (292231, 1)]
                      (.node 386990377 5 [(2, 3), (3, 1), (16124599, 1)]
                        (.node 369307553 3 [(2, 5), (11540861, 1)] .leaf .leaf)
                        .leaf)
                      (.node 402296137 14 [(2, 3), (3, 1), (11, 1), (1523849, 1)]
                        (.node 394783681 7 [(2, 6), (3, 1), (5, 1), (411233, 1)] .leaf .leaf)
                        .leaf))
                    (.node 416438747 2 [(2, 1), (43, 1), (307, 1), (15773, 1)]
                      (.node 415365721 17 [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (44953, 1)]
                        (.node 414570151 3 [(2, 1), (3, 5), (5, 2), (149, 1), (229, 1)] .leaf .leaf)
                        .leaf)
                      (.node 419917657 7 [(2, 3), (3, 1), (61, 1), (97, 1), (2957, 1)] .leaf .leaf)))
                  (.node 489245819 2 [(2, 1), (59, 1), (101, 1), (41051, 1)]
                    (.node 431612561 11 [(2, 4), (5, 1), (1163, 1), (4639, 1)]
                      (.node 429859931 2 [(2, 1), (5, 1), (42985993, 1)]
                        (.node 422984461 22 [(2, 2), (3, 1), (5, 1), (19, 1), (31, 1), (11969, 1)] .leaf .leaf)
                        .leaf)
                      (.node 479623979 2 [(2, 1), (43, 1), (5577023, 1)]
                        (.node 460859473 10 [(2, 4), (3, 2), (3200413, 1)] .leaf .leaf)
                        .leaf))
                    (.node 522130351 3 [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (29251, 1)]
                      (.node 509081623 10 [(2, 1), (3, 1), (7, 1), (701, 1), (17291, 1)]
                        (.node 504590309 2 [(2, 2), (47, 1), (73, 1), (36767, 1)] .leaf .leaf)
                        .leaf)
                      (.node 529510939 3 [(2, 1), (3, 1), (11, 1), (31, 1), (258803, 1)] .leaf .leaf)))))
              (.node 745988807 5 [(2, 1), (107, 1), (109, 1), (31981, 1)]
                (.node 616318177 5 [(2, 5), (3, 1), (37, 1), (167, 1), (1039, 1)]
                  (.node 565224727 5 [(2, 1), (3, 1), (11, 1), (47, 1), (257, 1), (709, 1)]
                    (.node 552961433 3 [(2, 3), (113, 1), (479, 1), (1277, 1)]
                      (.node 546214519 3 [(2, 1), (3, 2), (4327, 1), (7013, 1)]
                        (.node 540701761 7 [(2, 6), (3, 1), (5, 1), (53, 1), (10627, 1)] .leaf .leaf)
                        .leaf)
                      (.node 565155233 3 [(2, 5), (103, 1), (171467, 1)]
                        (.node 557272741 6 [(2, 2), (3, 1), (5, 1), (31, 1), (53, 1), (5653, 1)] .leaf .leaf)
                        .leaf))
                    (.node 594632201 3 [(2, 3), (5, 2), (2973161, 1)]
                      (.node 586477649 3 [(2, 4), (53, 1), (181, 1), (3821, 1)]
                        (.node 569764109 2 [(2, 2), (181, 1), (223, 1), (3529, 1)] .leaf .leaf)
                        .leaf)
                      (.node 605236169 3 [(2, 3), (23, 1), (3289327, 1)] .leaf .leaf)))
                  (.node 636190001 3 [(2, 4), (5, 4), (113, 1), (563, 1)]
                    (.node 628152647 5 [(2, 1), (11, 1), (1319, 1), (21647, 1)]
                      (.node 624403411 3 [(2, 1), (3, 1), (5, 1), (20813447, 1)]
                        (.node 620762983 11 [(2, 1), (3, 1), (7, 1), (14780071, 1)] .leaf .leaf)
                        .leaf)
                      (.node 634569679 3 [(2, 1), (3, 2), (23, 1), (179, 1), (8563, 1)]
                        (.node 631568963 2 [(2, 1), (1297, 1), (243473, 1)] .leaf .leaf)
                        .leaf))
                    (.node 730578391 3 [(2, 1), (3, 1), (5, 1), (24352613, 1)]
                      (.node 715827883 5 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
                        (.node 705202961 3 [(2, 4), (5, 1), (7, 1), (11, 1), (239, 1), (479, 1)] .leaf .leaf)
                        .leaf)
                      (.node 731516431 3 [(2, 1), (3, 1), (5, 1), (43, 1), (567067, 1)] .leaf .leaf))))
                (.node 869467061 3 [(2, 2), (5, 1), (7, 1), (11, 1), (151, 1), (3739, 1)]
                  (.node 831221077 2 [(2, 2), (3, 1), (7, 1), (293, 1), (33773, 1)]
                    (.node 778165529 3 [(2, 3), (7, 1), (359, 1), (38707, 1)]
                      (.node 756209897 3 [(2, 3), (13, 1), (1289, 1), (5641, 1)]
                        (.node 751258279 7 [(2, 1), (3, 2), (31, 1), (1346341, 1)] .leaf .leaf)
                        .leaf)
                      (.node 823679683 7 [(2, 1), (3, 1), (7, 1), (17, 1), (1153613, 1)]
                        (.node 819973411 2 [(2, 1), (3, 1), (5, 1), (17, 1), (1607791, 1)] .leaf .leaf)
                        .leaf))
                    (.node 852133201 17 [(2, 4), (3, 1), (5, 2), (157, 1), (4523, 1)]
                      (.node 850217189 2 [(2, 2), (4733, 1), (44909, 1)]
                        (.node 847368419 2 [(2, 1), (13, 1), (32591093, 1)] .leaf .leaf)
                        .leaf)
                      (.node 863225123 2 [(2, 1), (431612561, 1)] .leaf .leaf)))
                  (.node 1026474431 11 [(2, 1), (5, 1), (19, 1), (29, 1), (241, 1), (773, 1)]
                    (.node 921541939 2 [(2, 1), (3, 1), (153590323, 1)]
                      (.node 916978591 11 [(2, 1), (3, 3), (5, 1), (11, 1), (59, 1), (5233, 1)]
                        (.node 880352857 5 [(2, 3), (3, 2), (71, 1), (172213, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1009180619 2 [(2, 1), (504590309, 1)]
                        (.node 952315817 3 [(2, 3), (503, 1), (236659, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1168967123 2 [(2, 1), (37, 1), (1871, 1), (8443, 1)]
                      (.node 1098372973 5 [(2, 2), (3, 1), (37, 1), (2473813, 1)]
                        (.node 1042649473 5 [(2, 7), (3, 1), (19, 1), (142907, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1182468601 14 [(2, 3), (3, 2), (5, 2), (73, 1), (8999, 1)] .leaf .leaf)))))))
          (.node 7068569257 5 [(2, 3), (3, 2), (7, 1), (97, 1), (191, 1), (757, 1)]
            (.node 2861645341 2 [(2, 2), (3, 1), (5, 1), (31, 1), (1538519, 1)]
              (.node 1621324657 5 [(2, 4), (3, 2), (7, 1), (83, 1), (19379, 1)]
                (.node 1428389887 5 [(2, 1), (3, 1), (7, 3), (11, 1), (63097, 1)]
                  (.node 1325514287 5 [(2, 1), (139, 1), (839, 1), (5683, 1)]
                    (.node 1232153449 11 [(2, 3), (3, 1), (51339727, 1)]
                      (.node 1218757957 5 [(2, 2), (3, 1), (13, 1), (7812551, 1)]
                        (.node 1199324341 2 [(2, 2), (3, 3), (5, 1), (2220971, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1315914679 3 [(2, 1), (3, 2), (13, 1), (5623567, 1)]
                        (.node 1252312169 3 [(2, 3), (5569, 1), (28109, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1348206751 3 [(2, 1), (3, 2), (5, 3), (11, 1), (19, 1), (47, 1), (61, 1)]
                      (.node 1330332599 7 [(2, 1), (7, 1), (6203, 1), (15319, 1)]
                        (.node 1326700741 13 [(2, 2), (3, 1), (5, 1), (17, 2), (76511, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1358382719 11 [(2, 1), (7, 1), (11, 1), (113, 1), (78059, 1)]
                        (.node 1357028363 2 [(2, 1), (199, 1), (257, 1), (13267, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 1562147729 3 [(2, 4), (4603, 1), (21211, 1)]
                    (.node 1468976569 13 [(2, 3), (3, 1), (911, 1), (67187, 1)]
                      (.node 1455623821 10 [(2, 2), (3, 2), (5, 1), (7, 1), (19, 1), (41, 1), (1483, 1)]
                        (.node 1432948837 2 [(2, 2), (3, 1), (11, 1), (17, 1), (31, 1), (20599, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1532217641 3 [(2, 3), (5, 1), (67, 1), (79, 1), (7237, 1)]
                        (.node 1505815901 2 [(2, 2), (5, 2), (15058159, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1606234159 3 [(2, 1), (3, 3), (37, 1), (803921, 1)]
                      (.node 1591755239 7 [(2, 1), (2999, 1), (265381, 1)]
                        (.node 1591582393 5 [(2, 3), (3, 3), (43, 1), (349, 1), (491, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1614096283 7 [(2, 1), (3, 1), (31, 1), (41, 1), (211657, 1)] .leaf .leaf))))
                (.node 2065304407 5 [(2, 1), (3, 1), (11, 1), (37, 1), (97, 1), (8719, 1)]
                  (.node 1813707499 3 [(2, 1), (3, 1), (302284583, 1)]
                    (.node 1759461173 2 [(2, 2), (7, 1), (17, 1), (31, 1), (119237, 1)]
                      (.node 1661864161 14 [(2, 5), (3, 1), (5, 1), (11, 1), (314747, 1)]
                        (.node 1652354929 23 [(2, 4), (3, 2), (7, 1), (1639241, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1764234391 3 [(2, 1), (3, 1), (5, 1), (271, 1), (217003, 1)]
                        (.node 1761345169 14 [(2, 4), (3, 1), (11, 1), (73, 1), (45697, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2015036747 2 [(2, 1), (1499, 1), (672127, 1)]
                      (.node 1884103651 15 [(2, 1), (3, 2), (5, 2), (11, 1), (13, 1), (19, 1), (23, 1), (67, 1)]
                        (.node 1824726041 3 [(2, 3), (5, 1), (37, 1), (59, 1), (20897, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2038470263 5 [(2, 1), (29, 1), (2111, 1), (16649, 1)] .leaf .leaf)))
                  (.node 2499285769 13 [(2, 3), (3, 1), (7, 2), (37, 1), (71, 1), (809, 1)]
                    (.node 2328563701 2 [(2, 2), (3, 4), (5, 2), (23, 1), (29, 1), (431, 1)]
                      (.node 2147483647 7 [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
                        (.node 2124914969 3 [(2, 3), (11, 1), (24146761, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2391314881 13 [(2, 6), (3, 1), (5, 1), (47, 1), (52999, 1)]
                        (.node 2385608807 5 [(2, 1), (7, 2), (23, 1), (1058389, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2559066073 15 [(2, 3), (3, 1), (19, 1), (67, 1), (83761, 1)]
                      (.node 2550183799 11 [(2, 1), (3, 1), (83, 2), (103, 1), (599, 1)]
                        (.node 2534364967 3 [(2, 1), (3, 1), (7, 2), (8620289, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2598660833 3 [(2, 5), (47, 1), (709, 1), (2437, 1)] .leaf .leaf)))))
              (.node 4649919401 3 [(2, 3), (5, 2), (7, 1), (19, 1), (31, 1), (5639, 1)]
                (.node 3812358161 3 [(2, 4), (5, 1), (13, 1), (59, 1), (62131, 1)]
                  (.node 3145954663 3 [(2, 1), (3, 2), (174775259, 1)]
                    (.node 2931542417 3 [(2, 4), (11, 1), (1913, 1), (8707, 1)]
                      (.node 2903110321 7 [(2, 4), (3, 1), (5, 1), (11, 1), (19, 1), (31, 1), (1867, 1)]
                        (.node 2898300473 3 [(2, 3), (23, 1), (67, 1), (235099, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3145312531 7 [(2, 1), (3, 2), (5, 1), (1109, 1), (31513, 1)]
                        (.node 3019242689 6 [(2, 6), (7, 1), (11, 1), (612671, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3550740709 7 [(2, 2), (3, 1), (2399, 1), (123341, 1)]
                      (.node 3402277943 5 [(2, 1), (7, 1), (151, 1), (1609403, 1)]
                        (.node 3173389601 6 [(2, 5), (5, 2), (571, 1), (6947, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3770202641 11 [(2, 4), (5, 1), (31, 1), (139, 1), (10937, 1)] .leaf .leaf)))
                  (.node 4375578271 3 [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1), (193, 1), (2297, 1)]
                    (.node 4188258791 17 [(2, 1), (5, 1), (251, 1), (1668629, 1)]
                      (.node 4103188409 3 [(2, 3), (11, 2), (17, 1), (23, 1), (37, 1), (293, 1)]
                        (.node 3855260977 5 [(2, 4), (3, 1), (7, 1), (43, 1), (266837, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4278255361 23 [(2, 8), (3, 1), (5, 1), (17, 1), (65537, 1)]
                        (.node 4204230617 3 [(2, 3), (421, 1), (809, 1), (1543, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4568253967 3 [(2, 1), (3, 2), (253791887, 1)]
                      (.node 4562284561 11 [(2, 4), (3, 1), (5, 1), (17, 1), (19, 1), (229, 1), (257, 1)]
                        (.node 4385710451 6 [(2, 1), (5, 2), (11, 1), (251, 1), (31769, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4643981131 2 [(2, 1), (3, 1), (5, 1), (154799371, 1)] .leaf .leaf))))
                (.node 5473694741 2 [(2, 2), (5, 1), (887, 1), (308551, 1)]
                  (.node 5078518021 2 [(2, 2), (3, 3), (5, 1), (73, 1), (128831, 1)]
                    (.node 4999465853 3 [(2, 2), (31, 1), (71, 1), (567863, 1)]
                      (.node 4977454861 13 [(2, 2), (3, 4), (5, 1), (7, 1), (31, 1), (14159, 1)]
                        (.node 4651012967 5 [(2, 1), (17, 1), (3943, 1), (34693, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5076240679 3 [(2, 1), (3, 4), (19, 1), (29, 2), (37, 1), (53, 1)]
                        (.node 5009665861 11 [(2, 2), (3, 3), (5, 1), (83, 1), (111773, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5325712219 2 [(2, 1), (3, 2), (317, 1), (601, 1), (1553, 1)]
                      (.node 5246830009 13 [(2, 3), (3, 2), (7, 1), (10410377, 1)]
                        (.node 5117561597 2 [(2, 2), (7, 1), (2311, 1), (79087, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5434876633 10 [(2, 3), (3, 1), (23, 1), (97, 1), (101503, 1)] .leaf .leaf)))
                  (.node 5827356881 7 [(2, 4), (5, 1), (89, 1), (881, 1), (929, 1)]
                    (.node 5640691079 7 [(2, 1), (11, 1), (256395049, 1)]
                      (.node 5585522857 5 [(2, 3), (3, 1), (17, 1), (71, 1), (192817, 1)]
                        (.node 5475878171 2 [(2, 1), (5, 1), (7, 1), (78226831, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5695956853 2 [(2, 2), (3, 1), (53, 1), (179, 1), (50033, 1)]
                        (.node 5682733879 3 [(2, 1), (3, 1), (23, 1), (1051, 1), (39181, 1)] .leaf .leaf)
                        .leaf))
                    (.node 6156182033 3 [(2, 4), (7, 2), (11, 1), (13, 1), (43, 1), (1277, 1)]
                      (.node 6113571371 2 [(2, 1), (5, 1), (179, 1), (3415403, 1)]
                        (.node 5875906277 2 [(2, 2), (1468976569, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6767751377 3 [(2, 4), (422984461, 1)] .leaf .leaf))))))
            (.node 25629623713 5 [(2, 5), (3, 2), (7, 1), (11, 2), (29, 1), (3623, 1)]
              (.node 14718679249 17 [(2, 4), (3, 1), (7, 1), (13, 1), (23, 1), (239, 1), (613, 1)]
                (.node 9684577699 2 [(2, 1), (3, 1), (1614096283, 1)]
                  (.node 8223291929 3 [(2, 3), (317, 1), (3242623, 1)]
                    (.node 7484047069 10 [(2, 2), (3, 1), (47, 1), (283, 1), (46889, 1)]
                      (.node 7254829997 2 [(2, 2), (1813707499, 1)]
                        (.node 7175817973 2 [(2, 2), (3, 3), (193, 1), (344263, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7912173263 7 [(2, 1), (7, 1), (565155233, 1)]
                        (.node 7830118297 5 [(2, 3), (3, 2), (7, 1), (11, 1), (13, 1), (108643, 1)] .leaf .leaf)
                        .leaf))
                    (.node 8562191377 5 [(2, 4), (3, 1), (41, 1), (4350707, 1)]
                      (.node 8535444661 11 [(2, 2), (3, 4), (5, 1), (17, 1), (309929, 1)]
                        (.node 8415376231 13 [(2, 1), (3, 1), (5, 1), (457, 1), (613813, 1)] .leaf .leaf)
                        .leaf)
                      (.node 9501347887 5 [(2, 1), (3, 1), (23, 1), (47, 1), (1464901, 1)]
                        (.node 8831418697 15 [(2, 3), (3, 2), (41, 1), (2991673, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 11374421551 6 [(2, 1), (3, 1), (5, 2), (75829477, 1)]
                    (.node 10425285443 5 [(2, 1), (11, 1), (13, 1), (36452047, 1)]
                      (.node 10277406707 2 [(2, 1), (7, 2), (59, 1), (1777483, 1)]
                        (.node 10061955341 2 [(2, 2), (5, 1), (2311, 1), (217697, 1)] .leaf .leaf)
                        .leaf)
                      (.node 11281382159 11 [(2, 1), (5640691079, 1)]
                        (.node 11281292593 5 [(2, 4), (3, 1), (163, 1), (1441883, 1)] .leaf .leaf)
                        .leaf))
                    (.node 13455809771 6 [(2, 1), (5, 1), (13, 1), (83, 1), (1247063, 1)]
                      (.node 12172881349 2 [(2, 2), (3, 2), (17, 1), (173, 1), (114973, 1)]
                        (.node 11627230793 3 [(2, 3), (6451, 1), (225299, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14061144619 2 [(2, 1), (3, 4), (17, 1), (307, 1), (16631, 1)] .leaf .leaf))))
                (.node 19707683773 5 [(2, 2), (3, 1), (7, 3), (17, 1), (281651, 1)]
                  (.node 17088336637 2 [(2, 2), (3, 1), (7, 2), (29061797, 1)]
                    (.node 16215900691 3 [(2, 1), (3, 1), (5, 1), (11, 1), (173, 1), (284041, 1)]
                      (.node 15516038269 2 [(2, 2), (3, 4), (47889007, 1)]
                        (.node 15242475217 11 [(2, 4), (3, 1), (53, 1), (271, 1), (22109, 1)] .leaf .leaf)
                        .leaf)
                      (.node 16397149913 3 [(2, 3), (11, 1), (13, 1), (109, 1), (131497, 1)]
                        (.node 16313904647 5 [(2, 1), (13, 1), (23, 1), (439, 1), (62143, 1)] .leaf .leaf)
                        .leaf))
                    (.node 18023719939 2 [(2, 1), (3, 1), (7, 1), (5653, 1), (75913, 1)]
                      (.node 17628825439 6 [(2, 1), (3, 2), (7, 1), (313, 1), (447001, 1)]
                        (.node 17137716527 7 [(2, 1), (7, 1), (41, 1), (53, 1), (433, 1), (1301, 1)] .leaf .leaf)
                        .leaf)
                      (.node 18533742247 6 [(2, 1), (3, 3), (181, 1), (1896229, 1)] .leaf .leaf)))
                  (.node 23140471537 43 [(2, 4), (3, 2), (7, 1), (13, 1), (17, 1), (109, 1), (953, 1)]
                    (.node 21526816037 2 [(2, 2), (11, 1), (489245819, 1)]
                      (.node 20267020547 2 [(2, 1), (3697, 1), (2741009, 1)]
                        (.node 20183612381 2 [(2, 2), (5, 1), (1009180619, 1)] .leaf .leaf)
                        .leaf)
                      (.node 23135153183 5 [(2, 1), (1451, 1), (7972141, 1)]
                        (.node 22392890561 3 [(2, 6), (5, 1), (29, 1), (47, 1), (51341, 1)] .leaf .leaf)
                        .leaf))
                    (.node 24721057583 5 [(2, 1), (13, 1), (6113, 1), (155539, 1)]
                      (.node 24659679367 5 [(2, 1), (3, 5), (7, 1), (2417, 1), (2999, 1)]
                        (.node 23487583303 3 [(2, 1), (3, 2), (23, 1), (283, 1), (307, 1), (653, 1)] .leaf .leaf)
                        .leaf)
                      (.node 25576703069 2 [(2, 2), (7, 2), (109, 1), (1197187, 1)] .leaf .leaf)))))
              (.node 38941695937 17 [(2, 6), (3, 2), (11, 1), (13, 1), (19, 1), (149, 1), (167, 1)]
                (.node 30327152671 3 [(2, 1), (3, 2), (5, 1), (19, 1), (17735177, 1)]
                  (.node 27989941729 22 [(2, 5), (3, 1), (7, 1), (59, 1), (137, 1), (5153, 1)]
                    (.node 27050332021 2 [(2, 2), (3, 1), (5, 1), (1217, 1), (370451, 1)]
                      (.node 26159806891 3 [(2, 1), (3, 2), (5, 1), (7, 2), (17, 1), (348937, 1)]
                        (.node 25829691707 5 [(2, 1), (7, 1), (13, 1), (2909, 1), (48787, 1)] .leaf .leaf)
                        .leaf)
                      (.node 27920807689 7 [(2, 3), (3, 1), (29, 1), (37, 1), (1084219, 1)]
                        (.node 27669118297 11 [(2, 3), (3, 1), (19, 1), (37, 1), (163, 1), (10061, 1)] .leaf .leaf)
                        .leaf))
                    (.node 29019527729 3 [(2, 4), (1279, 1), (1418077, 1)]
                      (.node 28681761413 2 [(2, 2), (17, 1), (523, 1), (806483, 1)]
                        (.node 28046273581 2 [(2, 2), (3, 2), (5, 1), (13, 1), (307, 1), (39041, 1)] .leaf .leaf)
                        .leaf)
                      (.node 29324808311 13 [(2, 1), (5, 1), (7, 1), (53, 2), (293, 1), (509, 1)] .leaf .leaf)))
                  (.node 35273039401 7 [(2, 3), (3, 2), (5, 2), (47, 1), (293, 1), (1423, 1)]
                    (.node 32847181793 3 [(2, 5), (1026474431, 1)]
                      (.node 31728297889 11 [(2, 5), (3, 3), (7, 1), (17, 1), (421, 1), (733, 1)]
                        (.node 31348568611 17 [(2, 1), (3, 2), (5, 1), (348317429, 1)] .leaf .leaf)
                        .leaf)
                      (.node 34390761701 2 [(2, 2), (5, 2), (8219, 1), (41843, 1)]
                        (.node 33057806959 3 [(2, 1), (3, 2), (11, 1), (757, 1), (220553, 1)] .leaf .leaf)
                        .leaf))
                    (.node 36650387593 5 [(2, 3), (3, 2), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)]
                      (.node 35532364099 10 [(2, 1), (3, 1), (7, 1), (11, 1), (229, 1), (263, 1), (1277, 1)]
                        (.node 35374479827 7 [(2, 1), (7, 1), (23, 1), (173, 1), (635021, 1)] .leaf .leaf)
                        .leaf)
                      (.node 37948862843 2 [(2, 1), (11, 1), (43, 1), (40115077, 1)] .leaf .leaf))))
                (.node 46908728641 7 [(2, 6), (3, 3), (5, 1), (5429251, 1)]
                  (.node 43872038849 3 [(2, 6), (11, 1), (41, 1), (307, 1), (4951, 1)]
                    (.node 40606508263 3 [(2, 1), (3, 1), (6767751377, 1)]
                      (.node 40388473189 10 [(2, 2), (3, 2), (7, 1), (29, 1), (73, 1), (75707, 1)]
                        (.node 39940132241 3 [(2, 4), (5, 1), (191, 1), (2613883, 1)] .leaf .leaf)
                        .leaf)
                      (.node 42957163141 2 [(2, 2), (3, 1), (5, 1), (31, 1), (1901, 1), (12149, 1)]
                        (.node 41940127849 31 [(2, 3), (3, 1), (17, 1), (102794431, 1)] .leaf .leaf)
                        .leaf))
                    (.node 46202197673 3 [(2, 3), (83, 1), (69581623, 1)]
                      (.node 45076044553 5 [(2, 3), (3, 1), (7, 1), (11, 1), (23, 1), (1060513, 1)]
                        (.node 45046959157 2 [(2, 2), (3, 2), (18617, 1), (67213, 1)] .leaf .leaf)
                        .leaf)
                      (.node 46532196509 2 [(2, 2), (7, 1), (1661864161, 1)] .leaf .leaf)))
                  (.node 53821804537 5 [(2, 3), (3, 3), (9377, 1), (26573, 1)]
                    (.node 51062388877 2 [(2, 2), (3, 3), (20011, 1), (23627, 1)]
                      (.node 49799759167 3 [(2, 1), (3, 2), (17, 1), (162744311, 1)]
                        (.node 47635010587 3 [(2, 1), (3, 2), (173, 1), (2437, 1), (6277, 1)] .leaf .leaf)
                        .leaf)
                      (.node 53567812937 3 [(2, 3), (11, 1), (37, 1), (16452031, 1)]
                        (.node 51879585551 23 [(2, 1), (5, 2), (13, 1), (197, 1), (379, 1), (1069, 1)] .leaf .leaf)
                        .leaf))
                    (.node 58745093521 19 [(2, 4), (3, 1), (5, 1), (29, 1), (61, 1), (179, 1), (773, 1)]
                      (.node 58448356151 11 [(2, 1), (5, 2), (1168967123, 1)]
                        (.node 54410972897 3 [(2, 5), (7, 1), (242906129, 1)] .leaf .leaf)
                        .leaf)
                      (.node 60726444167 5 [(2, 1), (157, 1), (193396319, 1)] .leaf .leaf)))))))))
      (.node 2118162155167601489 6 [(2, 4), (11, 1), (23, 1), (523261401968281, 1)]
        (.node 24517014940753 15 [(2, 4), (3, 1), (17, 1), (19, 1), (2309, 1), (684857, 1)]
          (.node 764248624543 3 [(2, 1), (3, 2), (13, 1), (19, 1), (171895777, 1)]
            (.node 187810636613 2 [(2, 2), (19, 1), (463, 1), (5337349, 1)]
              (.node 98618273953 5 [(2, 5), (3, 1), (11, 1), (151, 1), (317, 1), (1951, 1)]
                (.node 77158673929 11 [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]
                  (.node 71925114571 2 [(2, 1), (3, 1), (5, 1), (29527, 1), (81197, 1)]
                    (.node 68492481833 3 [(2, 3), (283, 1), (30252863, 1)]
                      (.node 67461834679 3 [(2, 1), (3, 1), (7, 1), (1606234159, 1)]
                        (.node 62983048367 5 [(2, 1), (7, 2), (17, 1), (29, 1), (67, 1), (19457, 1)] .leaf .leaf)
                        .leaf)
                      (.node 70171342151 7 [(2, 1), (5, 2), (7, 1), (13, 1), (41, 1), (376153, 1)]
                        (.node 68648863061 2 [(2, 2), (5, 1), (89, 1), (2753, 1), (14009, 1)] .leaf .leaf)
                        .leaf))
                    (.node 75824014993 5 [(2, 4), (3, 1), (11, 2), (17, 1), (23, 1), (173, 1), (193, 1)]
                      (.node 75676151107 3 [(2, 1), (3, 2), (4204230617, 1)]
                        (.node 72296287361 3 [(2, 7), (5, 1), (11, 1), (47, 1), (151, 1), (1447, 1)] .leaf .leaf)
                        .leaf)
                      (.node 76736296157 2 [(2, 2), (13, 2), (113515231, 1)]
                        (.node 76031689039 11 [(2, 1), (3, 1), (119611, 1), (105943, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 88114244437 2 [(2, 2), (3, 2), (983, 1), (2489947, 1)]
                    (.node 82626886369 7 [(2, 5), (3, 2), (13, 1), (53, 1), (416399, 1)]
                      (.node 78952752017 3 [(2, 4), (43, 1), (101, 1), (307, 1), (3701, 1)]
                        (.node 77537251093 22 [(2, 2), (3, 1), (7, 1), (4703, 1), (196271, 1)] .leaf .leaf)
                        .leaf)
                      (.node 87890840017 10 [(2, 4), (3, 1), (7, 1), (261579881, 1)]
                        (.node 84819793631 11 [(2, 1), (5, 1), (11, 2), (13, 2), (29, 1), (14303, 1)] .leaf .leaf)
                        .leaf))
                    (.node 92671100507 2 [(2, 1), (37, 1), (1252312169, 1)]
                      (.node 90150993481 7 [(2, 3), (3, 1), (5, 1), (751258279, 1)]
                        (.node 88959882481 26 [(2, 4), (3, 1), (5, 1), (7, 1), (67, 1), (790333, 1)] .leaf .leaf)
                        .leaf)
                      (.node 95763203297 3 [(2, 5), (29, 2), (337, 1), (10559, 1)] .leaf .leaf))))
                (.node 146953205551 3 [(2, 1), (3, 2), (5, 2), (326562679, 1)]
                  (.node 112756658491 2 [(2, 1), (3, 2), (5, 1), (7, 1), (178978823, 1)]
                    (.node 106451721241 7 [(2, 3), (3, 1), (5, 1), (1103, 1), (804259, 1)]
                      (.node 104399276341 6 [(2, 2), (3, 1), (5, 1), (59, 1), (29491321, 1)]
                        (.node 101578534877 2 [(2, 2), (7, 3), (13, 1), (109, 1), (52249, 1)] .leaf .leaf)
                        .leaf)
                      (.node 112522002707 2 [(2, 1), (12011, 1), (4684123, 1)]
                        (.node 111349165273 5 [(2, 3), (3, 1), (47, 1), (61, 1), (331, 1), (4889, 1)] .leaf .leaf)
                        .leaf))
                    (.node 121932688511 14 [(2, 1), (5, 1), (71, 1), (171736181, 1)]
                      (.node 118750098349 6 [(2, 2), (3, 2), (7, 1), (73, 1), (101, 1), (63913, 1)]
                        (.node 114962862577 5 [(2, 4), (3, 1), (17, 1), (2153, 1), (65437, 1)] .leaf .leaf)
                        .leaf)
                      (.node 131105292137 3 [(2, 3), (7, 1), (13, 1), (17, 1), (1579, 1), (6709, 1)] .leaf .leaf)))
                  (.node 168692292721 11 [(2, 4), (3, 2), (5, 1), (7, 1), (101, 1), (283, 1), (1171, 1)]
                    (.node 158822951431 11 [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (43, 1), (860969, 1)]
                      (.node 154826229713 5 [(2, 4), (7, 1), (11, 1), (659, 1), (190699, 1)]
                        (.node 147192338057 3 [(2, 3), (23, 1), (29, 2), (67, 1), (14197, 1)] .leaf .leaf)
                        .leaf)
                      (.node 165768537521 3 [(2, 4), (5, 1), (47, 1), (2887, 1), (15271, 1)]
                        (.node 164504919713 3 [(2, 5), (7, 1), (199, 1), (3690437, 1)] .leaf .leaf)
                        .leaf))
                    (.node 181779907417 5 [(2, 3), (3, 1), (17467, 1), (433627, 1)]
                      (.node 179299534877 2 [(2, 2), (7, 1), (11, 1), (53, 1), (73, 1), (379, 1), (397, 1)]
                        (.node 168749965921 17 [(2, 5), (3, 1), (5, 1), (23, 1), (15285323, 1)] .leaf .leaf)
                        .leaf)
                      (.node 183113394257 3 [(2, 4), (13, 1), (880352857, 1)] .leaf .leaf)))))
              (.node 397672815679 3 [(2, 1), (3, 1), (3727, 1), (17783419, 1)]
                (.node 278452876033 5 [(2, 8), (3, 2), (19, 1), (23, 1), (347, 1), (797, 1)]
                  (.node 246596793671 7 [(2, 1), (5, 1), (24659679367, 1)]
                    (.node 229890275929 7 [(2, 3), (3, 3), (53, 1), (61, 1), (329201, 1)]
                      (.node 225506518669 7 [(2, 2), (3, 3), (31, 2), (2172761, 1)]
                        (.node 209957719973 14 [(2, 2), (7, 2), (11, 1), (13, 1), (17, 1), (83, 1), (5309, 1)] .leaf .leaf)
                        .leaf)
                      (.node 239457200369 3 [(2, 4), (15161, 1), (987143, 1)]
                        (.node 231017337191 7 [(2, 1), (5, 1), (269, 1), (85880051, 1)] .leaf .leaf)
                        .leaf))
                    (.node 259316573843 2 [(2, 1), (197, 1), (257, 1), (773, 1), (3313, 1)]
                      (.node 257706459649 13 [(2, 9), (3, 2), (11, 1), (5084171, 1)]
                        (.node 252997352221 2 [(2, 2), (3, 1), (5, 1), (349, 1), (727, 1), (16619, 1)] .leaf .leaf)
                        .leaf)
                      (.node 275415303169 7 [(2, 10), (3, 4), (19, 1), (174763, 1)]
                        (.node 269089806001 37 [(2, 4), (3, 1), (5, 3), (41, 1), (107, 1), (10223, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 347833278451 3 [(2, 1), (3, 2), (5, 2), (7, 1), (211, 1), (523333, 1)]
                    (.node 316831753783 5 [(2, 1), (3, 2), (67, 1), (262712897, 1)]
                      (.node 309652459427 2 [(2, 1), (154826229713, 1)]
                        (.node 301852494061 2 [(2, 2), (3, 1), (5, 1), (13, 1), (386990377, 1)] .leaf .leaf)
                        .leaf)
                      (.node 340721180537 3 [(2, 3), (11, 1), (41, 1), (73, 1), (313, 1), (4133, 1)]
                        (.node 329227890301 2 [(2, 2), (3, 2), (5, 2), (19, 1), (23, 1), (73, 1), (11467, 1)] .leaf .leaf)
                        .leaf))
                    (.node 368140581013 6 [(2, 2), (3, 1), (61, 1), (12973, 1), (38767, 1)]
                      (.node 352037017021 10 [(2, 2), (3, 1), (5, 1), (13, 1), (101, 1), (4468609, 1)]
                        (.node 351856975891 10 [(2, 1), (3, 1), (5, 1), (7, 2), (17, 1), (1087, 1), (12953, 1)] .leaf .leaf)
                        .leaf)
                      (.node 391913958481 13 [(2, 4), (3, 1), (5, 1), (11, 1), (148452257, 1)] .leaf .leaf))))
                (.node 592096352443 2 [(2, 1), (3, 1), (7, 1), (19, 1), (13921, 1), (53299, 1)]
                  (.node 490112970341 2 [(2, 2), (5, 1), (7, 1), (23, 1), (152208997, 1)]
                    (.node 444967741667 2 [(2, 1), (7, 1), (362233, 1), (87743, 1)]
                      (.node 415878438361 17 [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (45008489, 1)]
                        (.node 415141630193 3 [(2, 4), (103, 1), (251906329, 1)] .leaf .leaf)
                        .leaf)
                      (.node 487824887233 5 [(2, 6), (3, 5), (1091, 1), (28751, 1)]
                        (.node 472287102421 10 [(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (31, 1), (41, 1), (71, 1), (733, 1)] .leaf .leaf)
                        .leaf))
                    (.node 521024967913 11 [(2, 3), (3, 1), (113, 1), (192118351, 1)]
                      (.node 514851898711 6 [(2, 1), (3, 1), (5, 1), (43, 1), (10589, 1), (37691, 1)]
                        (.node 493649414941 6 [(2, 2), (3, 1), (5, 1), (11, 1), (13267, 1), (56377, 1)] .leaf .leaf)
                        .leaf)
                      (.node 559969309579 2 [(2, 1), (3, 1), (7, 1), (379, 1), (35178371, 1)] .leaf .leaf)))
                  (.node 708005603749 7 [(2, 2), (3, 1), (269, 1), (1531, 1), (143261, 1)]
                    (.node 667055378149 6 [(2, 2), (3, 1), (61, 1), (251, 1), (1049, 1), (3461, 1)]
                      (.node 617280951149 2 [(2, 2), (7121, 1), (21671147, 1)]
                        (.node 600539646253 6 [(2, 2), (3, 1), (7, 2), (13, 1), (78563533, 1)] .leaf .leaf)
                        .leaf)
                      (.node 698962539799 15 [(2, 1), (3, 4), (37, 1), (43, 1), (467, 1), (5807, 1)]
                        (.node 682087901171 2 [(2, 1), (5, 1), (13, 1), (5246830009, 1)] .leaf .leaf)
                        .leaf))
                    (.node 745045287997 2 [(2, 2), (3, 1), (1151, 1), (53941883, 1)]
                      (.node 733803839347 2 [(2, 1), (3, 1), (2203, 1), (55515497, 1)]
                        (.node 726584894969 3 [(2, 3), (337, 1), (269504783, 1)] .leaf .leaf)
                        .leaf)
                      (.node 761838257287 3 [(2, 1), (3, 2), (29, 1), (67, 1), (2551, 1), (8539, 1)] .leaf .leaf))))))
            (.node 4981857697937 5 [(2, 4), (7, 2), (127, 1), (337, 1), (148471, 1)]
              (.node 2047497066917 2 [(2, 2), (7, 1), (5209, 1), (14038183, 1)]
                (.node 1465691771279 7 [(2, 1), (7, 1), (23, 1), (43, 1), (105856693, 1)]
                  (.node 1133836730401 13 [(2, 5), (3, 1), (5, 2), (11, 1), (31, 1), (41, 1), (33791, 1)]
                    (.node 1097821317841 14 [(2, 4), (3, 1), (5, 1), (13, 1), (19, 1), (2861, 1), (6473, 1)]
                      (.node 1021325068343 5 [(2, 1), (23, 1), (99133, 1), (223969, 1)]
                        (.node 773228936539 2 [(2, 1), (3, 2), (42957163141, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1113491139767 5 [(2, 1), (79, 1), (821, 1), (8583937, 1)]
                        (.node 1100639243449 13 [(2, 3), (3, 4), (113, 1), (191, 1), (78697, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1315884335291 2 [(2, 1), (5, 1), (7, 1), (131, 1), (143498837, 1)]
                      (.node 1150846739177 3 [(2, 3), (347, 1), (414570151, 1)]
                        (.node 1149628625771 2 [(2, 1), (5, 1), (114962862577, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1390328121389 3 [(2, 2), (23, 1), (4157, 1), (3635377, 1)]
                        (.node 1320879941273 3 [(2, 3), (23, 1), (563, 1), (2857, 1), (4463, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 1779973928671 3 [(2, 1), (3, 1), (5, 1), (7, 1), (61, 1), (349, 1), (398143, 1)]
                    (.node 1654058017289 3 [(2, 3), (157, 1), (5431, 1), (242483, 1)]
                      (.node 1608399560771 2 [(2, 1), (5, 1), (349, 1), (460859473, 1)]
                        (.node 1537722691381 6 [(2, 2), (3, 2), (5, 1), (37, 1), (1549, 1), (149057, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1759217765581 6 [(2, 2), (3, 3), (5, 1), (11, 1), (31, 1), (41, 1), (43, 1), (5419, 1)]
                        (.node 1708375369777 7 [(2, 4), (3, 1), (31, 1), (4027, 1), (285101, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1874910559813 2 [(2, 2), (3, 1), (19, 1), (8223291929, 1)]
                      (.node 1864388056649 3 [(2, 3), (13, 2), (19, 1), (173, 1), (419527, 1)]
                        (.node 1817825866271 7 [(2, 1), (5, 1), (17, 1), (139, 1), (761, 1), (101089, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1915657602953 3 [(2, 3), (239457200369, 1)] .leaf .leaf))))
                (.node 3139258129883 2 [(2, 1), (7, 1), (2411, 1), (3673, 1), (25321, 1)]
                  (.node 2812085643403 3 [(2, 1), (3, 3), (7, 1), (379, 1), (19628971, 1)]
                    (.node 2368179743873 3 [(2, 7), (17, 1), (61, 1), (2437, 1), (7321, 1)]
                      (.node 2350465384051 2 [(2, 1), (3, 2), (5, 2), (7, 1), (17, 1), (43892911, 1)]
                        (.node 2232578641663 5 [(2, 1), (3, 2), (23, 1), (179, 1), (30126827, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2585077427327 5 [(2, 1), (17, 1), (76031689039, 1)]
                        (.node 2543176502813 2 [(2, 2), (11, 1), (37, 1), (1562147729, 1)] .leaf .leaf)
                        .leaf))
                    (.node 2932031007403 3 [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)]
                      (.node 2879347902817 15 [(2, 5), (3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (1205951, 1)]
                        (.node 2878787143801 19 [(2, 3), (3, 2), (5, 2), (29, 1), (71, 1), (776749, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2991334484977 5 [(2, 4), (3, 1), (19, 1), (7949, 1), (412627, 1)] .leaf .leaf)))
                  (.node 3771755884709 2 [(2, 2), (7, 2), (31, 1), (620762983, 1)]
                    (.node 3544997164987 2 [(2, 1), (3, 1), (53, 1), (12527, 1), (889901, 1)]
                      (.node 3482318398561 11 [(2, 5), (3, 1), (5, 1), (7254829997, 1)]
                        (.node 3203431780337 3 [(2, 4), (59, 1), (421, 1), (8060489, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3723184606693 2 [(2, 2), (3, 1), (53, 1), (347, 1), (521, 1), (32381, 1)]
                        (.node 3630105520141 6 [(2, 2), (3, 1), (5, 1), (11, 1), (269, 1), (397, 1), (51503, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4432676798593 5 [(2, 7), (3, 2), (7, 2), (43, 1), (337, 1), (5419, 1)]
                      (.node 4363953127297 5 [(2, 7), (3, 1), (7, 2), (127, 1), (337, 1), (5419, 1)]
                        (.node 4291501886467 2 [(2, 1), (3, 1), (23, 1), (4219, 1), (7370903, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4453762543897 10 [(2, 3), (3, 1), (59, 1), (3145312531, 1)] .leaf .leaf)))))
              (.node 11248342573613 2 [(2, 2), (2812085643403, 1)]
                (.node 7016553637451 2 [(2, 1), (5, 2), (7, 1), (41179, 1), (486833, 1)]
                  (.node 5895671065241 6 [(2, 3), (5, 1), (11, 1), (151, 1), (88736771, 1)]
                    (.node 5415624023749 6 [(2, 2), (3, 1), (17, 1), (23, 1), (89, 1), (12968821, 1)]
                      (.node 5191723315841 3 [(2, 7), (5, 1), (35317, 1), (229693, 1)]
                        (.node 5112697847507 2 [(2, 1), (43, 1), (1787, 1), (33268033, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5682172949911 12 [(2, 1), (3, 2), (5, 1), (31, 1), (433, 1), (751, 1), (6263, 1)]
                        (.node 5625767248687 3 [(2, 1), (3, 2), (13, 1), (37, 1), (53, 1), (139, 1), (193, 1), (457, 1)] .leaf .leaf)
                        .leaf))
                    (.node 6713103182899 19 [(2, 1), (3, 1), (7, 1), (67, 1), (2385608807, 1)]
                      (.node 6459570124697 3 [(2, 3), (13, 1), (19, 1), (14437, 1), (226433, 1)]
                        (.node 6417545220131 2 [(2, 1), (5, 1), (11, 1), (17191, 1), (3393713, 1)] .leaf .leaf)
                        .leaf)
                      (.node 6740339310641 3 [(2, 4), (5, 1), (13, 2), (19, 1), (37, 1), (157, 1), (4517, 1)] .leaf .leaf)))
                  (.node 9857737155463 5 [(2, 1), (3, 1), (7, 1), (29, 1), (37, 1), (4217, 1), (51871, 1)]
                    (.node 9361973132609 3 [(2, 6), (19, 1), (73, 1), (105465631, 1)]
                      (.node 7779588776101 2 [(2, 2), (3, 2), (5, 2), (16223, 1), (532823, 1)]
                        (.node 7432339208719 3 [(2, 1), (3, 1), (101, 1), (44029, 1), (278557, 1)] .leaf .leaf)
                        .leaf)
                      (.node 9739278030221 3 [(2, 2), (5, 1), (17, 2), (67, 1), (2371, 1), (10607, 1)]
                        (.node 9522401530937 3 [(2, 3), (7, 1), (19, 2), (6299, 1), (74779, 1)] .leaf .leaf)
                        .leaf))
                    (.node 10223753984629 2 [(2, 2), (3, 1), (47, 1), (34337, 1), (527921, 1)]
                      (.node 10052678938039 6 [(2, 1), (3, 1), (11, 1), (23, 1), (89, 1), (683, 1), (108943, 1)]
                        (.node 9985162657907 2 [(2, 1), (631, 1), (7912173263, 1)] .leaf .leaf)
                        .leaf)
                      (.node 10669663641337 5 [(2, 3), (3, 1), (7, 1), (131, 1), (15739, 1), (30803, 1)] .leaf .leaf))))
                (.node 15686603697451 3 [(2, 1), (3, 1), (5, 2), (7, 1), (43, 1), (347433083, 1)]
                  (.node 13528921548413 2 [(2, 2), (19, 1), (73, 1), (1861, 1), (1310329, 1)]
                    (.node 11791342130483 2 [(2, 1), (5895671065241, 1)]
                      (.node 11308640419211 2 [(2, 1), (5, 1), (199, 1), (5682733879, 1)]
                        (.node 11249463358879 6 [(2, 1), (3, 1), (1874910559813, 1)] .leaf .leaf)
                        .leaf)
                      (.node 12397246021361 3 [(2, 4), (5, 1), (37, 1), (4188258791, 1)]
                        (.node 11808888988847 5 [(2, 1), (31, 1), (43, 1), (7789, 1), (568679, 1)] .leaf .leaf)
                        .leaf))
                    (.node 14975479597951 6 [(2, 1), (3, 2), (5, 2), (41, 1), (11779, 1), (68909, 1)]
                      (.node 13952598148481 3 [(2, 7), (5, 1), (71, 1), (307055417, 1)]
                        (.node 13572264529177 5 [(2, 3), (3, 1), (37, 1), (263, 1), (3527, 1), (16477, 1)] .leaf .leaf)
                        .leaf)
                      (.node 15500487753323 5 [(2, 1), (11, 1), (13, 1), (113, 1), (479623979, 1)] .leaf .leaf)))
                  (.node 18158209813151 11 [(2, 1), (5, 2), (11, 1), (31, 1), (107, 1), (131, 1), (75979, 1)]
                    (.node 16937389168607 5 [(2, 1), (17, 1), (23, 1), (331, 1), (65435243, 1)]
                      (.node 16753783618801 7 [(2, 4), (3, 5), (5, 2), (19, 1), (9071791, 1)]
                        (.node 15894170606833 11 [(2, 4), (3, 1), (7, 1), (547, 1), (1549, 1), (55829, 1)] .leaf .leaf)
                        .leaf)
                      (.node 17866285599391 3 [(2, 1), (3, 1), (5, 1), (107, 1), (3797, 1), (1465847, 1)]
                        (.node 17461729203227 2 [(2, 1), (7, 2), (11, 1), (829, 1), (19539523, 1)] .leaf .leaf)
                        .leaf))
                    (.node 19616871237013 2 [(2, 2), (3, 3), (7, 1), (1217, 1), (21321481, 1)]
                      (.node 19480192512211 2 [(2, 1), (3, 2), (5, 1), (97, 1), (367, 1), (6080131, 1)]
                        (.node 18717738334417 5 [(2, 4), (3, 2), (11, 1), (19, 1), (23, 1), (131, 1), (151, 1), (1367, 1)] .leaf .leaf)
                        .leaf)
                      (.node 24460497135457 5 [(2, 5), (3, 1), (29, 1), (43, 1), (773, 1), (264331, 1)] .leaf .leaf)))))))
          (.node 1801439824104653 3 [(2, 2), (31, 1), (53, 1), (157, 1), (601, 1), (1613, 1), (1801, 1)]
            (.node 184349833435309 7 [(2, 2), (3, 1), (37, 1), (12253, 1), (33885769, 1)]
              (.node 60305345859049 13 [(2, 3), (3, 1), (491, 1), (5117561597, 1)]
                (.node 35526992294609 3 [(2, 4), (23, 1), (14879, 1), (6488389, 1)]
                  (.node 28753302853087 7 [(2, 1), (3, 1), (7, 1), (59, 1), (89, 1), (130375633, 1)]
                    (.node 27439122228481 7 [(2, 8), (3, 3), (5, 1), (17, 1), (79, 1), (591181, 1)]
                      (.node 27389740125317 2 [(2, 2), (3612227, 1), (1895627, 1)]
                        (.node 26204717472347 5 [(2, 1), (7, 1), (197, 1), (9501347887, 1)] .leaf .leaf)
                        .leaf)
                      (.node 28059810762433 5 [(2, 6), (3, 1), (41, 1), (53, 1), (67254877, 1)]
                        (.node 27679008444859 2 [(2, 1), (3, 2), (1537722691381, 1)] .leaf .leaf)
                        .leaf))
                    (.node 32910082955041 7 [(2, 5), (3, 1), (5, 1), (61, 1), (109, 2), (94603, 1)]
                      (.node 31659321294067 2 [(2, 1), (3, 1), (17, 1), (124679, 1), (2489477, 1)]
                        (.node 31139711994473 3 [(2, 3), (815251, 1), (4774559, 1)] .leaf .leaf)
                        .leaf)
                      (.node 35036617873937 3 [(2, 4), (7, 1), (83, 1), (7541, 1), (499801, 1)]
                        (.node 33532316861411 6 [(2, 1), (5, 1), (3079, 1), (10457, 1), (104147, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 46571330499581 2 [(2, 2), (5, 1), (130267, 1), (17875337, 1)]
                    (.node 41024572597643 2 [(2, 1), (195677, 1), (104827273, 1)]
                      (.node 38174238830803 3 [(2, 1), (3, 1), (353, 1), (18023719939, 1)]
                        (.node 37888318897441 14 [(2, 5), (3, 1), (5, 1), (11, 1), (7175817973, 1)] .leaf .leaf)
                        .leaf)
                      (.node 44479210368001 13 [(2, 10), (3, 1), (5, 3), (19, 1), (6096383, 1)]
                        (.node 42166482463639 14 [(2, 1), (3, 2), (13, 1), (23, 1), (47, 1), (166696247, 1)] .leaf .leaf)
                        .leaf))
                    (.node 56411628646189 2 [(2, 2), (3, 1), (23, 1), (47, 1), (773, 1), (5625773, 1)]
                      (.node 49971617830801 11 [(2, 4), (3, 3), (5, 2), (45317, 1), (102103, 1)]
                        (.node 47694301068643 2 [(2, 1), (3, 1), (23, 2), (43, 1), (1277, 1), (273653, 1)] .leaf .leaf)
                        .leaf)
                      (.node 58471012932973 2 [(2, 2), (3, 1), (59, 1), (461, 1), (7307, 1), (24517, 1)] .leaf .leaf))))
                (.node 94803416684681 3 [(2, 3), (5, 1), (11, 1), (19, 1), (61, 1), (2957, 1), (62869, 1)]
                  (.node 76096559910757 5 [(2, 2), (3, 1), (7, 1), (11, 1), (223, 1), (369307553, 1)]
                    (.node 65860940399843 2 [(2, 1), (7, 1), (1013, 1), (4643981131, 1)]
                      (.node 65143301569421 2 [(2, 2), (5, 1), (23, 1), (31, 1), (4568253967, 1)]
                        (.node 64666743987343 3 [(2, 1), (3, 1), (7, 1), (313, 1), (5233, 1), (940019, 1)] .leaf .leaf)
                        .leaf)
                      (.node 70334392823809 19 [(2, 12), (3, 1), (23, 1), (89, 1), (2796203, 1)]
                        (.node 67280421310721 3 [(2, 8), (5, 1), (47, 1), (373, 1), (2998279, 1)] .leaf .leaf)
                        .leaf))
                    (.node 89343446586991 7 [(2, 1), (3, 1), (5, 1), (2417, 1), (1232153449, 1)]
                      (.node 77807147292503 5 [(2, 1), (17, 1), (73, 1), (31348568611, 1)]
                        (.node 76463538759241 11 [(2, 3), (3, 1), (5, 1), (59, 1), (14411, 1), (749423, 1)] .leaf .leaf)
                        .leaf)
                      (.node 91751156027689 13 [(2, 3), (3, 1), (23, 1), (29, 1), (139, 1), (5693, 1), (7243, 1)] .leaf .leaf)))
                  (.node 125363462348197 2 [(2, 2), (3, 2), (3482318398561, 1)]
                    (.node 108140989558681 17 [(2, 3), (3, 2), (5, 1), (13, 1), (683, 1), (1433, 1), (23609, 1)]
                      (.node 107775231312019 3 [(2, 1), (3, 1), (37, 1), (571, 1), (850217189, 1)]
                        (.node 105086316320387 2 [(2, 1), (107, 1), (27067, 1), (18142297, 1)] .leaf .leaf)
                        .leaf)
                      (.node 116503103764643 2 [(2, 1), (7, 1), (449, 1), (18533742247, 1)]
                        (.node 114282372716711 11 [(2, 1), (5, 1), (11, 1), (23, 1), (29, 1), (41, 1), (167, 1), (227489, 1)] .leaf .leaf)
                        .leaf))
                    (.node 145295143558111 7 [(2, 1), (3, 2), (5, 1), (7, 2), (13, 1), (2534364967, 1)]
                      (.node 140737471578113 3 [(2, 24), (47, 1), (178481, 1)]
                        (.node 138991501037953 5 [(2, 7), (3, 3), (79, 1), (509081623, 1)] .leaf .leaf)
                        .leaf)
                      (.node 183763322884963 2 [(2, 1), (3, 2), (29, 1), (352037017021, 1)] .leaf .leaf)))))
              (.node 501453849392789 2 [(2, 2), (125363462348197, 1)]
                (.node 345767385170491 7 [(2, 1), (3, 1), (5, 1), (23, 1), (211, 1), (3853, 1), (616387, 1)]
                  (.node 221403415961311 6 [(2, 1), (3, 1), (5, 1), (11, 1), (29, 1), (23135153183, 1)]
                    (.node 204710635813423 3 [(2, 1), (3, 1), (521, 1), (6367, 1), (10285291, 1)]
                      (.node 197748738449921 3 [(2, 9), (5, 1), (7, 1), (53, 1), (113, 1), (227, 1), (8117, 1)]
                        (.node 192971705688577 10 [(2, 9), (3, 5), (2207, 1), (702773, 1)] .leaf .leaf)
                        .leaf)
                      (.node 218844570055711 12 [(2, 1), (3, 1), (5, 1), (19, 1), (23, 1), (39371, 1), (423991, 1)]
                        (.node 214426069275409 7 [(2, 4), (3, 1), (83, 1), (53821804537, 1)] .leaf .leaf)
                        .leaf))
                    (.node 307113018359177 3 [(2, 3), (156841, 1), (244764617, 1)]
                      (.node 280137028286873 3 [(2, 3), (47, 1), (745045287997, 1)]
                        (.node 242099935645987 3 [(2, 1), (3, 2), (11, 1), (17, 1), (71925114571, 1)] .leaf .leaf)
                        .leaf)
                      (.node 332584516519201 13 [(2, 5), (3, 2), (5, 2), (11, 1), (23, 1), (131, 1), (191, 1), (7297, 1)] .leaf .leaf)))
                  (.node 407124212025029 2 [(2, 2), (107, 1), (167, 1), (5695956853, 1)]
                    (.node 358746578887223 5 [(2, 1), (15427, 1), (11627230793, 1)]
                      (.node 358429848460993 15 [(2, 6), (3, 2), (7, 1), (11, 1), (19, 1), (5693, 1), (74713, 1)]
                        (.node 353473416091363 2 [(2, 1), (3, 1), (7, 2), (5711, 1), (7027, 1), (29959, 1)] .leaf .leaf)
                        .leaf)
                      (.node 402004106269663 6 [(2, 1), (3, 1), (13, 1), (19, 1), (37, 1), (149, 1), (49203307, 1)]
                        (.node 385838642647891 3 [(2, 1), (3, 5), (5, 1), (458377, 1), (346399, 1)] .leaf .leaf)
                        .leaf))
                    (.node 463727276040313 5 [(2, 3), (3, 2), (29, 1), (241, 1), (921541939, 1)]
                      (.node 461066392337209 11 [(2, 3), (3, 1), (7, 1), (17, 1), (3541, 1), (45591023, 1)]
                        (.node 452824604065751 7 [(2, 1), (5, 3), (7, 1), (59, 1), (4385710451, 1)] .leaf .leaf)
                        .leaf)
                      (.node 484074637694471 13 [(2, 1), (5, 1), (17, 1), (31, 1), (61, 1), (1505815901, 1)] .leaf .leaf))))
                (.node 865118802936559 3 [(2, 1), (3, 1), (331, 1), (489977, 1), (889039, 1)]
                  (.node 649301712182209 13 [(2, 6), (3, 4), (73, 1), (15727, 1), (109097, 1)]
                    (.node 535006138814359 3 [(2, 1), (3, 1), (149, 1), (257, 1), (2328563701, 1)]
                      (.node 530070210027973 2 [(2, 2), (3, 6), (181779907417, 1)]
                        (.node 523261401968281 29 [(2, 3), (3, 1), (5, 1), (149, 1), (74587, 1), (392363, 1)] .leaf .leaf)
                        .leaf)
                      (.node 571890896913727 5 [(2, 1), (3, 3), (13, 1), (37, 1), (439, 1), (1093, 1), (45887, 1)]
                        (.node 564116286461891 2 [(2, 1), (5, 1), (56411628646189, 1)] .leaf .leaf)
                        .leaf))
                    (.node 800502326409847 3 [(2, 1), (3, 1), (41, 1), (43, 1), (75676151107, 1)]
                      (.node 690425252357051 2 [(2, 1), (5, 2), (7, 1), (17, 1), (443, 1), (261936473, 1)]
                        (.node 661225890731381 2 [(2, 2), (5, 1), (13, 1), (2543176502813, 1)] .leaf .leaf)
                        .leaf)
                      (.node 833732508401263 5 [(2, 1), (3, 2), (17, 1), (31, 1), (87890840017, 1)] .leaf .leaf)))
                  (.node 1512348937147247 5 [(2, 1), (11, 1), (19, 1), (2273, 1), (1591755239, 1)]
                    (.node 1023398150341859 6 [(2, 1), (163, 1), (3139258129883, 1)]
                      (.node 1006899372850711 7 [(2, 1), (3, 1), (5, 1), (164963, 1), (203459639, 1)]
                        (.node 989488373332309 2 [(2, 2), (3, 1), (43, 1), (103, 1), (227, 1), (82015873, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1159540629640123 2 [(2, 1), (3, 1), (587, 1), (329227890301, 1)]
                        (.node 1066818132868207 5 [(2, 1), (3, 1), (71, 1), (113, 1), (181, 1), (122440127, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1587855697992791 13 [(2, 1), (5, 1), (37, 1), (4291501886467, 1)]
                      (.node 1578630273237833 5 [(2, 3), (53, 1), (3723184606693, 1)]
                        (.node 1538595959564161 23 [(2, 7), (3, 2), (5, 1), (7, 1), (839, 1), (2179, 1), (20873, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1667030709539231 7 [(2, 1), (5, 1), (7, 1), (59197, 1), (402296137, 1)] .leaf .leaf))))))
            (.node 59833457464970183 5 [(2, 1), (7, 1), (17, 1), (229, 1), (1097821317841, 1)]
              (.node 13194317913029593 10 [(2, 3), (3, 1), (41, 1), (53, 1), (252997352221, 1)]
                (.node 5947603221397891 7 [(2, 1), (3, 1), (5, 1), (13, 2), (31, 1), (113, 1), (149, 1), (2247541, 1)]
                  (.node 2973386478067139 2 [(2, 1), (7, 1), (71, 1), (2991334484977, 1)]
                    (.node 2636082941687449 13 [(2, 3), (3, 1), (11, 1), (9985162657907, 1)]
                      (.node 2252127523412251 7 [(2, 1), (3, 3), (5, 3), (11, 1), (331, 1), (3889, 1), (23563, 1)]
                        (.node 2134387368610417 11 [(2, 4), (3, 3), (157, 1), (199, 1), (158138191, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2783017936080671 7 [(2, 1), (5, 1), (17, 2), (41, 1), (2621, 1), (8961223, 1)]
                        (.node 2646507710984041 13 [(2, 3), (3, 3), (5, 1), (23, 1), (97, 1), (1098372973, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4410319749239113 7 [(2, 3), (3, 1), (183763322884963, 1)]
                      (.node 4093204977277417 19 [(2, 3), (3, 3), (7, 1), (11, 1), (13, 1), (107, 1), (176926093, 1)]
                        (.node 3182019260940647 5 [(2, 1), (7, 1), (27953, 1), (90527, 1), (89819, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5647873292133601 31 [(2, 5), (3, 1), (5, 2), (11, 1), (1723, 1), (3581, 1), (34673, 1)]
                        (.node 4930153222557061 2 [(2, 2), (3, 2), (5, 1), (27389740125317, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 8047756046738641 22 [(2, 4), (3, 1), (5, 1), (33532316861411, 1)]
                    (.node 6781965931002463 5 [(2, 1), (3, 1), (41, 1), (491, 1), (811, 1), (69233797, 1)]
                      (.node 6489488453170631 19 [(2, 1), (5, 1), (17, 1), (53, 1), (78577, 1), (9166219, 1)]
                        (.node 6266607881881861 6 [(2, 2), (3, 2), (5, 1), (241, 1), (281, 1), (1429, 1), (359753, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7181151156516637 2 [(2, 2), (3, 3), (13, 1), (199, 1), (401, 1), (64095791, 1)]
                        (.node 6971617904258551 6 [(2, 1), (3, 1), (5, 2), (83, 1), (559969309579, 1)] .leaf .leaf)
                        .leaf))
                    (.node 13009975360894471 3 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (47, 1), (77537251093, 1)]
                      (.node 8701762963394723 2 [(2, 1), (13, 1), (797021, 1), (419917657, 1)]
                        (.node 8152676676576739 2 [(2, 1), (3, 2), (29, 1), (650099, 1), (24024271, 1)] .leaf .leaf)
                        .leaf)
                      (.node 13162783545108451 13 [(2, 1), (3, 2), (5, 2), (11, 1), (31, 1), (73, 1), (7951, 1), (147787, 1)] .leaf .leaf))))
                (.node 26986333437777017 3 [(2, 3), (89, 1), (137, 1), (227, 1), (1218757957, 1)]
                  (.node 22170214192500421 6 [(2, 2), (3, 1), (5, 1), (29, 1), (113, 1), (112756658491, 1)]
                    (.node 17751783757817897 5 [(2, 3), (17, 1), (89, 1), (157, 1), (211, 1), (44272187, 1)]
                      (.node 14787970697180273 3 [(2, 4), (73, 1), (313, 1), (32633, 1), (1239551, 1)]
                        (.node 13861369826299351 3 [(2, 1), (3, 2), (5, 2), (41, 1), (1933, 1), (388667231, 1)] .leaf .leaf)
                        .leaf)
                      (.node 19254501516307153 5 [(2, 4), (3, 1), (107, 1), (22247, 1), (168513931, 1)]
                        (.node 18584774046020617 13 [(2, 3), (3, 1), (7, 1), (89, 1), (197, 1), (2663, 1), (2369303, 1)] .leaf .leaf)
                        .leaf))
                    (.node 23505087377168227 2 [(2, 1), (3, 2), (60661, 1), (21526816037, 1)]
                      (.node 23444913097462751 11 [(2, 1), (5, 3), (179, 1), (406859, 1), (1287691, 1)]
                        (.node 23249989386455731 3 [(2, 1), (3, 1), (5, 1), (113, 1), (258437, 1), (26538011, 1)] .leaf .leaf)
                        .leaf)
                      (.node 25707142489064167 5 [(2, 1), (3, 3), (13, 1), (3469, 1), (71593, 1), (147449, 1)] .leaf .leaf)))
                  (.node 34010032331525251 3 [(2, 1), (3, 1), (5, 3), (7, 1), (11, 1), (13, 1), (223, 1), (317, 1), (640837, 1)]
                    (.node 30622862629195693 2 [(2, 2), (3, 1), (131, 1), (19480192512211, 1)]
                      (.node 29126056043168521 7 [(2, 3), (3, 1), (5, 1), (31, 1), (108893, 1), (71901637, 1)]
                        (.node 27240797141421041 3 [(2, 4), (5, 1), (7559, 1), (45046959157, 1)] .leaf .leaf)
                        .leaf)
                      (.node 32905631896866103 3 [(2, 1), (3, 1), (11, 1), (17, 1), (175963, 1), (166669457, 1)]
                        (.node 32127963626435681 3 [(2, 5), (5, 1), (137, 1), (1465691771279, 1)] .leaf .leaf)
                        .leaf))
                    (.node 41113485425223749 2 [(2, 2), (37, 1), (149, 1), (1864388056649, 1)]
                      (.node 40429991358605171 2 [(2, 1), (5, 1), (7, 2), (350887, 1), (235147459, 1)]
                        (.node 34741861125639557 13 [(2, 2), (7, 3), (31, 1), (463, 1), (1764234391, 1)] .leaf .leaf)
                        .leaf)
                      (.node 59649589127497217 3 [(2, 9), (116503103764643, 1)] .leaf .leaf)))))
              (.node 276897377944182547 2 [(2, 1), (3, 2), (433, 1), (35526992294609, 1)]
                (.node 96076791871613611 13 [(2, 1), (3, 1), (5, 1), (29, 1), (43, 1), (59, 1), (113, 1), (127, 1), (3033169, 1)]
                  (.node 80859982717210343 5 [(2, 1), (40429991358605171, 1)]
                    (.node 67035835028187281 3 [(2, 4), (5, 1), (131, 1), (2207, 1), (2898300473, 1)]
                      (.node 65877330027880703 5 [(2, 1), (359, 1), (91751156027689, 1)]
                        (.node 64082150767423457 3 [(2, 5), (43, 1), (46571330499581, 1)] .leaf .leaf)
                        .leaf)
                      (.node 70084436712553223 5 [(2, 1), (173, 1), (3181, 1), (37987, 1), (1676281, 1)]
                        (.node 69394460463940481 3 [(2, 7), (5, 1), (11, 1), (19, 1), (601, 1), (863225123, 1)] .leaf .leaf)
                        .leaf))
                    (.node 86022680855503501 2 [(2, 2), (3, 5), (5, 3), (708005603749, 1)]
                      (.node 85302432863597879 13 [(2, 1), (17, 2), (59, 1), (1123, 1), (42793, 1), (52051, 1)]
                        (.node 84503175330834551 7 [(2, 1), (5, 2), (25683803, 1), (65802697, 1)] .leaf .leaf)
                        .leaf)
                      (.node 93715008807883087 3 [(2, 1), (3, 3), (13, 1), (83, 1), (1608399560771, 1)] .leaf .leaf)))
                  (.node 161314755079848809 3 [(2, 3), (4373, 1), (8093, 1), (569764109, 1)]
                    (.node 139741120293871777 5 [(2, 5), (3, 1), (101, 1), (239597, 1), (60152023, 1)]
                      (.node 105498212027592977 3 [(2, 4), (137, 1), (799573, 1), (60193061, 1)]
                        (.node 99183883609707151 15 [(2, 1), (3, 1), (5, 2), (661225890731381, 1)] .leaf .leaf)
                        .leaf)
                      (.node 160234540187544653 2 [(2, 2), (229, 1), (2593, 1), (67461834679, 1)]
                        (.node 148067197374074653 5 [(2, 2), (3, 3), (83, 1), (239, 1), (4211, 1), (16412467, 1)] .leaf .leaf)
                        .leaf))
                    (.node 219974503780354777 5 [(2, 3), (3, 1), (53, 1), (79, 1), (263, 1), (419, 1), (2687, 1), (7393, 1)]
                      (.node 217548783829838389 7 [(2, 2), (3, 1), (233, 1), (77807147292503, 1)]
                        (.node 177722253954175633 5 [(2, 4), (3, 1), (13, 1), (41, 1), (281, 1), (24721057583, 1)] .leaf .leaf)
                        .leaf)
                      (.node 246699183649097771 2 [(2, 1), (5, 1), (19, 1), (127, 1), (10223753984629, 1)] .leaf .leaf))))
                (.node 636993913286923151 11 [(2, 1), (5, 2), (7, 1), (19, 1), (23, 1), (41, 1), (101578534877, 1)]
                  (.node 491003369344660409 3 [(2, 3), (113, 1), (5861, 1), (92671100507, 1)]
                    (.node 341117531003194129 13 [(2, 4), (3, 2), (101, 1), (79241, 1), (295985357, 1)]
                      (.node 285054211381848373 2 [(2, 2), (3, 2), (41, 1), (307451, 1), (628152647, 1)]
                        (.node 281104709627422477 17 [(2, 2), (3, 4), (137, 1), (53549, 1), (118263623, 1)] .leaf .leaf)
                        .leaf)
                      (.node 478923200546706907 2 [(2, 1), (3, 1), (23, 1), (47, 1), (383, 1), (65101, 1), (2961437, 1)]
                        (.node 469775495062434961 19 [(2, 4), (3, 2), (5, 1), (7, 1), (151, 1), (617280951149, 1)] .leaf .leaf)
                        .leaf))
                    (.node 581283643249112959 6 [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (13528921548413, 1)]
                      (.node 572381836983566689 11 [(2, 5), (3, 1), (13, 1), (19, 1), (7673, 1), (3145954663, 1)]
                        (.node 544746695517252923 2 [(2, 1), (887, 1), (2729, 1), (112522002707, 1)] .leaf .leaf)
                        .leaf)
                      (.node 587492521482839879 7 [(2, 1), (317, 1), (27315599, 1), (33923633, 1)] .leaf .leaf)))
                  (.node 1697499826637332231 17 [(2, 1), (3, 2), (5, 1), (467, 1), (691, 1), (58448356151, 1)]
                    (.node 671165898617413417 5 [(2, 3), (3, 1), (7, 1), (19, 1), (41, 1), (53, 1), (73, 1), (1325514287, 1)]
                      (.node 658812288653553079 21 [(2, 1), (3, 2), (11, 1), (31, 1), (83, 1), (151, 1), (331, 1), (1277, 1), (20261, 1)]
                        (.node 646675035253258729 19 [(2, 3), (3, 1), (47, 1), (15107, 1), (37948862843, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1100876018364883721 3 [(2, 3), (5, 1), (17, 1), (97, 1), (617, 1), (27050332021, 1)]
                        (.node 768614336404564651 3 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1898685496465999273 13 [(2, 3), (3, 2), (23, 1), (59, 1), (82031, 1), (236898703, 1)]
                      (.node 1886207025941644529 3 [(2, 4), (103, 1), (1087, 1), (772843, 1), (1362421, 1)]
                        (.node 1795918038741070627 3 [(2, 1), (3, 1), (73, 1), (811, 1), (12377, 1), (408485041, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1940639585213048233 5 [(2, 3), (3, 1), (80859982717210343, 1)] .leaf .leaf))))))))
        (.node 273399736511044418098908817 10 [(2, 4), (3, 2), (47, 1), (79, 1), (103, 1), (211, 1), (75983, 1), (309652459427, 1)]
          (.node 5519485418336288303251 3 [(2, 1), (3, 1), (5, 3), (179, 1), (41113485425223749, 1)]
            (.node 54645039065690608247 5 [(2, 1), (17, 1), (59, 1), (27240797141421041, 1)]
              (.node 11714054676297299701 2 [(2, 2), (3, 1), (5, 2), (11, 1), (17, 1), (109, 1), (1915657602953, 1)]
                (.node 4929910764223610387 5 [(2, 1), (13, 2), (31, 1), (101161, 1), (4651012967, 1)]
                  (.node 3603914017261398079 3 [(2, 1), (3, 1), (7, 1), (31, 1), (269327, 1), (10277406707, 1)]
                    (.node 2849881972114740679 3 [(2, 1), (3, 1), (43, 1), (71, 1), (1637, 1), (8387, 1), (11331659, 1)]
                      (.node 2415507092167373383 5 [(2, 1), (3, 1), (296370463, 1), (1358382719, 1)]
                        (.node 2305843009213693951 37 [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3066318786106354837 2 [(2, 2), (3, 1), (145230011, 1), (1759461173, 1)]
                        (.node 3011347479614249131 11 [(2, 1), (3, 1), (5, 1), (19, 1), (59957, 1), (88114244437, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4096460559560875111 11 [(2, 1), (3, 2), (5, 1), (11, 1), (37, 2), (106363, 1), (28417087, 1)]
                      (.node 3734751518347897231 3 [(2, 1), (3, 1), (5, 1), (31, 1), (98897, 1), (40606508263, 1)]
                        (.node 3712990163251158343 5 [(2, 1), (3, 6), (7, 1), (382021, 1), (952315817, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4710883168879506001 19 [(2, 4), (3, 2), (5, 3), (41, 2), (184711, 1), (842887, 1)]
                        (.node 4205268574191396793 17 [(2, 3), (3, 3), (71, 1), (4513, 1), (10567, 1), (5749957, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 8697724869885745541 2 [(2, 2), (5, 1), (7, 1), (11, 1), (5647873292133601, 1)]
                    (.node 6578101192177164913 5 [(2, 4), (3, 1), (17, 1), (397, 1), (12289, 1), (1652354929, 1)]
                      (.node 5782172113400990737 5 [(2, 4), (3, 1), (11, 1), (13, 1), (53, 1), (15894170606833, 1)]
                        (.node 5560125493425335999 11 [(2, 1), (11, 1), (31, 1), (8152676676576739, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8142767081771726171 6 [(2, 1), (5, 1), (13, 1), (31, 1), (103, 1), (19616871237013, 1)]
                        (.node 7226904352843746841 11 [(2, 3), (3, 1), (5, 1), (17, 1), (41, 1), (1613, 1), (53567812937, 1)] .leaf .leaf)
                        .leaf))
                    (.node 9557560127332364219 2 [(2, 1), (17, 1), (281104709627422477, 1)]
                      (.node 9520972806333758431 15 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1), (27953, 1), (2598660833, 1)]
                        (.node 9213624084535989031 3 [(2, 1), (3, 4), (5, 1), (11, 1), (59, 1), (283, 1), (826541, 1), (74929, 1)] .leaf .leaf)
                        .leaf)
                      (.node 10894933910345058461 3 [(2, 2), (5, 1), (544746695517252923, 1)] .leaf .leaf))))
                (.node 25777337511949012037 2 [(2, 2), (389, 1), (241321, 1), (68648863061, 1)]
                  (.node 18446744069414584321 7 [(2, 32), (3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)]
                    (.node 14808607715315782481 3 [(2, 4), (5, 1), (7, 1), (23, 1), (673, 1), (1708375369777, 1)]
                      (.node 13753593975618284111 11 [(2, 1), (5, 1), (224968241, 1), (6113571371, 1)]
                        (.node 13444476836590589479 7 [(2, 1), (3, 1), (13, 1), (23, 1), (12479, 1), (600539646253, 1)] .leaf .leaf)
                        .leaf)
                      (.node 16910977804748891839 3 [(2, 1), (3, 5), (13, 1), (227, 1), (11791342130483, 1)]
                        (.node 15493068035006290427 2 [(2, 1), (223, 1), (6691, 1), (5191723315841, 1)] .leaf .leaf)
                        .leaf))
                    (.node 21789867820690116923 2 [(2, 1), (10894933910345058461, 1)]
                      (.node 20597276734348736647 5 [(2, 1), (3, 2), (7, 1), (109, 1), (127, 1), (11808888988847, 1)]
                        (.node 19406395852130482331 2 [(2, 1), (5, 1), (1940639585213048233, 1)] .leaf .leaf)
                        .leaf)
                      (.node 23728823512345609279 6 [(2, 1), (3, 1), (19, 1), (23, 1), (79, 1), (3331, 1), (34390761701, 1)] .leaf .leaf)))
                  (.node 34033153146917030767 3 [(2, 1), (3, 4), (11, 1), (34270993, 1), (557272741, 1)]
                    (.node 28048204893115722583 3 [(2, 1), (3, 3), (17, 1), (76831, 1), (397672815679, 1)]
                      (.node 26831423036065352611 3 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1), (204710635813423, 1)]
                        (.node 26032885845392093851 7 [(2, 1), (3, 2), (5, 2), (7, 2), (13, 1), (617, 1), (147192338057, 1)] .leaf .leaf)
                        .leaf)
                      (.node 32032215596496435569 3 [(2, 4), (137, 1), (8779, 1), (59497, 1), (27977333, 1)]
                        (.node 31357373417090093431 3 [(2, 1), (3, 2), (5, 1), (79, 1), (4410319749239113, 1)] .leaf .leaf)
                        .leaf))
                    (.node 39044358788825633753 3 [(2, 3), (17, 2), (19, 1), (1468561, 1), (605236169, 1)]
                      (.node 36230454570129675721 7 [(2, 3), (3, 1), (5, 1), (163, 1), (181, 1), (457, 1), (22392890561, 1)]
                        (.node 36131535570665139281 3 [(2, 4), (5, 1), (13, 1), (34741861125639557, 1)] .leaf .leaf)
                        .leaf)
                      (.node 51441563151591093599 17 [(2, 1), (13, 1), (23, 1), (86022680855503501, 1)] .leaf .leaf)))))
              (.node 466942583351350662481 19 [(2, 4), (3, 3), (5, 1), (5059, 1), (102611, 1), (416438747, 1)]
                (.node 205140569426098150331 2 [(2, 1), (5, 1), (103, 1), (4051, 1), (1326449, 1), (37064789, 1)]
                  (.node 137922284516094801839 7 [(2, 1), (167, 1), (730578391, 1), (565224727, 1)]
                    (.node 86977595801949844993 5 [(2, 9), (3, 1), (7, 1), (11, 1), (13, 1), (4889, 1), (168643, 1), (68611, 1)]
                      (.node 86656268566282183151 11 [(2, 1), (5, 2), (149, 1), (307, 1), (37888318897441, 1)]
                        (.node 60272956433838849161 3 [(2, 3), (5, 1), (211, 1), (353819, 1), (20183612381, 1)] .leaf .leaf)
                        .leaf)
                      (.node 96833299198971305921 3 [(2, 6), (5, 1), (23, 1), (29, 1), (157, 1), (569, 1), (5078518021, 1)]
                        (.node 87274497124602996457 5 [(2, 3), (3, 1), (31, 1), (191, 1), (1032839, 1), (594632201, 1)] .leaf .leaf)
                        .leaf))
                    (.node 178230287214063289511 11 [(2, 1), (5, 1), (251, 1), (235241, 1), (301852494061, 1)]
                      (.node 150832426800173710177 10 [(2, 5), (3, 5), (13, 1), (61, 1), (24460497135457, 1)]
                        (.node 143162553165560959297 10 [(2, 6), (3, 1), (7, 2), (17, 1), (43, 1), (109, 1), (347, 1), (14197, 1), (38767, 1)] .leaf .leaf)
                        .leaf)
                      (.node 200371782507468343957 2 [(2, 2), (3, 2), (40429, 1), (2678551, 1), (51397399, 1)]
                        (.node 179281665283977038513 3 [(2, 4), (17, 1), (233, 1), (743, 1), (2657, 1), (1432948837, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 373200722470799764577 3 [(2, 5), (7, 1), (17, 1), (4871, 1), (10884469, 1), (1848503, 1)]
                    (.node 260242449712509916159 6 [(2, 1), (3, 1), (13, 1), (23, 2), (123517, 1), (51062388877, 1)]
                      (.node 258873118903673631167 5 [(2, 1), (19, 1), (454907, 1), (14975479597951, 1)]
                        (.node 231809917527471617699 2 [(2, 1), (7, 1), (13, 1), (19, 1), (67035835028187281, 1)] .leaf .leaf)
                        .leaf)
                      (.node 319117321313058250547 2 [(2, 1), (37, 1), (1667, 1), (1217423, 1), (2124914969, 1)]
                        (.node 296295255425199065887 3 [(2, 1), (3, 2), (106219, 1), (2775067, 1), (55843999, 1)] .leaf .leaf)
                        .leaf))
                    (.node 383921346318777448073 3 [(2, 3), (47, 1), (16889, 1), (50993, 1), (1185604711, 1)]
                      (.node 382027665134363932751 11 [(2, 1), (5, 3), (11, 1), (222483011, 1), (624403411, 1)]
                        (.node 381364611866507317969 11 [(2, 4), (3, 2), (79, 1), (36558773, 1), (916978591, 1)] .leaf .leaf)
                        .leaf)
                      (.node 463619835054943235399 11 [(2, 1), (231809917527471617699, 1)] .leaf .leaf))))
                (.node 1993604996338441587851 2 [(2, 1), (5, 2), (7, 1), (37, 1), (307, 1), (501453849392789, 1)]
                  (.node 1425581775963810620189 2 [(2, 2), (11, 1), (167, 1), (281, 1), (690425252357051, 1)]
                    (.node 645958486613366513207 5 [(2, 1), (1543, 1), (12249233, 1), (17088336637, 1)]
                      (.node 605258695596920688853 2 [(2, 2), (3, 1), (23, 1), (4729, 1), (463727276040313, 1)]
                        (.node 478382627491156742953 5 [(2, 3), (3, 1), (13, 1), (311, 1), (4930153222557061, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1141629180401976895873 5 [(2, 7), (3, 2), (31, 1), (593, 1), (390347, 1), (138103711, 1)]
                        (.node 1009659802380279468403 5 [(2, 1), (3, 1), (17, 1), (31, 1), (277751, 1), (1149628625771, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1650829244749724346779 2 [(2, 1), (19, 1), (819973411, 1), (10061, 1), (5265961, 1)]
                      (.node 1491477035689218775711 6 [(2, 1), (3, 1), (5, 1), (19, 1), (367, 1), (577, 1), (2185103, 1), (5654939, 1)]
                        (.node 1469495262398780123809 17 [(2, 5), (3, 1), (7, 2), (223, 1), (411743, 1), (3402277943, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1953272766780718501831 3 [(2, 1), (3, 1), (5, 1), (103, 1), (268937, 1), (2350465384051, 1)] .leaf .leaf)))
                  (.node 4384198955124524473801 13 [(2, 3), (3, 1), (5, 2), (12953, 1), (564116286461891, 1)]
                    (.node 2992157106676109246551 6 [(2, 1), (3, 1), (5, 2), (13, 1), (6689, 1), (8969, 1), (25576703069, 1)]
                      (.node 2918881575392712130939 2 [(2, 1), (3, 1), (11, 1), (59, 1), (61, 1), (139, 1), (30893, 1), (2861645341, 1)]
                        (.node 2851163551927621240379 2 [(2, 1), (1425581775963810620189, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4038639209521117873613 2 [(2, 2), (1009659802380279468403, 1)]
                        (.node 3976656429941438590393 5 [(2, 3), (3, 1), (103, 1), (149, 1), (4657, 1), (71429, 1), (32456563, 1)] .leaf .leaf)
                        .leaf))
                    (.node 5302306226370307681801 11 [(2, 3), (3, 3), (5, 2), (7, 1), (13, 1), (37, 1), (73, 1), (109, 1), (36650387593, 1)]
                      (.node 4815314615204347717321 14 [(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (73, 1), (1487, 1), (2585077427327, 1)]
                        (.node 4410975230650827973711 6 [(2, 1), (3, 3), (5, 1), (59, 1), (276897377944182547, 1)] .leaf .leaf)
                        .leaf)
                      (.node 5439042183600204290159 11 [(2, 1), (137, 1), (483869, 1), (41024572597643, 1)] .leaf .leaf))))))
            (.node 702571152848515680108187 2 [(2, 1), (3, 2), (1231, 1), (128579677, 1), (246596793671, 1)]
              (.node 61676882198695257501367 5 [(2, 1), (3, 2), (251, 1), (1901, 1), (7181151156516637, 1)]
                (.node 14780386905396001067359 6 [(2, 1), (3, 2), (53, 1), (15493068035006290427, 1)]
                  (.node 8345157030988978237183 3 [(2, 1), (3, 2), (463619835054943235399, 1)]
                    (.node 6268703933840364033151 15 [(2, 1), (3, 1), (5, 2), (7, 1), (31, 1), (223, 1), (8847733, 1), (97609007, 1)]
                      (.node 6222915670543936202743 5 [(2, 1), (3, 1), (43, 1), (733, 1), (32905631896866103, 1)]
                        (.node 5704689200685129054721 21 [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8273396493948627979081 23 [(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (383, 1), (4973, 1), (1789649, 1), (141443, 1)]
                        (.node 6963303732703100243107 5 [(2, 1), (3, 1), (11701, 1), (99183883609707151, 1)] .leaf .leaf)
                        .leaf))
                    (.node 10873695808746458856101 2 [(2, 2), (5, 2), (15823, 1), (14177, 1), (84701, 1), (5722891, 1)]
                      (.node 10207850734459315133257 5 [(2, 3), (3, 1), (31, 1), (113, 1), (1163, 1), (6367, 1), (16397149913, 1)]
                        (.node 9444732965601851473921 23 [(2, 37), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14143189112952632419639 3 [(2, 1), (3, 1), (7, 1), (347, 1), (14897, 1), (65143301569421, 1)]
                        (.node 11699557817717358904481 3 [(2, 5), (5, 1), (11, 1), (19, 1), (43, 1), (257, 1), (31659321294067, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 33157029794959983067039 3 [(2, 1), (3, 2), (13, 1), (109, 1), (1571, 1), (3191, 1), (259316573843, 1)]
                    (.node 22502449819483819230971 2 [(2, 1), (5, 1), (1193, 1), (1886207025941644529, 1)]
                      (.node 19810844310673733755267 5 [(2, 1), (3, 2), (19, 1), (3550740709, 1), (16313904647, 1)]
                        (.node 15972603400715763525533 2 [(2, 2), (1805701, 1), (114823243, 1), (19259281, 1)] .leaf .leaf)
                        .leaf)
                      (.node 25349242986637720573561 7 [(2, 3), (3, 1), (5, 1), (19, 1), (47, 1), (531623, 1), (444967741667, 1)]
                        (.node 23436039308327890533011 6 [(2, 1), (5, 1), (89, 1), (233, 1), (617189, 1), (183113394257, 1)] .leaf .leaf)
                        .leaf))
                    (.node 61247104406755890799543 3 [(2, 1), (3, 1), (10207850734459315133257, 1)]
                      (.node 57912614113275649087721 6 [(2, 3), (5, 1), (83, 1), (383, 1), (4049, 1), (11248342573613, 1)]
                        (.node 43841989551245244738011 2 [(2, 1), (5, 1), (4384198955124524473801, 1)] .leaf .leaf)
                        .leaf)
                      (.node 61654440233248340616559 7 [(2, 1), (3, 2), (7, 1), (193, 1), (1394711, 1), (1817825866271, 1)] .leaf .leaf))))
                (.node 282065155759254343417177 10 [(2, 3), (3, 1), (229, 1), (19469, 1), (2636082941687449, 1)]
                  (.node 179058312604392742511009 3 [(2, 5), (17, 2), (89, 1), (217548783829838389, 1)]
                    (.node 155285743288572277679887 7 [(2, 1), (3, 1), (7, 1), (37, 2), (83, 1), (173, 1), (1049, 1), (179299534877, 1)]
                      (.node 126901141805369975317583 5 [(2, 1), (7, 2), (11, 1), (17, 1), (31, 1), (8681, 1), (145193, 1), (177223259, 1)]
                        (.node 88116165754061081804047 3 [(2, 1), (3, 2), (11, 1), (109, 1), (271, 1), (1229, 1), (2447, 1), (5009665861, 1)] .leaf .leaf)
                        .leaf)
                      (.node 178947180476089819999717 6 [(2, 2), (3, 1), (7, 2), (197, 1), (281, 1), (24379, 1), (225506518669, 1)]
                        (.node 178882900360655588845939 7 [(2, 1), (3, 4), (43, 1), (101, 1), (21283, 1), (27791, 1), (429859931, 1)] .leaf .leaf)
                        .leaf))
                    (.node 203366921720565351454609 13 [(2, 4), (3, 1), (7, 1), (605258695596920688853, 1)]
                      (.node 201487636602438195784363 3 [(2, 1), (3, 1), (7, 1), (79, 1), (2731, 1), (8191, 1), (121369, 1), (22366891, 1)]
                        (.node 199957736328435366769577 3 [(2, 3), (11, 1), (23, 1), (37, 1), (14216929, 1), (187810636613, 1)] .leaf .leaf)
                        .leaf)
                      (.node 245262248913715001137177 5 [(2, 3), (3, 1), (7, 1), (17, 1), (53, 1), (499, 1), (983, 1), (17117, 1), (192981163, 1)] .leaf .leaf)))
                  (.node 535347624791488552837151 7 [(2, 1), (5, 2), (7, 1), (97, 1), (137, 1), (331, 1), (261389, 1), (1330332599, 1)]
                    (.node 365505823711978039310711 7 [(2, 1), (5, 1), (7, 1), (43, 1), (47, 1), (2647, 1), (1174247, 1), (831221077, 1)]
                      (.node 337570547050390415041769 3 [(2, 3), (163, 1), (258873118903673631167, 1)]
                        (.node 298155615151735514647163 2 [(2, 1), (13, 1), (19, 1), (86573, 1), (6971617904258551, 1)] .leaf .leaf)
                        .leaf)
                      (.node 441621578762815304595529 11 [(2, 3), (3, 3), (19, 1), (127, 1), (1242221, 1), (682087901171, 1)]
                        (.node 378428804431424484082633 13 [(2, 3), (3, 2), (7, 1), (31, 1), (37, 1), (53, 1), (191, 1), (64666743987343, 1)] .leaf .leaf)
                        .leaf))
                    (.node 596242599987116128415063 5 [(2, 1), (37, 1), (223, 1), (36131535570665139281, 1)]
                      (.node 579760212797759093469793 13 [(2, 5), (3, 1), (67, 1), (170047, 1), (530070210027973, 1)]
                        (.node 579017791994999956106149 6 [(2, 2), (3, 7), (89, 1), (109, 1), (6199, 1), (1100639243449, 1)] .leaf .leaf)
                        .leaf)
                      (.node 604462909806215075725313 3 [(2, 40), (7, 1), (79, 1), (8191, 1), (121369, 1)] .leaf .leaf)))))
              (.node 4114641232003272535381657 10 [(2, 3), (3, 1), (7, 1), (173, 1), (1238789, 1), (114282372716711, 1)]
                (.node 2034439836951867299888617 5 [(2, 3), (3, 2), (31, 1), (641, 1), (853, 1), (1667030709539231, 1)]
                  (.node 1303614986151827435932039 6 [(2, 1), (3, 1), (19, 2), (167, 1), (3603914017261398079, 1)]
                    (.node 870035986098720987332873 3 [(2, 3), (59, 1), (109, 1), (16910977804748891839, 1)]
                      (.node 771976533522436185610159 6 [(2, 1), (3, 1), (43, 1), (2992157106676109246551, 1)]
                        (.node 715531601442622355383757 2 [(2, 2), (178882900360655588845939, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1231386428375819529861227 5 [(2, 1), (19, 1), (31728297889, 1), (1021325068343, 1)]
                        (.node 1155685395246619182673033 5 [(2, 3), (3, 2), (19, 2), (47, 1), (67, 1), (257, 1), (439, 1), (1050151, 1), (119173, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1643464247728189221623609 3 [(2, 3), (17, 1), (173, 1), (110491, 1), (22541, 1), (28046273581, 1)]
                      (.node 1545284209196381562324047 5 [(2, 1), (31, 1), (12172881349, 1), (2047497066917, 1)]
                        (.node 1425343275103126327372769 3 [(2, 5), (17, 1), (43, 1), (277, 1), (219974503780354777, 1)] .leaf .leaf)
                        .leaf)
                      (.node 1721706875338699386719887 3 [(2, 1), (3, 1), (307, 1), (133212733, 1), (7016553637451, 1)] .leaf .leaf)))
                  (.node 2912235565869917048636513 3 [(2, 5), (11, 1), (8273396493948627979081, 1)]
                    (.node 2175164223297481396248733 5 [(2, 2), (3, 2), (367, 1), (9277, 1), (34061, 1), (521024967913, 1)]
                      (.node 2077756847362348863128179 3 [(2, 1), (3, 1), (29, 1), (109, 1), (21427369, 1), (5112697847507, 1)]
                        (.node 2048568835297380486760231 6 [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (29527, 1), (6781965931002463, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2741672362528725535068727 3 [(2, 1), (3, 1), (7, 2), (61, 1), (337, 1), (70687, 1), (6417545220131, 1)]
                        (.node 2319040851191036373879173 2 [(2, 2), (579760212797759093469793, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3857194764289141165278097 5 [(2, 4), (3, 1), (23, 1), (313, 1), (2038470263, 1), (5475878171, 1)]
                      (.node 3042645634792541312037847 5 [(2, 1), (3, 2), (7, 1), (19, 1), (23, 2), (7823, 1), (307113018359177, 1)]
                        (.node 3024005175772370113560701 2 [(2, 2), (5, 2), (31, 1), (1597, 1), (462437, 1), (1320879941273, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3930642404161115957412877 5 [(2, 2), (3, 2), (71, 1), (747619, 1), (1020797, 1), (2015036747, 1)] .leaf .leaf))))
                (.node 24603082194092131329416447 5 [(2, 1), (7, 2), (17, 1), (552961433, 1), (7097723, 1), (3762709, 1)]
                  (.node 9263718402269234227321909 2 [(2, 2), (3, 1), (771976533522436185610159, 1)]
                    (.node 5346950541323960232319657 5 [(2, 3), (3, 1), (7, 1), (11, 1), (13, 1), (19, 1), (11714054676297299701, 1)]
                      (.node 5282364980404051013275727 5 [(2, 1), (31, 1), (53970481, 1), (1578630273237833, 1)]
                        (.node 4868122671322098041565641 7 [(2, 3), (5, 1), (317, 1), (383921346318777448073, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8235109336690846723986161 15 [(2, 4), (5, 1), (17, 1), (71, 1), (149, 1), (572381836983566689, 1)]
                        (.node 7289088383388253664437433 3 [(2, 3), (7, 1), (59, 1), (151, 1), (1123, 1), (13009975360894471, 1)] .leaf .leaf)
                        .leaf))
                    (.node 13842607235828485645766393 3 [(2, 3), (97, 1), (1297, 1), (13753593975618284111, 1)]
                      (.node 12070396178249893039969681 13 [(2, 4), (3, 1), (5, 1), (251, 1), (200371782507468343957, 1)]
                        (.node 11053036065049294753459639 13 [(2, 1), (3, 2), (7, 1), (11, 1), (43, 1), (53, 1), (97, 1), (127, 1), (337, 1), (5419, 1), (155542661, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14537531388669545551356601 17 [(2, 3), (3, 1), (5, 2), (7, 1), (11, 1), (149, 1), (337, 1), (6266607881881861, 1)] .leaf .leaf)))
                  (.node 120226360536848498024035943 5 [(2, 1), (37, 1), (53, 1), (263, 1), (196853879, 1), (592096352443, 1)]
                    (.node 75582488424179347083438319 6 [(2, 1), (3, 2), (17, 1), (67, 1), (853, 1), (5399, 1), (800502326409847, 1)]
                      (.node 40122362455616221971122353 13 [(2, 4), (3, 1), (7, 1), (127, 1), (293, 1), (1193, 1), (5449, 1), (493649414941, 1)]
                        (.node 26012211786441160350193369 19 [(2, 3), (3, 2), (7, 3), (93630827, 1), (11249463358879, 1)] .leaf .leaf)
                        .leaf)
                      (.node 91253049030627920515242731 2 [(2, 1), (5, 1), (7, 1), (1303614986151827435932039, 1)]
                        (.node 84777200971880470221268517 2 [(2, 2), (13, 1), (46532196509, 1), (35036617873937, 1)] .leaf .leaf)
                        .leaf))
                    (.node 202251981553113810728084071 3 [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (149, 1), (691, 1), (251257, 1), (764248624543, 1)]
                      (.node 151486069251772822494446087 5 [(2, 1), (37993, 1), (1993604996338441587851, 1)]
                        (.node 123794003928545064364330189 6 [(2, 2), (3, 2), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1), (2932031007403, 1)] .leaf .leaf)
                        .leaf)
                      (.node 207617485544258392970753527 5 [(2, 1), (3, 3), (7, 1), (43, 1), (109, 1), (3449, 1), (376889, 1), (90150993481, 1)] .leaf .leaf)))))))
          (.node 370906580744492785430299503112990447 3 [(2, 1), (3, 1), (17, 1), (359, 1), (2081, 1), (6551, 1), (11281382159, 1), (65860940399843, 1)]
            (.node 2647649373910205158468946067671 7 [(2, 1), (5, 1), (7, 2), (137, 1), (311, 1), (2551, 1), (1042333, 1), (47694301068643, 1)]
              (.node 18526238646011086732742614043 5 [(2, 1), (11, 1), (13, 2), (162716683, 1), (30622862629195693, 1)]
                (.node 4618440943201902735074770153 5 [(2, 3), (3, 1), (7, 1), (11, 1), (23, 2), (19917467, 1), (197773, 1), (1199324341, 1)]
                  (.node 394595528836497242346542963 2 [(2, 1), (8415376231, 1), (23444913097462751, 1)]
                    (.node 320021624768405574452943847 6 [(2, 1), (3, 1), (11, 1), (17, 1), (113, 2), (1697, 1), (13162783545108451, 1)]
                      (.node 297927289744047764444862191 7 [(2, 1), (5, 1), (7, 3), (43, 1), (3527, 1), (9497, 1), (60305345859049, 1)]
                        (.node 291280009243618888211558641 17 [(2, 4), (3, 1), (5, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)] .leaf .leaf)
                        .leaf)
                      (.node 389054686774116311763206347 2 [(2, 1), (3, 3), (139, 1), (1523, 1), (34033153146917030767, 1)]
                        (.node 335969960117979661431004109 2 [(2, 2), (107, 1), (163, 1), (2837, 1), (1697499826637332231, 1)] .leaf .leaf)
                        .leaf))
                    (.node 999802854724715300883845411 6 [(2, 1), (5, 1), (7, 1), (29, 1), (35521, 1), (180689251, 1), (76736296157, 1)]
                      (.node 618970019642690137449562111 3 [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)]
                        (.node 595536216624426920959058177 3 [(2, 8), (13, 1), (178947180476089819999717, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4475130366518102084427698737 22 [(2, 4), (3, 1), (7, 1), (17, 1), (53, 1), (89, 1), (251, 1), (331, 1), (4079, 1), (490112970341, 1)]
                        (.node 1187213871820556187258341513 3 [(2, 3), (2423, 1), (61247104406755890799543, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 7984559573504259856359124657 5 [(2, 4), (3, 1), (11, 1), (103, 1), (149, 1), (9376643, 1), (105086316320387, 1)]
                    (.node 5702451577639775545838643151 3 [(2, 1), (3, 1), (5, 2), (11, 1), (17, 1), (1163, 1), (1471, 1), (5197, 1), (43793, 1), (522130351, 1)]
                      (.node 5363471918312084629812785447 5 [(2, 1), (109, 1), (24603082194092131329416447, 1)]
                        (.node 5272122424631112473919174709 6 [(2, 2), (3, 1), (577, 1), (756209897, 1), (1006899372850711, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7334309359646255843738725819 2 [(2, 1), (3, 1), (13, 1), (107, 1), (8731, 1), (359291, 1), (280137028286873, 1)]
                        (.node 7248808599285760001152755641 6 [(2, 3), (5, 1), (17, 1), (37, 1), (317, 1), (709, 1), (1049, 1), (21292589, 1), (57391363, 1)] .leaf .leaf)
                        .leaf))
                    (.node 11245537062927948898279054231 3 [(2, 1), (3, 1), (5, 1), (13, 1), (6637, 1), (7872521, 1), (30532883, 1), (18074327, 1)]
                      (.node 11054184582797800455736061107 3 [(2, 1), (3, 1), (7, 1), (11, 2), (2175164223297481396248733, 1)]
                        (.node 10251340779834444700957776169 7 [(2, 3), (3, 1), (103, 1), (809, 1), (218083, 1), (23505087377168227, 1)] .leaf .leaf)
                        .leaf)
                      (.node 14732265321145317331353282383 5 [(2, 1), (61, 1), (193, 1), (1357028363, 1), (461066392337209, 1)] .leaf .leaf))))
                (.node 123876132205208335762278423601 7 [(2, 4), (3, 3), (5, 2), (139, 1), (4285651, 1), (19254501516307153, 1)]
                  (.node 84115747449047881488635567801 3 [(2, 3), (5, 2), (107, 1), (3930642404161115957412877, 1)]
                    (.node 37201708625305146303973352041 19 [(2, 3), (3, 2), (5, 1), (7, 1), (29, 1), (61, 1), (8345157030988978237183, 1)]
                      (.node 35616416154616685617750245391 33 [(2, 1), (3, 1), (5, 1), (1187213871820556187258341513, 1)]
                        (.node 20795850189963808130797677703 6 [(2, 1), (3, 2), (7, 1), (23, 1), (361223, 1), (440753, 1), (1574029, 1), (28634849, 1)] .leaf .leaf)
                        .leaf)
                      (.node 82280195167144119832390568177 3 [(2, 4), (13, 1), (17, 1), (29, 1), (71, 1), (89, 1), (580231, 1), (218844570055711, 1)]
                        (.node 78919881726271091143763623681 47 [(2, 8), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)] .leaf .leaf)
                        .leaf))
                    (.node 105826333398380081580630135569 3 [(2, 4), (131, 1), (179, 1), (282065155759254343417177, 1)]
                      (.node 84179842077657862011867889681 29 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (241, 1), (257, 1), (6619, 1), (184349833435309, 1)]
                        (.node 84159375948762099254554456081 83 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (257, 1), (421, 1), (673, 1), (859, 1), (137089, 1), (90841, 1)] .leaf .leaf)
                        .leaf)
                      (.node 106788290443848295284382097033 5 [(2, 3), (7, 1), (19, 2), (5282364980404051013275727, 1)] .leaf .leaf)))
                  (.node 258642397682386324202806329643 2 [(2, 1), (3, 1), (73, 1), (13469, 1), (43841989551245244738011, 1)]
                    (.node 180442244586967378942555625699 2 [(2, 1), (13, 2), (19, 1), (1901, 1), (14780386905396001067359, 1)]
                      (.node 172768293618482115228229856003 2 [(2, 1), (13, 2), (11491, 1), (1730357, 1), (25707142489064167, 1)]
                        (.node 134304196845099262572814573351 29 [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (298155615151735514647163, 1)] .leaf .leaf)
                        .leaf)
                      (.node 211652666796760163161260271139 2 [(2, 1), (105826333398380081580630135569, 1)]
                        (.node 182331128681207781784391813611 13 [(2, 1), (3, 1), (5, 1), (127, 1), (131, 1), (809, 1), (51893, 1), (8701762963394723, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1786393878363164227858270210279 3 [(2, 1), (3, 3), (11, 2), (273399736511044418098908817, 1)]
                      (.node 845100400152152934331135470251 6 [(2, 1), (5, 3), (11, 1), (31, 1), (41, 1), (101, 1), (251, 1), (601, 1), (1801, 1), (4051, 1), (8101, 1), (268501, 1)]
                        (.node 629288275613239038714753119371 2 [(2, 1), (3, 1), (5, 1), (58471012932973, 1), (358746578887223, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2466896049526913628624843972851 2 [(2, 1), (5, 2), (7, 1), (82626886369, 1), (85302432863597879, 1)] .leaf .leaf)))))
              (.node 163537220852725398851434325720959 3 [(2, 1), (3, 4), (7, 1), (19, 1), (23, 1), (73, 1), (252313, 1), (77555939, 1), (231017337191, 1)]
                (.node 24124332437713924084267316537353 5 [(2, 3), (3, 1), (13, 1), (89, 1), (283330547, 1), (3066318786106354837, 1)]
                  (.node 6571488660028563369332066154149 2 [(2, 2), (79, 1), (20795850189963808130797677703, 1)]
                    (.node 3340762283952395329506327023033 3 [(2, 3), (11, 2), (13, 2), (47, 1), (79, 1), (229, 1), (1033, 1), (23249989386455731, 1)]
                      (.node 3084455274061182239187540070069 2 [(2, 2), (3, 1), (41, 1), (4057, 1), (1545284209196381562324047, 1)]
                        (.node 2974602545345365208147258362099 2 [(2, 1), (3, 2), (11, 1), (163, 1), (175673, 1), (188519, 1), (2783017936080671, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3655725065508797181674078959681 14 [(2, 6), (3, 1), (5, 1), (13, 1), (41, 1), (747529, 1), (9557560127332364219, 1)]
                        (.node 3459220582653043210891821446749 2 [(2, 2), (3, 6), (13, 1), (91253049030627920515242731, 1)] .leaf .leaf)
                        .leaf))
                    (.node 10873484624742299892727046671997 2 [(2, 2), (37, 1), (166363, 1), (441621578762815304595529, 1)]
                      (.node 9839479574671459268628326724077 2 [(2, 2), (101, 1), (294634721, 1), (8535444661, 1), (9684577699, 1)]
                        (.node 8889432124593512497963252165417 11 [(2, 3), (3, 2), (7, 1), (13, 1), (17, 1), (1423637, 1), (19473427, 1), (2878787143801, 1)] .leaf .leaf)
                        .leaf)
                      (.node 19177458387940268116349766612211 10 [(2, 1), (3, 2), (5, 1), (19, 1), (3771755884709, 1), (2973386478067139, 1)] .leaf .leaf)))
                  (.node 50834050824100779677306460621499 10 [(2, 1), (3, 1), (11, 2), (47, 1), (151, 1), (316831753783, 1), (31139711994473, 1)]
                    (.node 34720396273212657799920861294559 3 [(2, 1), (3, 3), (41, 1), (67, 1), (79, 1), (349, 1), (2971, 1), (38317, 1), (3393367, 1), (21976309, 1)]
                      (.node 29728307155963706810228435378401 23 [(2, 5), (3, 2), (5, 2), (7, 1), (19, 1), (3361, 1), (11329, 1), (3163739, 1), (257706459649, 1)]
                        (.node 27088340638164683556559755888509 3 [(2, 2), (11, 1), (29, 1), (29669, 1), (715531601442622355383757, 1)] .leaf .leaf)
                        .leaf)
                      (.node 44667711762797798403039426178361 21 [(2, 3), (5, 1), (11, 1), (23, 1), (251, 1), (307, 1), (370879, 1), (148125737, 1), (1042649473, 1)]
                        (.node 36450568206770608791178096385783 5 [(2, 1), (19, 2), (7779588776101, 1), (6489488453170631, 1)] .leaf .leaf)
                        .leaf))
                    (.node 94455684953484563055991838558081 3 [(2, 7), (5, 1), (19, 1), (263, 1), (677, 1), (18061, 1), (2415507092167373383, 1)]
                      (.node 87449423397425857942678833145441 29 [(2, 5), (3, 1), (5, 1), (13, 1), (67, 1), (1559, 1), (4027, 1), (15053, 1), (1681973, 1), (1315914679, 1)]
                        (.node 79290322727268118878058893040747 3 [(2, 1), (3, 2), (7, 1), (629288275613239038714753119371, 1)] .leaf .leaf)
                        .leaf)
                      (.node 162259276829213363391578010288127 3 [(2, 1), (3, 1), (107, 1), (6361, 1), (69431, 1), (20394401, 1), (28059810762433, 1)] .leaf .leaf))))
                (.node 2927455476800301964116805545194017 5 [(2, 5), (3, 1), (23, 1), (353, 1), (603563, 1), (6222915670543936202743, 1)]
                  (.node 790213628135575388966168143142483 2 [(2, 1), (70431197, 1), (146953205551, 1), (38174238830803, 1)]
                    (.node 603681734184069586580090396931991 21 [(2, 1), (3, 1), (5, 1), (61, 1), (34487, 1), (54631, 1), (195593, 1), (24169109, 1), (37038077, 1)]
                      (.node 443986517867884505878629378943727 7 [(2, 1), (13, 1), (41, 1), (79, 1), (5272122424631112473919174709, 1)]
                        (.node 246256895743988861950613659603447 3 [(2, 1), (3, 1), (14061144619, 1), (2918881575392712130939, 1)] .leaf .leaf)
                        .leaf)
                      (.node 773374058281323482198351276421049 7 [(2, 3), (3, 1), (757, 1), (14153, 1), (805327, 1), (3734751518347897231, 1)]
                        (.node 770331882906061372919508154795663 12 [(2, 1), (3, 1), (23, 1), (3677, 1), (5325712219, 1), (285054211381848373, 1)] .leaf .leaf)
                        .leaf))
                    (.node 1282816117617265060453496956212169 7 [(2, 3), (3, 1), (13, 1), (19, 1), (101, 1), (4478777, 1), (478382627491156742953, 1)]
                      (.node 1170711644777651877659556633665719 3 [(2, 1), (3, 1), (7, 1), (97, 1), (45216517, 1), (16215900691, 1), (391913958481, 1)]
                        (.node 950730248890788022133396044477987 2 [(2, 1), (3, 1), (349, 1), (1021, 1), (20407993, 1), (21789867820690116923, 1)] .leaf .leaf)
                        .leaf)
                      (.node 2679895157783862814690027494144991 11 [(2, 1), (3, 1), (5, 1), (29, 1), (43, 1), (113, 1), (127, 1), (257219, 1), (19406395852130482331, 1)] .leaf .leaf)))
                  (.node 51542639524661795300074174250365699 3 [(2, 1), (3, 1), (7, 1), (11, 1), (139, 1), (2063, 1), (389054686774116311763206347, 1)]
                    (.node 4982397651178256151338302204762057 5 [(2, 3), (3, 1), (7, 1), (11, 1), (263, 1), (10251340779834444700957776169, 1)]
                      (.node 4760137992283599860814226997712217 30 [(2, 3), (3, 1), (7, 1), (11, 1), (53, 1), (113, 1), (94561, 1), (20543143, 1), (221403415961311, 1)]
                        (.node 4377829335516737914555053958986007 5 [(2, 1), (3, 1), (47, 1), (253567, 1), (2293751, 1), (811039, 1), (32910082955041, 1)] .leaf .leaf)
                        .leaf)
                      (.node 23201221748439704465950538292631471 3 [(2, 1), (3, 1), (5, 1), (773374058281323482198351276421049, 1)]
                        (.node 12243864122465612155106392056552353 3 [(2, 5), (13, 1), (41, 1), (582971, 1), (1231386428375819529861227, 1)] .leaf .leaf)
                        .leaf))
                    (.node 114533597375420051503868037892148147 2 [(2, 1), (57266798687710025751934018946074073, 1)]
                      (.node 73202300395158005845473537146974751 11 [(2, 1), (5, 3), (47, 1), (586367, 1), (22184593, 1), (478923200546706907, 1)]
                        (.node 57266798687710025751934018946074073 3 [(2, 3), (7901, 1), (1289557, 1), (702571152848515680108187, 1)] .leaf .leaf)
                        .leaf)
                      (.node 161135893658601063335775999629882191 3 [(2, 1), (3, 1), (5, 1), (7, 1), (59, 1), (337, 1), (19273, 1), (36643, 1), (54645039065690608247, 1)] .leaf .leaf))))))
            (.node 7110008717824458123105014279253754096863768062879 7 [(2, 1), (13, 2), (239, 1), (546214519, 1), (161135893658601063335775999629882191, 1)]
              (.node 275509565477848842604777623828011666349761 3 [(2, 6), (5, 1), (11, 1), (9767, 1), (1150846739177, 1), (6963303732703100243107, 1)]
                (.node 170141183460469231731687303715884105727 43 [(2, 1), (3, 3), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (649657, 1), (92737, 1), (77158673929, 1)]
                  (.node 11348055580883272011090856053175361113 5 [(2, 3), (3, 4), (7, 1), (29, 1), (569479, 1), (151486069251772822494446087, 1)]
                    (.node 553257939931590624501532668312914957 2 [(2, 2), (7, 1), (47, 2), (78610603, 1), (10061955341, 1), (11308640419211, 1)]
                      (.node 458758790746322019860847734255209067 2 [(2, 1), (11, 1), (79, 1), (107, 1), (2466896049526913628624843972851, 1)]
                        (.node 383725126655170964501315730676446647 5 [(2, 1), (13, 1), (103, 1), (263, 1), (1021, 1), (22769, 1), (23436039308327890533011, 1)] .leaf .leaf)
                        .leaf)
                      (.node 10350794431055162386718619237468234569 3 [(2, 3), (37, 1), (131, 1), (64875199, 1), (4114641232003272535381657, 1)]
                        (.node 7923871097285295625344647665764672671 11 [(2, 1), (5, 1), (181, 1), (4377829335516737914555053958986007, 1)] .leaf .leaf)
                        .leaf))
                    (.node 36614110124735294634435619027766763481 13 [(2, 3), (3, 1), (5, 1), (53, 1), (503, 1), (1315884335291, 1), (8697724869885745541, 1)]
                      (.node 31133636305610209482201109050392404721 3 [(2, 4), (5, 1), (167, 1), (277, 1), (2971, 1), (351856975891, 1), (8047756046738641, 1)]
                        (.node 19303416494701834115670847859469383873 3 [(2, 6), (13, 1), (23201221748439704465950538292631471, 1)] .leaf .leaf)
                        .leaf)
                      (.node 100361196281293745682520861860411315001 17 [(2, 3), (3, 2), (5, 4), (7, 1), (11, 1), (359, 1), (24200861, 1), (120444451, 1), (27679008444859, 1)]
                        (.node 56713727820156410577229101238628035243 3 [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (649657, 1), (92737, 1), (77158673929, 1)] .leaf .leaf)
                        .leaf)))
                  (.node 4074891477354886815033308087379995347151 7 [(2, 1), (5, 2), (11, 1), (19, 1), (79, 1), (39839, 1), (773228936539, 1), (160234540187544653, 1)]
                    (.node 467795120187583723534280000348743236593 3 [(2, 4), (229, 1), (27644251, 1), (4618440943201902735074770153, 1)]
                      (.node 374550598501810936581776630096313181393 5 [(2, 4), (3, 1), (7, 1), (257, 1), (3433, 1), (6247, 1), (202251981553113810728084071, 1)]
                        (.node 330643834936247066639951011671532197217 5 [(2, 5), (3, 2), (47, 1), (613, 1), (195942793, 1), (203366921720565351454609, 1)] .leaf .leaf)
                        .leaf)
                      (.node 3803773132494907451218768884972990426761 3 [(2, 3), (5, 1), (17, 1), (378167, 1), (537919, 1), (16583201, 1), (57140821, 1), (29019527729, 1)]
                        (.node 3593875704495823757388199894268773153439 7 [(2, 1), (37, 1), (211, 1), (15516038269, 1), (1390328121389, 1), (10669663641337, 1)] .leaf .leaf)
                        .leaf))
                    (.node 8103467492759792327149800361564410265219 7 [(2, 1), (3, 2), (7, 2), (23, 1), (89, 1), (683, 1), (6571488660028563369332066154149, 1)]
                      (.node 7521737478732572053581227840017636545169 19 [(2, 4), (3, 1), (17, 1), (103, 1), (138241, 1), (59535601, 1), (10873695808746458856101, 1)]
                        (.node 6955979459776540052280934851589652278783 5 [(2, 1), (3, 1), (229, 1), (277, 1), (70663, 1), (258642397682386324202806329643, 1)] .leaf .leaf)
                        .leaf)
                      (.node 8241594690167137359552274418432855740327 3 [(2, 1), (3, 1), (83, 1), (41940127849, 1), (394595528836497242346542963, 1)] .leaf .leaf))))
                (.node 9950836221215529398716090294047637975349771069 2 [(2, 2), (1766399, 1), (143132629, 1), (9839479574671459268628326724077, 1)]
                  (.node 17810163630112624579342811733978085990447907 5 [(2, 1), (181, 1), (412987, 1), (27767099, 1), (152963347, 1), (28048204893115722583, 1)]
                    (.node 4347868190665879373495950562775707707143803 5 [(2, 1), (73, 1), (179, 1), (48094147, 1), (3459220582653043210891821446749, 1)]
                      (.node 1032670816743843860998850056278950666491537 5 [(2, 4), (3, 1), (11, 1), (17, 1), (433, 1), (28681761413, 1), (9263718402269234227321909, 1)]
                        (.node 364371848053973128400380293624417256758401 3 [(2, 7), (5, 2), (7, 1), (61, 1), (36358649, 1), (7334309359646255843738725819, 1)] .leaf .leaf)
                        .leaf)
                      (.node 13331522248254961474085623235205659621078969 3 [(2, 3), (2539, 1), (465317, 1), (214426069275409, 1), (6578101192177164913, 1)]
                        (.node 6298548479472084368363113913742052319337703 3 [(2, 1), (3, 2), (389, 1), (1124603, 1), (344913929, 1), (2319040851191036373879173, 1)] .leaf .leaf)
                        .leaf))
                    (.node 88933936781827038585290501052663704749595737 5 [(2, 3), (3, 3), (25777337511949012037, 1), (15972603400715763525533, 1)]
                      (.node 79638304766856507377778616296087448490695649 3 [(2, 5), (11, 1), (37, 1), (167, 1), (211932277, 1), (172768293618482115228229856003, 1)]
                        (.node 20988936657440586486151264256610222593863921 17 [(2, 4), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (97, 1), (109, 1), (241, 1), (257, 1), (433, 1), (577, 1), (673, 1), (38737, 1), (487824887233, 1)] .leaf .leaf)
                        .leaf)
                      (.node 335694389427634954071771421573041823051433281 7 [(2, 6), (3, 1), (5, 1), (11, 2), (239, 1), (9511, 1), (3784103, 1), (335969960117979661431004109, 1)] .leaf .leaf)))
                  (.node 252359902034571016856214298851708529738525821631 3 [(2, 1), (3, 1), (5, 1), (7, 2), (19, 1), (174281, 1), (1455623821, 1), (35616416154616685617750245391, 1)]
                    (.node 83269018463382699095374693365201033272890528771 2 [(2, 1), (3, 1), (5, 1), (29052707, 1), (32117863, 1), (2974602545345365208147258362099, 1)]
                      (.node 26693012026551688286164949958620483258358551879 7 [(2, 1), (179, 1), (313, 1), (1803127, 1), (1746139, 1), (76463538759241, 1), (989488373332309, 1)]
                        (.node 20336952491372732458100553842885784919705927999 3 [(2, 1), (3, 1), (7, 1), (43, 1), (149, 1), (70271, 1), (39703, 1), (27088340638164683556559755888509, 1)] .leaf .leaf)
                        .leaf)
                      (.node 221460905808084906135713851725072681691413031361 3 [(2, 6), (5, 1), (20963, 1), (71963, 1), (458758790746322019860847734255209067, 1)]
                        (.node 170886618823141738081830950807292771648313599433 5 [(2, 3), (3, 5), (11, 1), (24169, 1), (330643834936247066639951011671532197217, 1)] .leaf .leaf)
                        .leaf))
                    (.node 4208294233956797425130919816599881666210245073061 3 [(2, 2), (5, 1), (23, 1), (211, 1), (311, 1), (12397246021361, 1), (11245537062927948898279054231, 1)]
                      (.node 1489459109360039866456940197095433721664951999121 19 [(2, 4), (3, 1), (5, 1), (7, 1), (41, 1), (163, 1), (179, 1), (643, 1), (919, 1), (43399, 1), (1071379, 1), (23262667, 1), (1159540629640123, 1)]
                        (.node 1444211137344578755413561460184550803276100931567 5 [(2, 1), (3, 1), (11, 2), (31, 1), (8681, 1), (705202961, 1), (32847181793, 1), (319117321313058250547, 1)] .leaf .leaf)
                        .leaf)
                      (.node 4884164093883941177660049098586324302977543600799 7 [(2, 1), (7, 1), (199, 1), (433, 1), (63691, 1), (66863, 1), (950730248890788022133396044477987, 1)] .leaf .leaf)))))
              (.node 1512768222413735255864403005264105839324374778520631853993 7 [(2, 3), (3, 1), (101, 1), (20267020547, 1), (2118162155167601489, 1), (14537531388669545551356601, 1)]
                (.node 31597393499352550533461325194495505057616241965630051 2 [(2, 1), (3, 1), (5, 2), (659, 1), (23977, 1), (13331522248254961474085623235205659621078969, 1)]
                  (.node 450122470065779747569067591270642666322821996987747 2 [(2, 1), (7, 1), (13, 1), (29401, 1), (106451721241, 1), (790213628135575388966168143142483, 1)]
                    (.node 62357403192785191176690552862561408838653121833643 5 [(2, 1), (167, 1), (499, 1), (1163, 1), (2657, 1), (155377, 1), (13455809771, 1), (57912614113275649087721, 1)]
                      (.node 9815639231755686605031317440031161584572466128599 3 [(2, 1), (3, 1), (317, 1), (5473694741, 1), (3182019260940647, 1), (296295255425199065887, 1)]
                        (.node 8578664669438047022041353464862076886559517385353 7 [(2, 3), (3, 2), (31, 1), (353473416091363, 1), (10873484624742299892727046671997, 1)] .leaf .leaf)
                        .leaf)
                      (.node 328017025014102923449988663752960080886511412965881 23 [(2, 3), (3, 2), (5, 1), (7, 2), (13, 1), (29, 1), (43, 1), (107, 1), (113, 1), (127, 1), (337, 1), (1429, 1), (5419, 1), (14449, 1), (19810844310673733755267, 1)]
                        (.node 210516800089955301807292488792588188869650399862249 39 [(2, 3), (3, 2), (107, 1), (661, 1), (827, 1), (4289, 1), (84503175330834551, 1), (137922284516094801839, 1)] .leaf .leaf)
                        .leaf))
                    (.node 3320934994356628805321733520790947608989420068445023 3 [(2, 1), (3, 1), (17, 2), (23, 1), (83269018463382699095374693365201033272890528771, 1)]
                      (.node 1729586057112292441473210838016372059864829552367799 3 [(2, 1), (3, 2), (11, 1), (17, 1), (131, 1), (1147621, 1), (445789, 1), (340721180537, 1), (22502449819483819230971, 1)]
                        (.node 1524477726651121335722175037012332319673651777572049 3 [(2, 4), (13, 1), (6555443, 1), (63445607, 1), (5827356881, 1), (3024005175772370113560701, 1)] .leaf .leaf)
                        .leaf)
                      (.node 7992177738205979626491506950867720953545660121688631 7 [(2, 1), (5, 1), (7, 1), (71, 1), (227, 1), (89343446586991, 1), (79290322727268118878058893040747, 1)] .leaf .leaf)))
                  (.node 21234370960880098806027750185552713706866970578963970119 15 [(2, 1), (3, 1), (7, 1), (17, 1), (37, 1), (191, 1), (4208294233956797425130919816599881666210245073061, 1)]
                    (.node 585938538228697659132042653540557810857773837273303717 2 [(2, 2), (17, 1), (37, 1), (81937, 1), (1650829244749724346779, 1), (1721706875338699386719887, 1)]
                      (.node 192885174091227010763880464843388499197750316600779431 13 [(2, 1), (5, 1), (9601, 1), (631568963, 1), (17628825439, 1), (180442244586967378942555625699, 1)]
                        (.node 162383614111595675973306320509614573241829932932497191 6 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (23, 1), (89, 1), (251, 1), (683, 1), (4273, 1), (19303416494701834115670847859469383873, 1)] .leaf .leaf)
                        .leaf)
                      (.node 15240167076536751024694444599422873325979053977669207503 3 [(2, 1), (3, 1), (43, 1), (523, 1), (1973971, 1), (103418899, 1), (553257939931590624501532668312914957, 1)]
                        (.node 2365454398418399772605086209214363458552839866247069233 23 [(2, 4), (3, 1), (13, 2), (17, 1), (37, 1), (89, 1), (827, 1), (6298548479472084368363113913742052319337703, 1)] .leaf .leaf)
                        .leaf))
                    (.node 116868129879077600270344856324766260085066532853492178431 11 [(2, 1), (5, 1), (29, 1), (233, 1), (1729586057112292441473210838016372059864829552367799, 1)]
                      (.node 112177476474470525577861298937835338545723093134076373561 3 [(2, 3), (5, 1), (37, 1), (307, 1), (2912235565869917048636513, 1), (84777200971880470221268517, 1)]
                        (.node 26828803997912886929710867041891989490486893845712448833 3 [(2, 6), (197, 1), (433, 1), (1193, 1), (1579, 1), (5875906277, 1), (443986517867884505878629378943727, 1)] .leaf .leaf)
                        .leaf)
                      (.node 294803681348959296477194164064643062187559537539328375831 3 [(2, 1), (3, 1), (5, 1), (311, 1), (31597393499352550533461325194495505057616241965630051, 1)] .leaf .leaf))))
                (.node 160619474372352289412737508720216839225805656328990879953332340439 7 [(2, 1), (241, 1), (21221, 1), (26012211786441160350193369, 1), (603681734184069586580090396931991, 1)]
                  (.node 51954390877748655744256192963206220919272895548843817842228913 3 [(2, 4), (7, 1), (19, 1), (29, 1), (41, 1), (179281665283977038513, 1), (114533597375420051503868037892148147, 1)]
                    (.node 25811221179243952186920238827413131290368483933428434308863 5 [(2, 1), (3, 2), (19, 2), (1146511, 1), (645958486613366513207, 1), (5363471918312084629812785447, 1)]
                      (.node 9934018379230425610659608142885693781941091888647157503817 5 [(2, 3), (3, 1), (7, 1), (47, 1), (5981, 1), (21139, 1), (9950836221215529398716090294047637975349771069, 1)]
                        (.node 4613679391936953610429590532014122532260339739644049093601 7 [(2, 5), (3, 1), (5, 2), (13, 1), (97, 1), (1524477726651121335722175037012332319673651777572049, 1)] .leaf .leaf)
                        .leaf)
                      (.node 18555393648630683868229284313709360336855095474246691696225599 3 [(2, 1), (3, 1), (89, 1), (349, 1), (1499, 1), (17461729203227, 1), (3803773132494907451218768884972990426761, 1)]
                        (.node 1269639828454588763972435091645259869185718465075550865591017 13 [(2, 3), (3, 2), (11, 1), (17, 1), (19, 1), (39343, 1), (66373, 1), (26443799, 1), (49799759167, 1), (3544997164987, 1), (407124212025029, 1)] .leaf .leaf)
                        .leaf))
                    (.node 9609322039095554268277107484843200218262250152281700954275029793 3 [(2, 5), (11, 1), (29, 1), (5857, 1), (161314755079848809, 1), (246699183649097771, 1), (4038639209521117873613, 1)]
                      (.node 396645227028138890415611220710757921643910743103031701971222447 3 [(2, 1), (3, 2), (13, 1), (89, 1), (293, 1), (337, 1), (192885174091227010763880464843388499197750316600779431, 1)]
                        (.node 58961804474844164724814095915114338093146118248375213688557057 13 [(2, 9), (3, 1), (7, 3), (191, 1), (585938538228697659132042653540557810857773837273303717, 1)] .leaf .leaf)
                        .leaf)
                      (.node 21505409328405921060057783156144213618485460844911284448661782641 3 [(2, 4), (5, 1), (23, 1), (31, 1), (67, 1), (91591, 1), (265273, 1), (96204299, 1), (11374421551, 1), (211652666796760163161260271139, 1)] .leaf .leaf)))
                  (.node 298542624980197463613767215333569428005686468835821253721796682625551919 7 [(2, 1), (7, 1), (331, 1), (26304689, 1), (5682172949911, 1), (139741120293871777, 1), (3084455274061182239187540070069, 1)]
                    (.node 23579543011798993222850893929565870383844167873851502677311057483194673 5 [(2, 4), (3, 1), (283, 1), (2749, 1), (20707, 1), (67547, 1), (5076240679, 1), (88933936781827038585290501052663704749595737, 1)]
                      (.node 78778047326466742993612420842416198311394008068822475527239136925369 17 [(2, 3), (3, 1), (67, 1), (233, 1), (337, 1), (18251, 1), (217933, 1), (636993913286923151, 1), (246256895743988861950613659603447, 1)]
                        (.node 6725414756111955781503880188940925566051960039574573675843402666863 3 [(2, 1), (3, 1), (211, 1), (353, 1), (2521, 1), (57719, 1), (846563, 1), (205140569426098150331, 1), (595536216624426920959058177, 1)] .leaf .leaf)
                        .leaf)
                      (.node 248927757868131890277330541567820045256364273970773286542188386932989391 7 [(2, 1), (3, 1), (5, 1), (271, 1), (727183, 1), (436097, 1), (214499, 1), (450122470065779747569067591270642666322821996987747, 1)]
                        (.node 87284905765345803271973974704721461974939706536426506321457765011277461 2 [(2, 2), (3, 2), (5, 1), (263, 1), (68777, 1), (1759049, 1), (15240167076536751024694444599422873325979053977669207503, 1)] .leaf .leaf)
                        .leaf))
                    (.node 48009215293052652841860443273079338843737271906291675944391068955229998769420319 13 [(2, 1), (3, 1), (139, 1), (281, 1), (2347, 1), (87284905765345803271973974704721461974939706536426506321457765011277461, 1)]
                      (.node 68625988504811774259364670661552948915363901845035416371912463477873783063 3 [(2, 1), (3, 1), (11, 1), (103, 1), (269, 1), (487, 1), (23173, 1), (1514063, 1), (2851163551927621240379, 1), (770331882906061372919508154795663, 1)]
                        (.node 8223125624363292839815514592697905768406610797334099385507174111379292321 3 [(2, 5), (5, 1), (7, 1), (71, 1), (466942583351350662481, 1), (221460905808084906135713851725072681691413031361, 1)] .leaf .leaf)
                        .leaf)
                      (.node 20270345302545987116040069442814496729341666112096057885992643120463337596490211193 7 [(2, 3), (3, 2), (17, 1), (199, 1), (347, 1), (1259, 1), (847368419, 1), (26204717472347, 1), (8578664669438047022041353464862076886559517385353, 1)] .leaf .leaf)))))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem checked : candidates.check candidates = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem covers_exponents : allDivide candidates.value 363 = true := by
  decide +kernel

theorem wieferich_order_lower {p : ℕ} (hw : Wieferich p) : 363 < squareOrder p :=
  order_lower_aux candidates 363 checked covers_exponents hw

#print axioms wieferich_order_lower

end Erdos11
