import WordCover
open Finset Erdos11
namespace IndependentWordCheck
variable {k d p i H s : ℕ} {P S : Finset ℕ} {r : ℕ → ℕ}

def powers (k s : ℕ) := ∃ j ≤ k, ∃ e : Fin j → ℕ, (∑ i, 2^(e i)) = s
def oddPrimes (P : Finset ℕ) := ∀ q ∈ P, q.Prime ∧ Odd q
def hits (k : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ e : Fin k → ℕ, ∃ p ∈ P, (∑ i, 2^(e i)) ≡ r p [MOD p^2]
def extra (p : ℕ) := (p.Prime ∧ Odd p ∧ 2^(p-1) ≡ 1 [MOD p^2]) ∧ 100000 < p
example (hm : 0 < k) (hp : ∀ j ∈ S, k < j) :
    (∑ j ∈ S, 1 / (j : ℚ)^2) ≤ 1 / (k : ℚ) := reciprocal_squares S k hm hp
example (h : s < 2^(2*k+1)) : powers k s ∨ powers k (2^(2*k+1)-1-s) :=
  complementary_shifts k s h
example (hp : oddPrimes P) (h : hits (k+1) P r) (hi : i ≤ k) :
    hits (i+1) P r := tuple_cover_mono hp h hi
example (hp : oddPrimes P) (h : hits (k+1) P r)
    (hn : S.Nonempty) (hs : S ⊆ range H) (hw : ∀ i ∈ S, powers k i) :
    (66368 : ℚ) * S.card < 100000 * ((moreW P).card : ℚ) + H :=
  sparse_shift_count hp h hn hs hw
example (hp : oddPrimes P) (h : hits (k+1) P r) :
    ∃ W ⊆ P, (∀ q ∈ W, extra q) ∧ 66366 * 4^k < 100000 * W.card :=
  exponential_coverage_cost hp h
example : ∃ S : Finset ℕ, S ⊆ range (2^d) ∧ (∀ s ∈ S, powers k s) ∧
    S.card = ∑ j ∈ range (k+1), d.choose j :=
  sparse_block_count d k
example (hd : d ≤ 33) (hp : oddPrimes P) (h : hits (k+1) P r) :
    ∃ W ⊆ P, (∀ q ∈ W, extra q) ∧
      66368 * (∑ j ∈ range (k+1), d.choose j) < 100000 * W.card :=
  binomial_coverage_cost hd hp h
example (hp : oddPrimes P) (h : hits 5 P r) :
    ∃ W ⊆ P, (∀ q ∈ W, extra q) ∧ 31152 ≤ W.card := by
  obtain ⟨W, hs, hm, hl⟩ := binomial_coverage_cost (k := 4) (d := 33) (by decide) hp h
  have he : (∑ j ∈ range (4+1), (33:ℕ).choose j) = 46938 := by decide +kernel
  rw [he] at hl
  exact ⟨W, hs, hm, by omega⟩

end IndependentWordCheck
