module
public import Proth

/-!
# Finite obstruction lists

The entries need not be prime. One square divisor greater than one per
position is enough. The row checks also apply to two shifts.
-/

@[expose] public section
namespace Erdos11

/-- Check a consecutive list of forbidden exponents by their square divisors. -/
def blockList (n e : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => decide (1 < p) && decide (p*p ∣ n - 2^e) && blockList n (e+1) rest

theorem no_success_list {n e : ℕ} {ps : List ℕ} (h : blockList n e ps = true) :
    ∀ j : ℕ, e ≤ j → j < e + ps.length → ¬ ∃ q : ℕ, Squarefree q ∧ n = q + 2^j := by
  induction ps generalizing e with
  | nil => intros j hj hlt; simp only [List.length_nil] at hlt; omega
  | cons p tail ih =>
    simp only [blockList, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj hlt
    rw [List.length_cons] at hlt
    by_cases he : j = e
    · subst j
      rintro ⟨q,hq,hn⟩
      obtain ⟨⟨hp,hd⟩,_⟩ := h
      rw [hn, Nat.add_sub_cancel] at hd
      have he := Nat.isUnit_iff.mp (hq p hd)
      omega
    exact ih h.2 j (by omega) (by omega)

/-- Check that each row of a grid supplies at least w obstructions. -/
def blockGrid (n a w : ℕ) : List (List ℕ) → Bool
  | [] => true
  | xs :: rows => decide (w ≤ xs.length) && blockList (n-2^a) 0 xs &&
      blockGrid n (a+1) w rows

theorem no_success_grid {n e w : ℕ} {rows : List (List ℕ)}
    (h : blockGrid n e w rows = true) : ∀ a b : ℕ, e ≤ a → a < e+rows.length → b < w →
      ¬ ∃ q : ℕ, Squarefree q ∧ n = q + (2^a + 2^b) := by
  induction rows generalizing e with
  | nil => intros a b ha hlt; simp only [List.length_nil] at hlt; omega
  | cons xs tail ih =>
    simp only [blockGrid, Bool.and_eq_true, decide_eq_true_eq] at h
    intro a b ha hlt hb
    rw [List.length_cons] at hlt
    by_cases he : a = e
    · subst a
      rintro ⟨q,hq,hn⟩
      obtain ⟨⟨hw,hr⟩,_⟩ := h
      apply no_success_list hr b (by omega) (by omega)
      exact ⟨q,hq,by rw [hn,add_comm ((2:ℕ)^e),← add_assoc,Nat.add_sub_cancel]⟩
    exact ih h.2 a b (by omega) (by omega) hb

/-- Repeated squaring, with a reduction after every square. -/
def squareChain (n z : ℕ) : ℕ → ℕ
  | 0 => z % n
  | r+1 => (squareChain n z r)^2 % n

private theorem square_chain_eq (n z r : ℕ) : squareChain n z r = z^(2^r : ℕ) % n := by
  induction r with
  | zero => simp [squareChain]
  | succ r ih =>
    rw [squareChain, ih, pow_succ (2:ℕ) r, pow_mul, ← Nat.pow_mod]

theorem square_chain_prime {n z r : ℕ} (hn : 1 < n) (ho : n%2 = 1)
    (hb : n < (2^(r+1))^2) (ht : squareChain n z r = n-1) : n.Prime := by
  apply power_test_prime (z := z) (r := r) hn ho hb
  rw [Mathlib.Tactic.Primality.powMod_def, ← square_chain_eq]
  exact ht

end Erdos11

#print axioms Erdos11.no_success_list
#print axioms Erdos11.no_success_grid
#print axioms Erdos11.square_chain_prime
