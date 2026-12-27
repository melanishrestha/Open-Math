import Run

open Erdos11 Filter
namespace RunCheck

abbrev works (n j : ℕ) := ∃ m : ℕ, Squarefree m ∧ n = m + 2^j
abbrev good (n r : ℕ) := (∀ j < r, ¬ works n j) ∧ ∀ j, r ≤ j → j < 2*r → works n j

example (r : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧ good n r := paired_run_frequently r
example {r n p : ℕ} (h : good n r) (hp : p.Prime) (i j : Fin r)
    (hi : 2^i.val ≡ n [MOD p^2]) (hj : 2^j.val ≡ n [MOD p^2]) : i = j :=
  run_no_repeat h hp hi hj
example {r n : ℕ} (h : good n r) : ∃ f : Fin r → ℕ, Function.Injective f ∧
    ∀ i : Fin r, Nat.Prime (f i) ∧ 2^i.val ≡ n [MOD (f i)^2] := run_distinct_primes h
example {a d r : ℕ} (hd : 0 < d) (h : ∀ t : ℕ, ∀ j < r, ¬ works (a+d*t) j)
    (hk : ∃ t : ℕ, ∀ j, r ≤ j → j < 2*r → works (a+d*t) j) :
    (r+1).factorial^2 ≤ d := run_step hd h hk
example (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (P.card+1).factorial ≤ ∏ p ∈ P, p := factorial_prime_product P hp
example : ∃ᶠ n : ℕ in atTop, Odd n ∧ good n 0 := paired_run_frequently 0
example {a d : ℕ} (hd : 0 < d) (h : ∀ t : ℕ, ¬ works (a+d*t) 0)
    (hk : works a 1) : 4 ≤ d := by
  have bound := run_step (a := a) (d := d) (r := 1) hd
    (fun t j hj => by rw [show j = 0 by omega]; exact h t)
    ⟨0,fun j h1 h2 => by simpa [show j = 1 by omega,worksAt,works] using hk⟩
  exact bound

end RunCheck
