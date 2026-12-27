import Cover
open Filter Erdos11
variable {I : Type*} (f : I → ℕ) (P : Finset ℕ) (r c : ℕ → ℕ)
abbrev Good (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ Odd p
abbrev Hit {I : Type*} (f : I → ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :=
  ∀ i, ∃ p ∈ P, f i ≡ r p [MOD p^2]
abbrev Miss {I : Type*} (f : I → ℕ) (n : ℕ) :=
  ∀ i k, Squarefree k → n ≠ k + f i
noncomputable abbrev period (p : ℕ) := orderOf (2 : ZMod (p^2))
abbrev Classes (P : Finset ℕ) (c : ℕ → ℕ) :=
  ∀ j : ℕ, ∃ p ∈ P, j ≡ c p [MOD period p]
abbrev single (n : ℕ) := ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l
abbrev pair (n : ℕ) := ∃ k l m : ℕ, Squarefree k ∧ n = k + 2^l + 2^m
abbrev sums (ij : ℕ × ℕ) : ℕ := 2^ij.1 + 2^ij.2
example : erdos_11 = (∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l) := rfl
example (n : ℕ) : One n = single n := rfl
example (n : ℕ) : Two n = pair n := rfl
example (hp : Good P) (hc : Hit f P r) :
    let d := 4 * ∏ p ∈ P, p^2
    ∃ a < d, a ≡ 1 [MOD 4] ∧ ∀ t : ℕ, Odd (a+d*t) ∧ Miss f (a+d*t) :=
  square_cover_progression hp hc
example (hp : Good P) (hc : Hit f P r) : ∃ᶠ n in atTop, Odd n ∧ Miss f n :=
  square_cover_frequently hp hc
example (p i j : ℕ) (hp : p.Prime) (ho : Odd p) :
    2^i ≡ 2^j [MOD p^2] ↔ i ≡ j [MOD period p] :=
  pow_two_modEq_iff hp ho i j
example (hp : Good P) : Classes P c ↔
    ∀ j, 1 ≤ j → j ≤ P.lcm period → ∃ p ∈ P, j ≡ c p [MOD period p] :=
  exponent_cover_iff_period hp c
example (hp : Good P) : Hit sums P r ↔
    ∀ i j, 1 ≤ i → i ≤ P.lcm period → 1 ≤ j → j ≤ P.lcm period →
      ∃ p ∈ P, 2^i + 2^j ≡ r p [MOD p^2] :=
  two_cover_iff_period hp r
example (hp : Good P) : (∃ a, Hit (fun i : ℕ => 2^i) P a) ↔ ∃ b, Classes P b :=
  square_cover_iff_exponent_cover hp
example (hp : Good P) (hc : Classes P c) :
    ¬ (∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l) :=
  not_erdos_11_of_cover hp hc
example (hp : Good P) (hc : Hit sums P r) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ ¬ (∃ k l m : ℕ, Squarefree k ∧ n = k + 2^l + 2^m) :=
  two_cover_frequently hp hc
example (a d : ℕ) (hd : 0 < d) :
    (∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ a [MOD d]) ↔ Squarefree (Nat.gcd a d) :=
  squarefree_residue_iff a hd
example (a d : ℕ) (hd : 0 < d) :
    (∀ t, Miss f (a+d*t)) ↔ ∀ i, ∃ p : ℕ, Nat.Prime p ∧ p^2 ∣ d ∧ f i ≡ a [MOD p^2] :=
  avoids_progression_iff f a hd
example :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a+d*t) ∧ ¬ single (a+d*t)) ↔
    ∃ Q, Good Q ∧ ∃ b, Classes Q b := one_progression_iff
example :
    (∃ a d : ℕ, 0 < d ∧ ∀ t, Odd (a+d*t) ∧ ¬ pair (a+d*t)) ↔
    ∃ Q, Good Q ∧ ∃ a, Hit sums Q a := two_progression_iff
example (S : Finset ℕ) (T : ℕ) (h : T ∉ S) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k, Squarefree k ∧ n = k + T) ∧
      ∀ s ∈ S, ¬ ∃ k, Squarefree k ∧ n = k + s :=
  prescribed_shift_frequently S T h
example (L : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧
    IsLeast {i : ℕ | ∃ k, Squarefree k ∧ n = k + 2^i} L :=
  least_exponent_frequently L
example (L : ℕ) : ∃ᶠ n : ℕ in atTop, Odd n ∧
    IsLeast {m : ℕ | ∃ i j k : ℕ, max i j = m ∧ Squarefree k ∧ n = k + 2^i + 2^j} L :=
  least_max_exponent_frequently L
private theorem sixFree : Squarefree (6:ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.squarefree_two, (Nat.prime_iff.mp Nat.prime_three).squarefree⟩
example : coverPeriod ∅ = 1 := by simp [coverPeriod]
example : ¬ ExponentCover ∅ c := by intro h; simpa using h 0
example : ¬ SquareCover sums ∅ r := by intro h; simpa using h (0,0)
example : ∃ a < 4, a ≡ 1 [MOD 4] ∧ ∀ t : ℕ, Odd (a+4*t) ∧
    Avoids (fun _ : Empty => 0) (a+4*t) := by
  have h1 : OddPrimes ∅ := by simp [OddPrimes]
  have h2 : SquareCover (fun _ : Empty => 0) ∅ r := fun i => nomatch i
  simpa using square_cover_progression h1 h2
example : 0 ≡ 6 [MOD orderOf (2 : ZMod (3^2))] :=
  (pow_two_modEq_iff Nat.prime_three (by decide) 0 6).mp (by decide)
example : (2:ℕ)^2 ≡ 2^3 [MOD 2^2] ∧ ¬ ((2:ℕ)^0 ≡ 2^1 [MOD 2^2]) := by decide
example : ∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 0 [MOD 1] :=
  (squarefree_residue_iff 0 (by decide : 0 < 1)).mpr (by simp)
example : ∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 0 [MOD 6] :=
  (squarefree_residue_iff 0 (by decide : 0 < 6)).mpr (by simpa using sixFree)
example : ∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 6 [MOD 12] :=
  (squarefree_residue_iff 6 (by decide : 0 < 12)).mpr (by rw [show Nat.gcd 6 12 = 6 by decide]; exact sixFree)
example : ¬ (∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 0 [MOD 4]) := by
  rw [squarefree_residue_iff 0 (by decide : 0 < 4)]
  decide
example : Squarefree (Nat.gcd 1 0) ∧ ¬ (∃ᶠ k : ℕ in atTop, Squarefree k ∧ k ≡ 1 [MOD 0]) := by
  refine ⟨by simp, fun h => ?_⟩
  obtain ⟨k, hk, _, he⟩ := frequently_atTop.mp h 2
  simp [Nat.ModEq] at he
  omega
example : ∀ t : ℕ, Avoids (fun _ : Unit => 1) (1+4*t) :=
  (avoids_progression_iff _ 1 (by decide : 0 < 4)).mpr fun _ =>
    ⟨2, Nat.prime_two, by decide, Nat.ModEq.refl _⟩
example : ∀ t : ℕ, Avoids (fun _ : Unit => 10) (1+9*t) :=
  (avoids_progression_iff _ 1 (by decide : 0 < 9)).mpr fun _ =>
    ⟨3, Nat.prime_three, by decide, by decide⟩
example : ¬ (∀ t : ℕ, Avoids (fun _ : Unit => 12) (1+1*t)) := by
  intro h
  exact h 12 () 1 squarefree_one rfl
example : ∃ᶠ n : ℕ in atTop, Odd n ∧ Squarefree n := by
  apply (prescribed_shift_frequently ∅ 0 (by simp)).mono
  rintro n ⟨ho, ⟨k, hk, rfl⟩, _⟩
  exact ⟨ho, hk⟩
example : ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k, Squarefree k ∧ n = k + 1) ∧ ¬ Squarefree n := by
  apply (prescribed_shift_frequently {0, 2} 1 (by decide)).mono
  rintro n ⟨ho, hk, h⟩
  exact ⟨ho, hk, fun hn => h 0 (by decide) ⟨n, hn, rfl⟩⟩
example : ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k : ℕ, Squarefree k ∧ n = k + 1) :=
  (least_exponent_frequently 0).mono fun _ h => ⟨h.1, h.2.1⟩
example : ∃ᶠ n : ℕ in atTop, Odd n ∧ (∃ k : ℕ, Squarefree k ∧ n = k + 1 + 1) := by
  apply (least_max_exponent_frequently 0).mono
  rintro n ⟨ho, ⟨i, j, k, h0, hk, he⟩, _⟩
  rw [show i=0 by omega, show j=0 by omega] at he
  exact ⟨ho, k, hk, he⟩
example : ∃ᶠ n : ℕ in atTop, Odd n ∧ pair n ∧ ¬ (∃ k : ℕ, Squarefree k ∧ n = k + 1 + 1) := by
  apply (least_max_exponent_frequently 1).mono
  rintro n ⟨ho, ⟨i, j, k, _, hk, he⟩, hmin⟩
  refine ⟨ho, ⟨k, i, j, hk, he⟩, ?_⟩
  rintro ⟨l, hl, hl'⟩
  exact Nat.not_succ_le_zero 0 (hmin (show (0:ℕ) ∈ _ from ⟨0, 0, l, rfl, hl, hl'⟩))
example (hp : Good P) (hc : Hit sums P r) :
    ¬ (∀ n : ℕ, Odd n → 1 < n → ∃ k l m : ℕ, Squarefree k ∧ n = k + 2^l + 2^m) := by
  intro h
  obtain ⟨n, hn, ho, h2⟩ := frequently_atTop.mp (two_cover_frequently hp hc) 2
  exact h2 (h n ho hn)
#print axioms Erdos11.square_cover_progression
#print axioms Erdos11.square_cover_frequently
#print axioms Erdos11.pow_two_modEq_iff
#print axioms Erdos11.exponent_cover_iff_period
#print axioms Erdos11.two_cover_iff_period
#print axioms Erdos11.square_cover_iff_exponent_cover
#print axioms Erdos11.not_erdos_11_of_cover
#print axioms Erdos11.two_cover_frequently
#print axioms Erdos11.squarefree_residue_iff
#print axioms Erdos11.avoids_progression_iff
#print axioms Erdos11.one_progression_iff
#print axioms Erdos11.two_progression_iff
#print axioms Erdos11.prescribed_shift_frequently
#print axioms Erdos11.least_exponent_frequently
#print axioms Erdos11.least_max_exponent_frequently
