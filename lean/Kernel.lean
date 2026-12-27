module

public import Joint
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three representations with the same multiplier

For odd N, equality of the coefficients in N = m x² + 2^a at three
different exponents forces the explicit family (1 + 4^r, 1).
Neither primality nor squarefreeness of the coefficient is assumed.
-/

@[expose] public section

namespace Erdos11

private theorem odd_root {N m x b : ℕ} (hN : Odd N) (hb : 0 < b)
    (he : N = m * x^2 + 2^b) : Odd m ∧ Odd x := by
  have hd := Nat.pow_dvd_pow_iff_le_right (show 1 < (2:ℕ) by decide) |>.mpr hb
  rw [pow_one] at hd
  have h : Odd (m*x^2) := by
    rw [Nat.odd_iff] at hN ⊢
    omega
  exact ⟨h.of_dvd_nat (dvd_mul_right _ _),
    h.of_dvd_nat (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)⟩

private theorem roots_descend {N m a b x y : ℕ} (hab : a < b)
    (ha : N = m * x^2 + 2^a) (hb : N = m * y^2 + 2^b) : y < x := by
  have hp : (2:ℕ)^a < 2^b := pow_right_strictMono₀ (by decide : 1 < (2:ℕ)) hab
  by_contra! h
  have := Nat.mul_le_mul_left m (Nat.pow_le_pow_left h 2)
  omega

private theorem odd_root_split {r y z : ℕ} (hy : Odd y) (hz : Odd z) (hlt : z < y)
    (hd : 2^(r+1) ∣ y^2 - z^2) : 2^r ∣ y+z ∨ 2^r ∣ y-z := by
  rw [Nat.sq_sub_sq, pow_succ'] at hd
  rw [Nat.odd_iff] at hy hz
  have h : (∃ u, y+z = 2*u ∧ Odd u) ∨ ∃ u, y-z = 2*u ∧ Odd u := by
    by_cases he : (y+z)/2 % 2 = 1
    · exact Or.inl ⟨(y+z)/2, by omega, Nat.odd_iff.mpr he⟩
    · exact Or.inr ⟨(y-z)/2, by omega, Nat.odd_iff.mpr (by omega)⟩
  rcases h with ⟨u,he,ho⟩|⟨u,he,ho⟩
  · rw [he, mul_assoc] at hd
    exact Or.inr (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))
  · rw [he, mul_comm (y+z), mul_assoc] at hd
    exact Or.inl (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))

/-- A repeated multiplier occurs at most twice except in the explicit family.
The middle exponent is written as r+1. -/
theorem three_equal_multipliers {N m a r c x y z : ℕ}
    (hN : Odd N) (hab : a < r+1) (hbc : r+1 < c)
    (ha : N = m*x^2 + 2^a) (hb : N = m*y^2 + 2^(r+1)) (hc : N = m*z^2 + 2^c) :
    a = 0 ∧ m = 1 ∧ 2 ≤ r ∧ c = 2*r ∧ N = 2^(2*r) + 1 ∧
      x = 2^r ∧ y+1 = 2^r ∧ z = 1 := by
  obtain ⟨hm,hy⟩ := odd_root hN (by omega) hb
  have hz := (odd_root hN (by omega) hc).2
  have hxy := roots_descend hab ha hb
  have hyz := roots_descend hbc hb hc
  have hdiv : 2^(r+1) ∣ y^2 - z^2 := by
    apply ((Nat.coprime_two_left.mpr hm).pow_left (r+1)).dvd_of_dvd_mul_left
    rw [Nat.mul_sub, show m*y^2 - m*z^2 = 2^c - 2^(r+1) by omega]
    exact Nat.dvd_sub ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mpr hbc.le)
      (dvd_refl _)
  have hs := odd_root_split hy hz hyz hdiv
  have hub : 2^r ≤ y+z := by
    rcases hs with h|h
    · exact Nat.le_of_dvd (by omega) h
    · have := Nat.le_of_dvd (by omega) h
      omega
  have hp : 0 < 2^a := Nat.two_pow_pos _
  rw [pow_succ 2 r] at hb
  have he : m*((x+y)*(x-y)) + 2^a = 2^r*2 := by
    rw [← Nat.sq_sub_sq, Nat.mul_sub]
    have hh : 2^a ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsmall : m*(x-y) < 2 := by
    by_contra! hx
    have hu := Nat.mul_le_mul_right (x+y) hx
    rw [mul_assoc m, mul_comm (x-y) (x+y)] at hu
    omega
  have hm1 : 1 ≤ m := by rw [Nat.odd_iff] at hm; omega
  have hd : 1 ≤ x-y := by omega
  have h1 := Nat.mul_le_mul_right (x-y) hm1
  have h2 := Nat.mul_le_mul_left m hd
  have hm' : m = 1 := by omega
  have hxy' : x = y+1 := by omega
  have ha' : a = 0 := by
    by_contra h
    have hx := (odd_root hN (by omega) ha).2
    rw [Nat.odd_iff] at hx hy
    omega
  rw [ha', pow_zero] at ha
  rw [hm', one_mul] at ha hb hc
  have hx : x = 2^r := by nlinarith
  have hz' : z = 1 := by
    rcases hs with h|h
    · have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · have := Nat.le_of_dvd (by omega) h
      omega
  have hn : N = 2^(2*r) + 1 := by
    rw [mul_comm 2 r, pow_mul, ← hx]
    exact ha
  have hec : c = 2*r := by
    rw [hz'] at hc
    apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
    change (2:ℕ)^c = 2^(2*r)
    simp only [one_pow] at hc
    omega
  exact ⟨ha', hm', by omega, hec, hn, hx, by omega, hz'⟩


/-- At every r ≥ 2 the exceptional triple occurs. -/
theorem equal_multiplier_family (r : ℕ) (hr : 2 ≤ r) :
    let N := 2^(2*r)+1
    Odd N ∧ 0 < r+1 ∧ r+1 < 2*r ∧
    N = (2^r)^2 + 2^0 ∧ N = (2^r-1)^2 + 2^(r+1) ∧ N = 1^2 + 2^(2*r) := by
  dsimp
  have hu : 1 ≤ 2^r := Nat.two_pow_pos _
  have h : 2^(2*r) = (2^r)^2 := by rw [mul_comm 2 r, pow_mul]
  have h2 : 2 ∣ 2^(2*r) :=
    dvd_pow_self _ (by omega)
  refine ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega, ?_, by omega⟩
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
  rw [h, pow_succ 2 r, hv, Nat.add_sub_cancel_left]
  ring

open Finset

/-- There are at most two positive exponents with any fixed multiplier.
The same bound includes exponent zero if the multiplier differs from one. -/
theorem multiplier_card_le_two {N m : ℕ} (hN : Odd N) (S : Finset ℕ)
    (hS : ∀ a ∈ S, ∃ x, N = m*x^2 + 2^a)
    (hh : 0 ∉ S ∨ m ≠ 1) : S.card ≤ 2 := by
  have aux {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b)
      (hbc : b < c) : False := by
    obtain ⟨x,hx⟩ := hS a ha
    obtain ⟨y,hy⟩ := hS b hb
    obtain ⟨z,hz⟩ := hS c hc
    cases b with
    | zero => omega
    | succ r =>
      obtain ⟨rfl,hm,_⟩ := three_equal_multipliers hN hab hbc hx hy hz
      exact hh.elim (fun h => h ha) (fun h => h hm)
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  rcases hab.lt_or_gt with hab|hab
  · rcases hbc.lt_or_gt with hbc|hbc
    · exact aux ha hb hc hab hbc
    · rcases hac.lt_or_gt with hac|hac
      · exact aux ha hc hb hac hbc
      · exact aux hc ha hb hac hab
  · rcases hac.lt_or_gt with hac|hac
    · exact aux hb ha hc hab hac
    · rcases hbc.lt_or_gt with hbc|hbc
      · exact aux hb hc ha hbc hac
      · exact aux hc hb ha hbc hab

/-- If every exponent has a square cofactor in M, at most twice as many
positive exponents occur as there are available multipliers. -/
theorem multipliers_cover_bound {N : ℕ} (hN : Odd N) (S M : Finset ℕ)
    (hr : ∀ a ∈ S, ∃ m ∈ M, ∃ x, N = m*x^2 + 2^a)
    (hh : 0 ∉ S ∨ 1 ∉ M) : S.card ≤ 2*M.card := by
  classical
  let A (m : ℕ) := S.filter (fun a => ∃ x, N = m*x^2 + 2^a)
  have incl : S ⊆ M.biUnion A := by
    intro a ha
    obtain ⟨m,hm,hx⟩ := hr a ha
    exact mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨ha,hx⟩⟩
  calc
    S.card ≤ (M.biUnion A).card := card_le_card incl
    _ ≤ ∑ m ∈ M, (A m).card := card_biUnion_le
    _ ≤ ∑ _m ∈ M, 2 := by
      apply sum_le_sum
      intro m hm
      apply multiplier_card_le_two (m := m) hN _ (fun _ ha => (mem_filter.mp ha).2)
      rcases hh with h|h
      · exact Or.inl (fun hc => h (mem_filter.mp hc).1)
      · exact Or.inr (fun he => h (he ▸ hm))
    _ = 2*M.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- A finite list containing all inputs with a common multiplier at two
specified shifts. The parameter pair consists of the sum and difference
of the roots. The list can have spurious entries. -/
def collisionCandidates (s t : ℕ) : Finset ℕ :=
  ((t-s).divisors ×ˢ (t-s).divisors).image (fun uv =>
    (t-s)/(uv.1*uv.2) * ((uv.1+uv.2)/2)^2 + s)

/-- The length of the list is independent of the range of inputs N. -/
theorem collision_candidates_card (s t : ℕ) :
    (collisionCandidates s t).card ≤ (t-s).divisors.card^2 := by
  unfold collisionCandidates
  exact card_image_le.trans (by rw [card_product, pow_two])

theorem collision_mem {N s t m x y : ℕ} (hst : s < t)
    (hs : N = m*x^2 + s) (ht : N = m*y^2 + t) : N ∈ collisionCandidates s t := by
  have hyx : y < x := by
    by_contra! hle
    have := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hle 2)
    omega
  have he : t-s = m*((x+y)*(x-y)) := by
    rw [← Nat.sq_sub_sq, Nat.mul_sub]
    omega
  have ha : x+y ∣ t-s := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hb : x-y ∣ t-s := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  apply mem_image.mpr
  refine ⟨(x+y,x-y), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, by omega⟩,
    Nat.mem_divisors.mpr ⟨hb, by omega⟩⟩, ?_⟩
  have hp : 0 < (x+y)*(x-y) := Nat.mul_pos (by omega) (by omega)
  change (t-s)/((x+y)*(x-y)) * ((x+y+(x-y))/2)^2 + s = N
  rw [he, Nat.mul_div_cancel _ hp, show (x+y+(x-y))/2 = x by omega]
  exact hs.symm

/-- Any set of inputs admitting a collision somewhere in a fixed set of
shifts satisfies the divisor bound, even without an upper cutoff on N. -/
theorem collision_union_bound (B S : Finset ℕ)
    (hB : ∀ N ∈ B, ∃ s ∈ S, ∃ t ∈ S, s < t ∧
      ∃ m x y, N = m*x^2+s ∧ N = m*y^2+t) :
    B.card ≤ ∑ s ∈ S, ∑ t ∈ S, (t-s).divisors.card^2 := by
  let A (s : ℕ) := S.biUnion (collisionCandidates s)
  have h : B ⊆ S.biUnion A := by
    intro N hN
    obtain ⟨s,hs,t,ht,hst,_,_,_,hx,hy⟩ := hB N hN
    exact mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨t,ht, collision_mem hst hx hy⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun s _ => card_biUnion_le.trans (sum_le_sum fun t _ =>
    collision_candidates_card s t)

end Erdos11

#print axioms Erdos11.three_equal_multipliers
#print axioms Erdos11.equal_multiplier_family
#print axioms Erdos11.multiplier_card_le_two
#print axioms Erdos11.multipliers_cover_bound
#print axioms Erdos11.collision_candidates_card
#print axioms Erdos11.collision_mem
#print axioms Erdos11.collision_union_bound
