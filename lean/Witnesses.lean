module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Patterns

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

def collisionCandidates (s t : ℕ) : Finset ℕ :=
  ((t-s).divisors ×ˢ (t-s).divisors).image (fun uv =>
    (t-s)/(uv.1*uv.2) * ((uv.1+uv.2)/2)^2 + s)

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
end

@[expose] public section

namespace Erdos11

open Finset

private theorem scale_spec {d q e : ℕ} (hd : 0 < d) (hq : q = d.gcd 4)
    (he : e = d / q) : 0 < q ∧ 0 < e ∧ q*e = d ∧
    (q = 4 ∨ (q = 1 ∨ q = 2) ∧ e % 2 = 1) := by
  have hp : 0 < q := hq.symm ▸ Nat.gcd_pos_of_pos_right d (by decide : 0 < 4)
  have hq4 : q ∣ 4 := hq.symm ▸ Nat.gcd_dvd_right d 4
  have hdq : q*e = d := by rw [he, hq, Nat.mul_div_cancel' (Nat.gcd_dvd_left d 4)]
  have he' : e ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdq
    omega
  refine ⟨hp, by omega, hdq, ?_⟩
  have hsmall := Nat.le_of_dvd (by decide : 0 < 4) hq4
  have h3 : q ≠ 3 := fun h => (by decide : ¬ (3:ℕ) ∣ 4) (h ▸ hq4)
  by_cases hf : q = 4
  · exact Or.inl hf
  right
  have hor : q = 1 ∨ q = 2 := by omega
  refine ⟨hor, ?_⟩
  by_contra hh
  rcases hor with h|h
  · rw [h] at hdq
    have h2 : 2 ∣ q := by
      rw [hq]
      exact Nat.dvd_gcd (by omega) (by decide)
    omega
  · rw [h] at hdq
    have h4 : 4 ∣ q := by
      rw [hq]
      exact Nat.dvd_gcd (by omega) (by decide)
    omega

private theorem common_scale {d q u w : ℕ} (hs : q = 4 ∨ q = 1 ∨ q = 2)
    (hqd : q ∣ d) (hc : u % 4 = w % 4) (hp : u*w = d^2) :
    q ∣ u ∧ q ∣ w := by
  rcases hs with rfl|rfl|rfl
  · have hh : u*w % 8 = 0 := by
      obtain ⟨k,hk⟩ := hqd
      rw [hp, hk, mul_pow]
      omega
    rw [Nat.mul_mod] at hh
    have test : ∀ i j : Fin 8, i.val % 4 = j.val % 4 →
        i.val * j.val % 8 = 0 → i.val % 4 = 0 := by decide
    have h := test ⟨u%8, by omega⟩ ⟨w%8, by omega⟩ (by dsimp; omega) hh
    dsimp at h
    omega
  · simp
  · have hh : u*w % 2 = 0 := by
      obtain ⟨k,hk⟩ := hqd
      rw [hp, hk, mul_pow]
      omega
    rw [Nat.mul_mod] at hh
    by_cases h : u%2 = 1
    · rw [h, one_mul] at hh
      omega
    omega

private theorem odd_factors {a b e : ℕ} (he : e%2 = 1) (hab : a*b = e^2) :
    a % 4 = b % 4 ∧ (a+b) % 4 = 2 := by
  have ee : e^2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have h : e%4 = 1 ∨ e%4 = 3 := by omega
    rcases h with h|h <;> rw [h]
  rw [← hab, Nat.mul_mod] at ee
  have test : ∀ i j : Fin 4, i.val*j.val % 4 = 1 →
      i.val = j.val ∧ (i.val + j.val) % 4 = 2 := by decide
  have h := test ⟨a%4, by omega⟩ ⟨b%4, by omega⟩ ee
  dsimp at h
  omega

private theorem of_square {z d v q e : ℕ} (hd : 0 < d) (hq : q = d.gcd 4)
    (he : e = d/q) (hz : 0 < z) (hv : z*(z+d) = v^2) :
    ∃ a b, a < b ∧ a*b = e^2 ∧ 4*z+2*d = q*(a+b) := by
  obtain ⟨hp,_,hqe,hs⟩ := scale_spec hd hq he
  have hvp : 0 < v := by
    have h := Nat.mul_pos hz (show 0 < z+d by omega)
    rw [hv] at h
    exact Nat.pos_of_ne_zero (fun hn => by rw [hn] at h; simp at h)
  have hle : 2*v < 2*z+d := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_pos hd (n := 2)]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hle.le
  let w := 2*z+d+2*v
  have huw : u*w = d^2 := by
    dsimp [w]
    have h : u = 2*z+d-2*v := by omega
    rw [h, mul_comm, ← Nat.sq_sub_sq]
    have hh : (2*z+d)^2 = d^2+(2*v)^2 := by nlinarith
    rw [hh, Nat.add_sub_cancel]
  have hcong : u%4 = w%4 := by dsimp [w]; omega
  have hs' : q = 4 ∨ q = 1 ∨ q = 2 := hs.imp_right And.left
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := common_scale hs' (dvd_of_mul_right_eq e hqe) hcong huw
  refine ⟨a,b,Nat.lt_of_mul_lt_mul_left (a := q) ?_, ?_, ?_⟩
  · rw [← ha, ← hb]
    dsimp [w]
    omega
  · apply Nat.mul_left_cancel (Nat.pow_pos (n := 2) hp)
    rw [← mul_pow, hqe, ← huw, ha, hb]
    ring
  · rw [mul_add, ← ha, ← hb]
    dsimp [w]
    omega

private theorem pair_values {a b d q e : ℕ} (hd : 0 < d) (hq : q = d.gcd 4)
    (he : e = d/q) (hlt : a < b) (hab : a*b = e^2) :
    ∃ z v : ℕ, 0 < z ∧ z*(z+d) = v^2 ∧ 4*z+2*d = q*(a+b) ∧
      4*v+q*a = q*b := by
  obtain ⟨hp,_,hqe,hs⟩ := scale_spec hd hq he
  have hsum : 2*e < a+b := by
    by_contra! h
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hlt.le
    have hpos : 0 < r := by omega
    rw [hr] at hab h
    linarith only [Nat.pow_le_pow_left h 2, Nat.pow_pos hpos (n := 2), hab]
  have hgt : 2*d < q*(a+b) := by
    rw [← hqe]
    linarith only [Nat.mul_lt_mul_of_pos_left hsum hp]
  have hgt' : q*a < q*b := Nat.mul_lt_mul_of_pos_left hlt hp
  have hmods : q*(a+b) % 4 = 2*d % 4 ∧ q*b % 4 = q*a % 4 := by
    rcases hs with h|⟨h,hodd⟩
    · rw [h] at hqe ⊢
      omega
    · have ht := odd_factors hodd hab
      rcases h with h|h <;> rw [h] at hqe ⊢ <;> omega
  let z := (q*(a+b)-2*d)/4
  let v := (q*b-q*a)/4
  have hz : 4*z+2*d = q*(a+b) := by dsimp [z]; omega
  have hv : 4*v+q*a = q*b := by dsimp [v]; omega
  refine ⟨z,v,by omega,?_,hz,hv⟩
  have h1 : (4*z+2*d)^2 = 4*d^2 + (4*v)^2 := by
    rw [hz, ← hqe, mul_pow q, mul_pow q, ← hab]
    have hsq : (q*b)^2 = (4*v+q*a)^2 := by rw [hv]
    have hmix : q*b*(q*a) = (4*v+q*a)*(q*a) := by rw [hv]
    linarith only [hsq,hmix]
  linarith only [h1]

def smallerPairs (e : ℕ) : Finset (ℕ × ℕ) :=
  (e^2).divisorsAntidiagonal.filter (fun p => p.1 < p.2)

def exactInputs (s t : ℕ) : Finset ℕ :=
  let d := t-s
  let q := d.gcd 4
  (smallerPairs (d/q)).image (fun p => (q*(p.1+p.2)-2*d)/4 + t)

private theorem mem_smaller {e a b : ℕ} (he : 0 < e) :
    (a,b) ∈ smallerPairs e ↔ a < b ∧ a*b = e^2 := by
  simp [smallerPairs, he.ne', and_comm]

theorem mem_exactInputs {N s t : ℕ} (hst : s < t) :
    N ∈ exactInputs s t ↔ t < N ∧ ∃ v : ℕ, (N-s)*(N-t) = v^2 := by
  let d := t-s
  let q := d.gcd 4
  let e := d/q
  have hd : 0 < d := Nat.sub_pos_of_lt hst
  have he : 0 < e := (scale_spec hd (q := q) rfl (e := e) rfl).2.1
  unfold exactInputs
  dsimp only
  rw [mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hp,hN⟩
    change (q*(a+b)-2*d)/4+t = N at hN
    obtain ⟨hlt,hab⟩ := (mem_smaller he).mp hp
    obtain ⟨z,v,hz,hv,hs,_⟩ := pair_values hd (q := q) rfl (e := e) rfl hlt hab
    refine ⟨by omega,v,?_⟩
    rw [show N-s = z+d by omega, show N-t = z by omega, mul_comm, hv]
  · rintro ⟨ht,v,hv⟩
    rw [mul_comm, show N-s = N-t+d by omega] at hv
    obtain ⟨a,b,hlt,hab,hs⟩ := of_square hd (q := q) rfl (e := e) rfl
      (Nat.sub_pos_of_lt ht) hv
    refine ⟨(a,b),(mem_smaller he).mpr ⟨hlt,hab⟩,?_⟩
    change (q*(a+b)-2*d)/4+t = N
    omega

private theorem pair_count {e : ℕ} (he : 0 < e) :
    2*(smallerPairs e).card+1 = (e^2).divisors.card := by
  let S := (e^2).divisorsAntidiagonal
  let A := smallerPairs e
  let B := A.image Prod.swap
  have hcard : S.card = (e^2).divisors.card := by
    have h : Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) := by
      rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (h : a = c)
      subst c
      have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hcd).1
      exact Prod.ext rfl (Nat.mul_left_cancel (Nat.pos_of_ne_zero ha) (h1.trans h2.symm))
    rw [← card_image_of_injOn h, Nat.image_fst_divisorsAntidiagonal]
  have hB : ∀ a b, (a,b) ∈ B ↔ b < a ∧ a*b = e^2 := by
    intro a b
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hp,hxy⟩ := mem_image.mp h
      change (y,x) = (a,b) at hxy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
      exact ⟨((mem_smaller he).mp hp).1, by rw [mul_comm]; exact ((mem_smaller he).mp hp).2⟩
    · rintro ⟨hlt,hp⟩
      exact mem_image.mpr ⟨(b,a),(mem_smaller he).mpr ⟨hlt,(mul_comm _ _).trans hp⟩,rfl⟩
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    exact (not_lt_of_ge ((mem_smaller he).mp ha).1.le) ((hB a b).mp hb).1
  have hee : (e,e) ∉ A ∪ B := by
    simp [A, mem_smaller he, hB]
  have hun : S = insert (e,e) (A ∪ B) := by
    ext ⟨a,b⟩
    simp only [S,Nat.mem_divisorsAntidiagonal, mem_insert, Prod.mk.injEq, mem_union, A,
      mem_smaller he, hB]
    constructor
    · rintro ⟨h,_⟩
      rcases lt_trichotomy a b with hlt|rfl|hlt
      · exact Or.inr (Or.inl ⟨hlt,h⟩)
      · rw [← pow_two] at h
        exact Or.inl ⟨(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h,
          (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h⟩
      · exact Or.inr (Or.inr ⟨hlt,h⟩)
    · intro h
      refine ⟨?_,pow_ne_zero _ he.ne'⟩
      rcases h with ⟨rfl,rfl⟩|⟨_,h⟩|⟨_,h⟩
      · rw [pow_two]
      · exact h
      · exact h
  have hsize : B.card = A.card := card_image_of_injOn
    (fun x _ y _ h => by simpa using congrArg Prod.swap h)
  rw [← hcard, hun, card_insert_of_notMem hee, card_union_of_disjoint hdis,
    hsize, two_mul]

theorem card_exactInputs {s t : ℕ} (hst : s < t) :
    2*(exactInputs s t).card+1 = (( (t-s)/(t-s).gcd 4 )^2).divisors.card := by
  let d := t-s
  let q := d.gcd 4
  let e := d/q
  have hd : 0 < d := Nat.sub_pos_of_lt hst
  obtain ⟨hp,he,_,_⟩ := scale_spec hd (q := q) rfl (e := e) rfl
  change _ = (e^2).divisors.card
  rw [← pair_count he]
  unfold exactInputs
  dsimp only
  congr 2
  apply card_image_of_injOn
  rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy h
  change (q*(a+b)-2*d)/4+t = (q*(x+y)-2*d)/4+t at h
  obtain ⟨h₁,h₂⟩ := (mem_smaller he).mp hab
  obtain ⟨h₃,h₄⟩ := (mem_smaller he).mp hxy
  obtain ⟨z,v,_,hv,hz,hv'⟩ := pair_values hd (q := q) rfl (e := e) rfl h₁ h₂
  obtain ⟨w,u,_,hu,hw,hu'⟩ := pair_values hd (q := q) rfl (e := e) rfl h₃ h₄
  have hzw : z = w := by omega
  subst w
  have hvu : v = u := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (hv.symm.trans hu)
  subst u
  rw [mul_add] at hz hw
  exact Prod.ext (Nat.mul_left_cancel hp (show q*a = q*x by omega))
    (Nat.mul_left_cancel hp (show q*b = q*y by omega))

end Erdos11

#print axioms Erdos11.mem_exactInputs
#print axioms Erdos11.card_exactInputs
end

@[expose] public section

namespace Erdos11

def PowerPair (N a b v : ℕ) : Prop :=
  0 < a ∧ a < b ∧ 2^b < N ∧ (N-2^a)*(N-2^b) = v^2

def SameSignClass (N x y : ℕ) : Prop :=
  (x : ZMod N) = y ∨ (x : ZMod N) = -(y : ZMod N)

private theorem odd_even_unique {N x y : ℕ} (hN : Odd N) (hx : x < N) (hy : y < N)
    (ex : 2 ∣ x) (ey : 2 ∣ y) (h : SameSignClass N x y) : x = y := by
  rcases h with h|h
  · exact ((ZMod.natCast_eq_natCast_iff x y N).mp h).eq_of_lt_of_lt hx hy
  have hd : N ∣ x+y := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]
  rw [Nat.odd_iff] at hN
  by_cases hz : x+y = 0
  · omega
  have := Nat.eq_of_dvd_of_lt_two_mul hz hd (by omega)
  omega

private theorem geom {N s t v : ℕ} (hst : s < t) (ht : t < N)
    (h : (N-s)*(N-t) = v^2) :
    v < N ∧ N-v < t ∧ (N-v)^2 > s*t ∧
      2*N*(N-v)+s*t = N*(s+t)+(N-v)^2 ∧
      (N+v)*(N-v)+s*t = N*(s+t) := by
  have hx : (N-t)^2 < v^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hy : v^2 < (N-s)^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hx' : N-t < v := by
    by_contra! he
    exact (not_le_of_gt hx) (Nat.pow_le_pow_left he 2)
  have hy' : v < N-s := by
    by_contra! he
    exact (not_le_of_gt hy) (Nat.pow_le_pow_left he 2)
  have hv : v < N := by omega
  have hs : N = N-s+s := by omega
  have ht' : N = N-t+t := by omega
  have hv' : N = N-v+v := by omega
  have hmid : 2*v < (N-s)+(N-t) := by
    by_contra! hz
    have hsq := Nat.pow_le_pow_left hz 2
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show N-t ≤ N-s by omega)
    have hup : 0 < u := by omega
    rw [hu] at h hsq
    linarith only [h, hsq, Nat.pow_pos hup (n := 2)]
  have hmain : N^2+s*t = N*(s+t)+v^2 := by
    calc
      _ = (N-s+s)*(N-t+t)+s*t := by rw [← hs, ← ht', pow_two]
      _ = (N-t+t)*s+(N-s+s)*t+v^2 := by linarith only [h]
      _ = _ := by rw [← hs, ← ht', mul_add]
  have hm : 2*N*(N-v)+s*t = N*(s+t)+(N-v)^2 := by
    linarith only [hmain, congrArg (fun x : ℕ => x^2) hv',
      congrArg (fun x => 2*x*(N-v)) hv']
  refine ⟨hv,by omega,?_,hm,?_⟩
  · linarith only [hm, Nat.mul_lt_mul_of_pos_left
      (show s+t < 2*(N-v) by omega) (show 0 < N by omega)]
  · linarith only [hm, congrArg (fun x => x*(N-v)) hv']

private theorem pair_even {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
    2 ∣ N-v ∧ 2 ∣ N+v ∧ Odd v := by
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have hs2 : 2 ∣ (2:ℕ)^a := dvd_pow_self _ ha.ne'
  have ht2 : 2 ∣ (2:ℕ)^b := dvd_pow_self _ (by omega)
  have ho : Odd v := by
    have ho : Odd ((N-2^a)*(N-2^b)) :=
      Odd.mul (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hN; omega))
        (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hN; omega))
    rw [hv,pow_two] at ho
    exact Nat.Odd.of_mul_left ho
  rw [Nat.odd_iff] at hN ho ⊢
  omega

private theorem dyadic {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
    2^a ∣ (N+v)*(N-v) ∧ ¬ 2^a ∣ N-v := by
  have hev := pair_even hN h
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have hid := (geom hst hb hv).2.2.2.2
  rw [mul_add] at hid
  have hd : 2^(a+1) ∣ N*2^b := dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow _ (by omega : a+1 ≤ b)) _
  have he : 2^(a+1) ∣ (2:ℕ)^a * 2^b := dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow _ (by omega : a+1 ≤ b)) _
  have hf : 2^a ∣ (2:ℕ)^(a+1) := Nat.pow_dvd_pow _ (by omega)
  constructor
  · have hh : 2^a ∣ (N+v)*(N-v)+2^a*2^b := by
      rw [hid]
      exact dvd_add (dvd_mul_left _ _) (dvd_trans hf hd)
    exact (Nat.dvd_add_iff_left (dvd_trans hf he)).mpr hh
  intro hh
  have hh' : 2^(a+1) ∣ (N+v)*(N-v) := by
    rw [pow_succ']
    exact mul_dvd_mul hev.2.1 hh
  have hl := dvd_add hh' he
  rw [hid] at hl
  have hh'' := (Nat.dvd_add_iff_left hd).mpr hl
  rw [pow_succ, mul_comm N, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at hh''
  rw [Nat.odd_iff] at hN
  omega

private theorem dyadic_split {N v r : ℕ} (hN : Odd N) (hv : Odd v) (hlt : v < N)
    (hd : 2^(r+1) ∣ (N+v)*(N-v)) : 2^r ∣ N+v ∨ 2^r ∣ N-v := by
  rw [pow_succ'] at hd
  rw [Nat.odd_iff] at hN hv
  have h : (∃ u, N+v = 2*u ∧ Odd u) ∨ ∃ u, N-v = 2*u ∧ Odd u := by
    by_cases he : (N+v)/2 % 2 = 1
    · exact Or.inl ⟨(N+v)/2, by omega, Nat.odd_iff.mpr he⟩
    · exact Or.inr ⟨(N-v)/2, by omega, Nat.odd_iff.mpr (by omega)⟩
  rcases h with ⟨u,he,ho⟩|⟨u,he,ho⟩
  · rw [he, mul_assoc] at hd
    exact Or.inr (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))
  · rw [he, mul_comm (N+v), mul_assoc] at hd
    exact Or.inl (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))

private theorem wide_sum {s t u w z : ℕ} (hz : 0 < z) (hst : s < t)
    (hp : u*w = z^2*(s*t)) (hw : z*t ≤ w) :
    z*(s+t) ≤ u+w ∧ (z*(s+t) = u+w → z*t = w) := by
  have hs : z*s < w := (Nat.mul_lt_mul_of_pos_left hst hz).trans_le hw
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs.le
  obtain ⟨p,hp'⟩ := Nat.exists_eq_add_of_le hw
  have hprod : w*(u+w) = w*(z*(s+t)) + r*p := by
    linarith only [hp, congrArg (fun x => x*p) hr, congrArg (fun x => w*x) hp',
      congrArg (fun x => z*s*x) hp']
  constructor
  · by_contra! h
    linarith only [hprod, Nat.mul_lt_mul_of_pos_left h (show 0 < w by omega),
      Nat.zero_le (r*p)]
  intro h
  rw [h] at hprod
  have : r*p = 0 := by omega
  rcases Nat.mul_eq_zero.mp this with h|h <;> omega

private theorem real_case {N s t u w v y z : ℕ} (hz : 0 < z)
    (hst : s < t) (ht : t < N) (hsq : (N-s)*(N-t) = v^2)
    (huw : u < w) (hw : w < N) (hsq' : (N-u)*(N-w) = y^2)
    (hp : u*w = z^2*(s*t)) (hle : z*t ≤ w) (he : z*(N-v) = N-y) :
    t = w := by
  obtain ⟨_,_,hpos,hid,_⟩ := geom hst ht hsq
  have hid' := (geom huw hw hsq').2.2.2.1
  rw [← he, hp] at hid'
  obtain ⟨hsum,hiff⟩ := wide_sum hz hst hp hle
  have h1 : z = 1 := by
    by_contra hn
    have hpz : z < z^2 := by
      rw [pow_two]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < z by omega) hz
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hpz.le
    have hrp : 0 < r := by omega
    linarith only [hid', congrArg (fun x => z*x) hid, Nat.mul_le_mul_left N hsum,
      congrArg (fun x => x*((N-v)^2)) hr, congrArg (fun x => x*(s*t)) hr,
      Nat.mul_lt_mul_of_pos_left hpos hrp]
  have hEq : z*(s+t) = u+w := by
    apply Nat.mul_left_cancel (show 0 < N by omega)
    rw [h1] at hid' ⊢
    linarith only [hid', hid]
  simpa [h1] using hiff hEq

private theorem change_reps {N v y z : ℕ} (hv : v < N) (hy : y < N)
    (h : SameSignClass N (z*v) y) : SameSignClass N (z*(N-v)) (N-y) := by
  unfold SameSignClass at h ⊢
  rw [Nat.cast_mul] at h
  rw [Nat.cast_mul, Nat.cast_sub hv.le, Nat.cast_sub hy.le, ZMod.natCast_self,
    zero_sub, zero_sub, mul_neg]
  rcases h with h|h <;> simp [h]

private theorem divide_down {N v y a z : ℕ} (hN : Odd N) (hv : v < N) (hy : y < N)
    (hz : 2 ≤ z) (ha : 0 < a) (hev : 2 ∣ N-v) (hcop : z.Coprime N)
    (hd : z*2^a ∣ N+y ∨ z*2^a ∣ N-y)
    (h : SameSignClass N (z*v) y) : 2^a ∣ N-v := by
  have hu : ∃ x, x < 2*N ∧ z*2^a ∣ x ∧ SameSignClass N (z*(N-v)) x := by
    rcases hd with hd|hd
    · refine ⟨N+y,by omega,hd,?_⟩
      unfold SameSignClass at h ⊢
      rw [Nat.cast_mul] at h
      rw [Nat.cast_mul, Nat.cast_sub hv.le, Nat.cast_add, ZMod.natCast_self, zero_add,
        zero_sub, mul_neg]
      rcases h with h|h <;> simp [h]
    exact ⟨N-y,by omega,hd,change_reps hv hy h⟩
  obtain ⟨x,hx,⟨r,hr⟩,hx'⟩ := hu
  rw [mul_assoc] at hr
  have hxr : 2^a*r < N := by
    have h2 := Nat.mul_le_mul_right (2^a*r) hz
    omega
  have hcl : SameSignClass N (N-v) (2^a*r) := by
    have hunit := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    unfold SameSignClass at hx' ⊢
    rw [hr,Nat.cast_mul,Nat.cast_mul] at hx'
    rcases hx' with hp|hp
    · exact Or.inl (hunit.mul_right_inj.mp hp)
    · rw [← mul_neg] at hp
      exact Or.inr (hunit.mul_right_inj.mp hp)
  have hve : 0 < v := by
    rw [Nat.odd_iff] at hN
    omega
  have he := odd_even_unique hN (show N-v < N by omega) hxr hev
    (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _) hcl
  exact ⟨r,he⟩

theorem normalized_pairs_injective {N a b c d v y h : ℕ} (hN : Odd N)
    (h₁ : PowerPair N a b v) (h₂ : PowerPair N c d y)
    (hs : c+d = a+b+2*h) (hr : SameSignClass N (2^h*v) y) :
    a = c ∧ b = d ∧ h = 0 := by
  obtain ⟨hav,_,hov⟩ := pair_even hN h₁
  obtain ⟨hcy,_,hoy⟩ := pair_even hN h₂
  have hneg := (dyadic hN h₁).2
  have hdv := (dyadic hN h₂).1
  obtain ⟨ha,hab,hb,hv⟩ := h₁
  obtain ⟨hc,hcd,hd,hy⟩ := h₂
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have huw := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hcd
  obtain ⟨hvN,ht,_,_,_⟩ := geom hst hb hv
  obtain ⟨hyN,hw,_,_,_⟩ := geom huw hd hy
  have hp : (2:ℕ)^c*2^d = (2^h)^2*(2^a*2^b) := by
    rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add, show c+d = h*2+(a+b) by omega]
  have hr' := change_reps hvN hyN hr
  by_cases hle : h+b ≤ d
  · have hcomp : (2:ℕ)^h*2^b ≤ 2^d := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hle
    have hlt : (2:ℕ)^h*(N-v) < N := by
      exact (Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos h)).trans_le
        (hcomp.trans hd.le)
    have he := odd_even_unique hN hlt (hw.trans hd)
      (dvd_mul_of_dvd_right hav _) hcy hr'
    have ht' := real_case (Nat.two_pow_pos h) hst hb hv huw hd hy hp hcomp he
    have hbd := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective ht'
    omega
  by_cases hzero : h = 0
  · subst h
    rw [pow_zero,one_mul] at hr'
    have he := odd_even_unique hN (ht.trans hb) (hw.trans hd) hav hcy hr'
    have hp' : (2:ℕ)^a*2^b = 1^2*(2^c*2^d) := by simpa using hp.symm
    have hle' : 1*(2:ℕ)^d ≤ 2^b := by
      rw [one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ht' := real_case (by decide : 0 < 1) huw hd hy hst hb hv hp' hle'
      (by rw [one_mul,he])
    have hbd := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective ht'
    omega
  have h2 : 2 ≤ (2:ℕ)^h := by
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ h by omega)
  have hhi : 2^(h+a+1) ∣ (N+y)*(N-y) :=
    dvd_trans (Nat.pow_dvd_pow _ (show h+a+1 ≤ c by omega)) hdv
  have hd' := dyadic_split hN hoy hyN hhi
  rw [pow_add] at hd'
  exact False.elim (hneg (divide_down hN hvN hyN h2 ha hav
    ((Nat.coprime_two_left.mpr hN).pow_left h) hd' hr))

theorem normalized_pair_nontrivial {N a b v k : ℕ} (hN : Odd N)
    (h : PowerPair N a b v) (hk : a+b = 2*k) : ¬ SameSignClass N v (2^k) := by
  have hev := (pair_even hN h).1
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  obtain ⟨hvN,ht,hpos,_,_⟩ := geom hst hb hv
  have hkN := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show k < b by omega)).trans hb
  intro hr
  have hs : SameSignClass N (N-v) (2^k) := by
    unfold SameSignClass at hr ⊢
    rw [Nat.cast_sub hvN.le, ZMod.natCast_self, zero_sub]
    rcases hr with hr|hr <;> simp [hr]
  have he := odd_even_unique hN (ht.trans hb) hkN hev (dvd_pow_self _ (by omega)) hs
  rw [he, ← pow_add, ← pow_mul, show k*2 = a+b by omega] at hpos
  exact lt_irrefl _ hpos

private theorem square_mod {N a b v : ℕ} (h : PowerPair N a b v) :
    (v : ZMod N)^2 = 2^(a+b) := by
  obtain ⟨_,hab,hb,he⟩ := h
  have ha := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab).trans hb
  rw [← Nat.cast_pow, ← he, Nat.cast_mul, Nat.cast_sub ha.le, Nat.cast_sub hb.le,
    ZMod.natCast_self, zero_sub, zero_sub, neg_mul_neg, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]

private theorem sign_pp_aux {p m x y : ℕ} (hp : p.Prime) (ho : Odd p) (hxy : y ≤ x)
    (hx : ¬ p ∣ x) (he : (x : ZMod (p^m))^2 = (y : ZMod (p^m))^2) :
    SameSignClass (p^m) x y := by
  have hd : p^m ∣ (x-y)*(x+y) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hxy, Nat.cast_add,
      mul_comm, ← sq_sub_sq, he, sub_self]
  by_cases h : p ∣ x+y
  · have h' : ¬ p ∣ x-y := by
      intro h'
      have h2 := dvd_add h h'
      rw [show x+y+(x-y) = 2*x by omega] at h2
      exact hp.not_dvd_mul (hp.coprime_iff_not_dvd.mp (Nat.coprime_two_right.mpr ho)) hx h2
    have hs := (hp.coprime_pow_of_not_dvd h').symm.dvd_of_dvd_mul_left hd
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add] at hs
    exact Or.inr (eq_neg_of_add_eq_zero_left hs)
  have hs := (hp.coprime_pow_of_not_dvd h).symm.dvd_of_dvd_mul_right hd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hxy] at hs
  exact Or.inl (sub_eq_zero.mp hs)

private theorem sign_pp {p m x y e : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (hx : (x : ZMod (p^m))^2 = 2^e) (hy : (y : ZMod (p^m))^2 = 2^e) :
    SameSignClass (p^m) x y := by
  have aux : ∀ z : ℕ, (z : ZMod (p^m))^2 = 2^e → ¬ p ∣ z := by
    intro z hz hd
    rw [← Nat.cast_ofNat (R := ZMod (p^m)) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow] at hz
    have h := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz).of_dvd (dvd_pow_self p hm.ne')
    have h2 : p ∣ (2:ℕ)^e := by
      rw [Nat.dvd_iff_mod_eq_zero, ← h]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow hd (by decide : 2 ≠ 0))
    exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_two_right.mpr ho).pow_right e) h2
  rcases le_total y x with h|h
  · exact sign_pp_aux hp ho h (aux x hx) (hx.trans hy.symm)
  rcases sign_pp_aux hp ho h (aux y hy) (hy.trans hx.symm) with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

theorem prime_power_pair_odd {p m a b v : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h : PowerPair (p^m) a b v) : Odd (a+b) := by
  by_contra hn
  rw [Nat.odd_iff] at hn
  have hk : a+b = 2*((a+b)/2) := by omega
  apply normalized_pair_nontrivial ho.pow h hk
  apply sign_pp hp ho hm (square_mod h)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show (a+b)/2*2 = a+b by omega]

private theorem pp_ordered {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h₁ : PowerPair (p^m) a b v) (h₂ : PowerPair (p^m) c d y) (hle : a+b ≤ c+d) :
    a = c ∧ b = d := by
  have hs₁ := prime_power_pair_odd hp ho hm h₁
  have hs₂ := prime_power_pair_odd hp ho hm h₂
  rw [Nat.odd_iff] at hs₁ hs₂
  let j := (c+d-(a+b))/2
  have hs : c+d = a+b+2*j := by dsimp [j]; omega
  have he : (((2^j*v : ℕ) : ZMod (p^m)))^2 = 2^(c+d) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, square_mod h₁,
      ← pow_mul, ← pow_add, show j*2+(a+b) = c+d by omega]
  obtain ⟨ha,hb,_⟩ := normalized_pairs_injective ho.pow h₁ h₂ hs
    (sign_pp hp ho hm he (square_mod h₂))
  exact ⟨ha,hb⟩

theorem prime_power_pair_unique {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : PowerPair (p^m) a b v) (h₂ : PowerPair (p^m) c d y) :
    a = c ∧ b = d := by
  rcases le_total (a+b) (c+d) with h|h
  · exact pp_ordered hp ho hm h₁ h₂ h
  obtain ⟨ha,hb⟩ := pp_ordered hp ho hm h₂ h₁ h
  exact ⟨ha.symm,hb.symm⟩

end Erdos11

#print axioms Erdos11.normalized_pairs_injective
#print axioms Erdos11.normalized_pair_nontrivial
#print axioms Erdos11.prime_power_pair_odd
#print axioms Erdos11.prime_power_pair_unique
end

@[expose] public section

namespace Erdos11

def BinaryPair (N a b v : ℕ) : Prop :=
  a < b ∧ 2^b < N ∧ (N-2^a)*(N-2^b) = v^2

namespace ZeroRoots

private theorem bounds {N a b v : ℕ} (h : BinaryPair N a b v) :
    v < N ∧ N-v < 2^b ∧
      2*N*(N-v)+2^a*2^b = N*(2^a+2^b)+(N-v)^2 ∧
      (N+v)*(N-v)+2^a*2^b = N*(2^a+2^b) := by
  obtain ⟨hab,ht,h⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have hx : (N-2^b)^2 < v^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hy : v^2 < (N-2^a)^2 := by
    rw [← h, pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hx' : N-2^b < v := by
    by_contra! he
    exact (not_le_of_gt hx) (Nat.pow_le_pow_left he 2)
  have hy' : v < N-2^a := by
    by_contra! he
    exact (not_le_of_gt hy) (Nat.pow_le_pow_left he 2)
  have hv : v < N := hy'.trans_le (Nat.sub_le _ _)
  have hs : N = N-2^a+2^a := by omega
  have ht' : N = N-2^b+2^b := by omega
  have hv' : N = N-v+v := by omega
  have hmain : N^2+2^a*2^b = N*(2^a+2^b)+v^2 := by
    calc
      _ = (N-2^a+2^a)*(N-2^b+2^b)+2^a*2^b := by rw [← hs, ← ht', pow_two]
      _ = (N-2^b+2^b)*2^a+(N-2^a+2^a)*2^b+v^2 := by linarith only [h]
      _ = _ := by rw [← hs, ← ht', mul_add]
  have hm : 2*N*(N-v)+2^a*2^b = N*(2^a+2^b)+(N-v)^2 := by
    linarith only [hmain, congrArg (fun x : ℕ => x^2) hv',
      congrArg (fun x => 2*x*(N-v)) hv']
  exact ⟨hv,by omega,hm,by linarith only [hm, congrArg (fun x => x*(N-v)) hv']⟩

private theorem mod_three {N a b v : ℕ} (h : BinaryPair N a b v)
    (ho : Odd (a+b)) : ¬3 ∣ N ∧ 3 ∣ v := by
  obtain ⟨hab,hb,h⟩ := h
  have ha := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab).trans hb
  have h2 : (2 : ZMod 3)^2 = 1 := by decide
  have hc : (2 : ZMod 3)^a * 2^b = -1 := by
    obtain ⟨k,hk⟩ := ho
    rw [← pow_add,hk,pow_succ,pow_mul,h2,one_pow,one_mul]
    decide
  have hq : ((2 : ZMod 3)^a)^2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,h2,one_pow]
  have hb' : (2 : ZMod 3)^b = -(2^a : ZMod 3) := by
    calc
      _ = ((2 : ZMod 3)^a)^2 * 2^b := by rw [hq,one_mul]
      _ = _ := by rw [pow_two,mul_assoc,hc,mul_neg_one]
  have hv : (v : ZMod 3)^2 = (N : ZMod 3)^2-1 := by
    rw [← Nat.cast_pow,← h,Nat.cast_mul,Nat.cast_sub ha.le,Nat.cast_sub hb.le,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,hb',sub_neg_eq_add,mul_comm,← sq_sub_sq,hq]
  have test : ∀ x y : ZMod 3, y^2 = x^2-1 → x ≠ 0 ∧ y = 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  exact test _ _ hv

private theorem zero_even {N b v : ℕ} (hN : Odd N) (h : BinaryPair N 0 b v) :
    2 ∣ v ∧ Odd (N-v) := by
  have hv := (bounds h).1
  have hs : 2 ∣ N-2^0 := by rw [Nat.odd_iff] at hN; rw [pow_zero]; omega
  have hd : 2 ∣ v := Nat.prime_two.dvd_of_dvd_pow
    (h.2.2 ▸ dvd_mul_of_dvd_left hs (N-2^b) : 2 ∣ v^2)
  rw [Nat.odd_iff] at hN ⊢
  omega

private theorem lift_sign {N M x v : ℕ} (hv : v < N) (hv3 : 3 ∣ v)
    (hm : M.Coprime N) (hx : x < M*N) (hx3 : ¬3 ∣ x) (hd : M ∣ x)
    (hr : SameSignClass N (M*v) x) : x = M*(N-v) := by
  obtain ⟨u,rfl⟩ := hd
  have hu := Nat.lt_of_mul_lt_mul_left hx
  have hu' := (ZMod.isUnit_iff_coprime _ _).mpr hm
  unfold SameSignClass at hr
  rw [Nat.cast_mul, Nat.cast_mul] at hr
  rcases hr with h|h
  · have he := ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (hu'.mul_right_inj.mp h)).eq_of_lt_of_lt hv hu
    exact False.elim (hx3 (dvd_mul_of_dvd_right (he ▸ hv3) _))
  rw [← mul_neg] at h
  have hsum : N ∣ v+u := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hu'.mul_right_inj.mp h,neg_add_cancel]
  have hp : u ≠ 0 := fun h => hx3 (by rw [h,mul_zero]; exact dvd_zero _)
  have he := Nat.eq_of_dvd_of_lt_two_mul (show v+u ≠ 0 by omega) hsum (by omega)
  rw [show N-v = u by omega]

private theorem cannot_three {N v h : ℕ} (hN : ¬3 ∣ N) (hv : 3 ∣ v) (hl : v < N) :
    ¬ 3 ∣ 2^h*(N-v) := by
  apply Nat.prime_three.not_dvd_mul
  · exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  · rwa [Nat.dvd_sub_iff_left hl.le hv]

private theorem below {N a b c d v y h : ℕ} (h₁ : BinaryPair N a b v)
    (h₂ : BinaryPair N c d y) (ho : Odd (a+b)) (ho' : Odd (c+d))
    (hr : SameSignClass N (2^h*v) y) (hle : h+b ≤ d) : 2^h*(N-v) = N-y := by
  obtain ⟨hv,hv',_⟩ := bounds h₁
  have hy := (bounds h₂).1
  have hlt : 2^h*(N-v) < 1*N := by
    rw [one_mul]
    have hm : (2:ℕ)^h*2^b ≤ 2^d := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hle
    exact (Nat.mul_lt_mul_of_pos_left hv' (Nat.two_pow_pos h)).trans_le
      (hm.trans h₂.2.1.le)
  have hh : SameSignClass N (1*y) (2^h*(N-v)) := by
    unfold SameSignClass at hr ⊢
    rw [one_mul,Nat.cast_mul,Nat.cast_sub hv.le,ZMod.natCast_self,zero_sub,mul_neg]
    rw [Nat.cast_mul] at hr
    rcases hr with hr|hr
    · exact Or.inr (by rw [hr,neg_neg])
    · exact Or.inl (by rw [hr,neg_neg])
  obtain ⟨hn,hv3⟩ := mod_three h₁ ho
  simpa using lift_sign hy (mod_three h₂ ho').2 (Nat.coprime_one_left _) hlt
    (cannot_three hn hv3 hv) (one_dvd _) hh

private theorem positive_odd {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
    2 ∣ N-v ∧ 2 ∣ N+v ∧ Odd v := by
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hst := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab
  have hs2 : 2 ∣ (2:ℕ)^a := dvd_pow_self _ ha.ne'
  have ht2 : 2 ∣ (2:ℕ)^b := dvd_pow_self _ (by omega)
  have ho : Odd v := by
    have ho : Odd ((N-2^a)*(N-2^b)) :=
      Odd.mul (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hN; omega))
        (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hN; omega))
    rw [hv,pow_two] at ho
    exact Nat.Odd.of_mul_left ho
  rw [Nat.odd_iff] at hN ho ⊢
  omega

private theorem positive_val {N a b v : ℕ} (hN : Odd N) (h : PowerPair N a b v) :
    2^a ∣ (N+v)*(N-v) ∧ ¬ 2^a ∣ N-v := by
  have hev := positive_odd hN h
  obtain ⟨ha,hab,hb,hv⟩ := h
  have hid := (bounds (show BinaryPair N a b v from ⟨hab,hb,hv⟩)).2.2.2
  rw [mul_add] at hid
  have hd : 2^(a+1) ∣ N*2^b := dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow _ (by omega : a+1 ≤ b)) _
  have he : 2^(a+1) ∣ (2:ℕ)^a * 2^b := dvd_mul_of_dvd_right
    (Nat.pow_dvd_pow _ (by omega : a+1 ≤ b)) _
  have hf : 2^a ∣ (2:ℕ)^(a+1) := Nat.pow_dvd_pow _ (by omega)
  constructor
  · have hh : 2^a ∣ (N+v)*(N-v)+2^a*2^b := by
      rw [hid]
      exact dvd_add (dvd_mul_left _ _) (dvd_trans hf hd)
    exact (Nat.dvd_add_iff_left (dvd_trans hf he)).mpr hh
  intro hh
  have hh' : 2^(a+1) ∣ (N+v)*(N-v) := by
    rw [pow_succ']
    exact mul_dvd_mul hev.2.1 hh
  have hl := dvd_add hh' he
  rw [hid] at hl
  have hh'' := (Nat.dvd_add_iff_left hd).mpr hl
  rw [pow_succ, mul_comm N, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at hh''
  rw [Nat.odd_iff] at hN
  omega

private theorem positive_split {N v r : ℕ} (hN : Odd N) (hv : Odd v) (hlt : v < N)
    (hd : 2^(r+1) ∣ (N+v)*(N-v)) : 2^r ∣ N+v ∨ 2^r ∣ N-v := by
  rw [pow_succ'] at hd
  rw [Nat.odd_iff] at hN hv
  have h : (∃ u, N+v = 2*u ∧ Odd u) ∨ ∃ u, N-v = 2*u ∧ Odd u := by
    by_cases he : (N+v)/2 % 2 = 1
    · exact Or.inl ⟨(N+v)/2, by omega, Nat.odd_iff.mpr he⟩
    · exact Or.inr ⟨(N-v)/2, by omega, Nat.odd_iff.mpr (by omega)⟩
  rcases h with ⟨u,he,ho⟩|⟨u,he,ho⟩
  · rw [he, mul_assoc] at hd
    exact Or.inr (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))
  · rw [he, mul_comm (N+v), mul_assoc] at hd
    exact Or.inl (((Nat.coprime_two_left.mpr ho).pow_left r).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))

private theorem rigidity {N W M B : ℕ} (hN : 0 < N) (hm : 1 < M) (hb : 1 < B)
    (h₀ : 2*N*W+2*B = N*(1+2*B)+W^2)
    (h₁ : 2*N*(M*W)+(2*M)*(M*B) = N*(2*M+M*B)+(M*W)^2) :
    M = B ∧ N = B^2+1 := by
  have he : M*(2*W)+(2+B) = 2*W+M*(1+2*B) := by
    apply Nat.mul_left_cancel (Nat.mul_pos hN (show 0 < M by omega))
    linarith only [h₁,congrArg (fun x => M^2*x) h₀]
  have hlt : 1+2*B ≤ 2*W := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (M-1) h.le
    rw [Nat.sub_mul,Nat.sub_mul] at hh
    have hL := Nat.mul_le_mul_right (2*W) hm.le
    have hR := Nat.mul_le_mul_right (1+2*B) hm.le
    omega
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hlt
  have hB : M*D+1 = B+D := by
    rw [hD,mul_add] at he
    omega
  have hND : N*D+2*B = W^2 := by
    linarith only [h₀,congrArg (fun x => N*x) hD]
  have hd : D = 1 := by
    have hB' : (B : ZMod D) = 1 := by
      have h := congrArg (fun x : ℕ => (x : ZMod D)) hB
      simpa using h.symm
    have hw : (2 : ZMod D)*W = 3 := by
      have h := congrArg (fun x : ℕ => (x : ZMod D)) hD
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self,
        hB',add_zero,mul_one] at h
      rw [h]
      ring
    have hw' : (W : ZMod D)^2 = 2 := by
      have h := congrArg (fun x : ℕ => (x : ZMod D)) hND
      simpa [hB'] using h.symm
    have hz : (1 : ZMod D) = 0 := by
      calc
        _ = (3 : ZMod D)^2 - 4*2 := by ring
        _ = _ := by rw [← hw,mul_pow,hw']; ring
    apply Nat.eq_one_of_dvd_one
    rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_one]
  rw [hd,mul_one] at hB hND
  rw [hd] at hD
  have hw : W = B+1 := by omega
  rw [hw] at hND
  exact ⟨by omega,by linarith⟩

private theorem backward {N a b d v y h : ℕ} (hN : Odd N) (h₁ : BinaryPair N a b v)
    (h₂ : BinaryPair N 0 d y) (ho : Odd (a+b)) (ho' : Odd (0+d))
    (hs : 0+d = a+b+2*h) (hr : SameSignClass N (2^h*v) y) : a = 0 ∧ b = d := by
  have he := below h₁ h₂ ho ho' hr (by omega)
  have ht := (zero_even hN h₂).2
  rw [Nat.odd_iff] at ht
  have hh : h = 0 := by
    by_contra h'
    have hd : 2 ∣ 2^h*(N-v) := dvd_mul_of_dvd_left (dvd_pow_self _ h') _
    omega
  rw [hh,pow_zero,one_mul] at he
  by_cases ha : a = 0
  · omega
  have hd := (positive_odd hN (show PowerPair N a b v from ⟨by omega,h₁⟩)).1
  omega

private theorem mixed {N b c d v y h : ℕ} (hN : Odd N) (h₁ : BinaryPair N 0 b v)
    (h₂ : BinaryPair N c d y) (hc : 0 < c)
    (ho : Odd (0+b)) (ho' : Odd (c+d)) (hs : c+d = 0+b+2*h)
    (hr : SameSignClass N (2^h*v) y) :
    2 ≤ h ∧ N = 2^(2*h)+1 ∧ b = h+1 ∧ c = h+1 ∧ d = 2*h := by
  have hp : PowerPair N c d y := ⟨hc,h₂⟩
  have hm : 0 < h := by
    by_contra! h'
    rw [show h=0 by omega,pow_zero,one_mul] at hr
    have hr' : SameSignClass N (2^0*y) v := by
      rw [pow_zero,one_mul]
      rcases hr with hr|hr
      · exact Or.inl hr.symm
      · exact Or.inr (by rw [hr,neg_neg])
    have ha := (backward hN h₂ h₁ ho' ho (by omega) hr').1
    omega
  have hgt : h < c := by
    by_contra! h'
    have he := below h₁ h₂ ho ho' hr (by omega)
    apply (positive_val hN hp).2
    rw [← he]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ h') _
  have hci : c-1+1 = c := by omega
  obtain ⟨hv,_,hv0,_⟩ := bounds h₁
  obtain ⟨hy,_,hy0,hy1⟩ := bounds h₂
  obtain ⟨hn,hy3⟩ := mod_three h₂ ho'
  have hv3 := (mod_three h₁ ho).2
  have hsplit := positive_split hN (positive_odd hN hp).2.2 hy
    (r := c-1) (by rw [hci]; exact (positive_val hN hp).1)
  have hU : ∃ U, U < 2*N ∧ 2^(c-1) ∣ U ∧ ¬3 ∣ U ∧ SameSignClass N (2^h*v) U ∧
      2*N*U+2^c*2^d = N*(2^c+2^d)+U^2 := by
    rcases hsplit with h|h
    · refine ⟨N+y,by omega,h,?_,?_,?_⟩
      · exact fun ht => hn ((Nat.dvd_add_iff_left hy3).mpr ht)
      · unfold SameSignClass at hr ⊢
        rwa [Nat.cast_add,ZMod.natCast_self,zero_add]
      · have he : (N+y)+(N-y) = 2*N := by omega
        linarith only [hy1,congrArg (fun x => (N+y)*x) he]
    · refine ⟨N-y,by omega,h,?_,?_,hy0⟩
      · rwa [Nat.dvd_sub_iff_left hy.le hy3]
      · unfold SameSignClass at hr ⊢
        rw [Nat.cast_sub hy.le,ZMod.natCast_self,zero_sub,neg_neg]
        exact Or.symm hr
  obtain ⟨U,hU,hdiv,hu3,hur,hu⟩ := hU
  have ht : 1 < 2^h := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hm
  have hlt := hU.trans_le (Nat.mul_le_mul_right N ht)
  have he := lift_sign hv hv3 ((Nat.coprime_two_left.mpr hN).pow_left h) hlt hu3
    (dvd_trans (Nat.pow_dvd_pow _ (by omega : h ≤ c-1)) hdiv) hur
  have hac : c = h+1 := by
    by_contra hn'
    have hd := dvd_trans (Nat.pow_dvd_pow _ (show h+1 ≤ c-1 by omega)) hdiv
    rw [he,pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at hd
    have hOdd := (zero_even hN h₁).2
    rw [Nat.odd_iff] at hOdd
    omega
  have hcd := h₂.1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show h ≤ d by omega)
  have hkb : b = k+1 := by omega
  have hk' : 1 < 2^k := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show 0 < k by omega)
  rw [he,hac,hk,pow_succ',pow_add] at hu
  rw [pow_zero,one_mul,hkb,pow_succ'] at hv0
  obtain ⟨hk2,hn'⟩ := rigidity (show 0 < N by omega) ht hk' hv0 hu
  have hkh := (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp hk2
  rw [← pow_mul, show k*2=2*h by omega] at hn'
  exact ⟨by omega,hn',by omega,hac,by omega⟩

end ZeroRoots

open ZeroRoots

theorem normalized_odd_binary_pairs {N a b c d v y h : ℕ} (hN : Odd N)
    (h₁ : BinaryPair N a b v) (h₂ : BinaryPair N c d y) (ho : Odd (a+b))
    (hs : c+d=a+b+2*h) (hr : SameSignClass N (2^h*v) y) :
    (a = c ∧ b = d) ∨
    (2 ≤ h ∧ N = 2^(2*h)+1 ∧ a=0 ∧ b=h+1 ∧ c=h+1 ∧ d=2*h) := by
  have ho' : Odd (c+d) := by rw [Nat.odd_iff] at ho ⊢; omega
  by_cases hc : c = 0
  · subst c
    exact Or.inl (backward hN h₁ h₂ ho ho' hs hr)
  by_cases ha : a = 0
  · subst a
    obtain ⟨hle,he,hb,hc',hd⟩ := mixed hN h₁ h₂ (by omega) ho ho' hs hr
    exact Or.inr ⟨hle,he,rfl,hb,hc',hd⟩
  obtain ⟨he,hf,_⟩ := normalized_pairs_injective hN
    (show PowerPair N a b v from ⟨by omega,h₁⟩)
    (show PowerPair N c d y from ⟨by omega,h₂⟩) hs hr
  exact Or.inl ⟨he,hf⟩

namespace ZeroRoots

private theorem binary_square_mod {N a b v : ℕ} (h : BinaryPair N a b v) :
    (v : ZMod N)^2 = 2^(a+b) := by
  obtain ⟨hab,hb,he⟩ := h
  have ha := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hab).trans hb
  rw [← Nat.cast_pow, ← he, Nat.cast_mul, Nat.cast_sub ha.le, Nat.cast_sub hb.le,
    ZMod.natCast_self, zero_sub, zero_sub, neg_mul_neg, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]

private theorem pp_sign_aux {p m x y : ℕ} (hp : p.Prime) (ho : Odd p) (hxy : y ≤ x)
    (hx : ¬ p ∣ x) (he : (x : ZMod (p^m))^2 = (y : ZMod (p^m))^2) :
    SameSignClass (p^m) x y := by
  have hd : p^m ∣ (x-y)*(x+y) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hxy, Nat.cast_add,
      mul_comm, ← sq_sub_sq, he, sub_self]
  by_cases h : p ∣ x+y
  · have h' : ¬ p ∣ x-y := by
      intro h'
      have h2 := dvd_add h h'
      rw [show x+y+(x-y) = 2*x by omega] at h2
      exact hp.not_dvd_mul (hp.coprime_iff_not_dvd.mp (Nat.coprime_two_right.mpr ho)) hx h2
    have hs := (hp.coprime_pow_of_not_dvd h').symm.dvd_of_dvd_mul_left hd
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add] at hs
    exact Or.inr (eq_neg_of_add_eq_zero_left hs)
  have hs := (hp.coprime_pow_of_not_dvd h).symm.dvd_of_dvd_mul_right hd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hxy] at hs
  exact Or.inl (sub_eq_zero.mp hs)

private theorem pp_sign {p m x y e : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (hx : (x : ZMod (p^m))^2 = 2^e) (hy : (y : ZMod (p^m))^2 = 2^e) :
    SameSignClass (p^m) x y := by
  have aux : ∀ z : ℕ, (z : ZMod (p^m))^2 = 2^e → ¬ p ∣ z := by
    intro z hz hd
    rw [← Nat.cast_ofNat (R := ZMod (p^m)) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow] at hz
    have h := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz).of_dvd (dvd_pow_self p hm.ne')
    have h2 : p ∣ (2:ℕ)^e := by
      rw [Nat.dvd_iff_mod_eq_zero, ← h]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow hd (by decide : 2 ≠ 0))
    exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_two_right.mpr ho).pow_right e) h2
  rcases le_total y x with h|h
  · exact pp_sign_aux hp ho h (aux x hx) (hx.trans hy.symm)
  rcases pp_sign_aux hp ho h (aux y hy) (hy.trans hx.symm) with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

private theorem pp_even {p m a b v : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 0 < m)
    (h : BinaryPair (p^m) a b v) (he : ¬Odd (a+b)) :
    a=0 ∧ p^m = 2^b+1 := by
  have ha : a=0 := by
    by_contra hn
    exact he (prime_power_pair_odd hp ho hm (show PowerPair (p^m) a b v from ⟨by omega,h⟩))
  subst a
  refine ⟨rfl,?_⟩
  rw [Nat.odd_iff] at he
  let k := b/2
  have hb := h.1
  have hk : b=2*k := by dsimp [k]; omega
  have hh : ((↑(2^k : ℕ) : ZMod (p^m)))^2 = 2^(0+b) := by
    rw [zero_add,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,show k*2=b by omega]
  have hr := pp_sign hp ho hm (binary_square_mod h) hh
  have hlt := (bounds h).1
  have hlt' := (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
    (show k < b by omega)).trans h.2.1
  have hv : v=2^k := by
    rcases hr with hr|hr
    · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hr).eq_of_lt_of_lt hlt hlt'
    have hsum : p^m ∣ v+2^k := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hr,neg_add_cancel]
    have hpos := Nat.two_pow_pos k
    have hf := Nat.eq_of_dvd_of_lt_two_mul (show v+2^k ≠ 0 by omega) hsum (by omega)
    have hd : 2 ∣ (2:ℕ)^k := dvd_pow_self 2 (by omega)
    have hd' := (zero_even ho.pow h).1
    have hO : Odd (p^m) := ho.pow
    rw [Nat.odd_iff] at hO
    omega
  obtain ⟨_,hn,hv'⟩ := h
  rw [pow_zero,hv,← pow_mul,show k*2=b by omega] at hv'
  have hle := Nat.mul_le_mul_left (p^m-1) (show 1 ≤ p^m-2^b by omega)
  rw [mul_one,hv'] at hle
  omega

private theorem pp_ordered_odd {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) a b v) (h₂ : BinaryPair (p^m) c d y)
    (h₃ : Odd (a+b)) (h₄ : Odd (c+d)) (hle : a+b ≤ c+d) :
    (a=c ∧ b=d) ∨ (0<c ∧ ∃ r, 2 ≤ r ∧ p^m=2^(2*r)+1) := by
  let j := (c+d-(a+b))/2
  have hs : c+d = a+b+2*j := by
    rw [Nat.odd_iff] at h₃ h₄
    dsimp [j]
    omega
  have he : (((2^j*v : ℕ) : ZMod (p^m)))^2 = 2^(c+d) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,binary_square_mod h₁,
      ← pow_mul,← pow_add,show j*2+(a+b)=c+d by omega]
  rcases normalized_odd_binary_pairs ho.pow h₁ h₂ h₃ hs
      (pp_sign hp ho hm he (binary_square_mod h₂)) with h|⟨hj,hn,_,_,hc,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega,j,hj,hn⟩

private theorem five {N a b v : ℕ} (hN : N=5) (h : BinaryPair N a b v) :
    a=0 ∧ b=2 := by
  subst N
  obtain ⟨hab,hb,hv⟩ := h
  have hb3 : b<3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (hb.trans (by decide))
  have H : (a=0 ∧ b=2) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) := by omega
  rcases H with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · have he : v^2=12 := hv.symm
    rcases lt_or_ge v 4 with hl|hl
    · have := Nat.pow_le_pow_left (show v ≤ 3 by omega) 2
      omega
    · have := Nat.pow_le_pow_left hl 2
      omega
  · have he : v^2=3 := hv.symm
    rcases lt_or_ge v 2 with hl|hl
    · have := Nat.pow_le_pow_left (show v ≤ 1 by omega) 2
      omega
    · have := Nat.pow_le_pow_left hl 2
      omega

private theorem even_exception {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) a b v) (h₂ : BinaryPair (p^m) c d y)
    (h₃ : ¬Odd (a+b)) (hne : ¬(a=c ∧ b=d)) :
    ∃ r, 2 ≤ r ∧ p^m=2^(2*r)+1 := by
  obtain ⟨rfl,hn⟩ := pp_even hp ho hm h₁ h₃
  have hab := h₁.1
  rw [Nat.odd_iff] at h₃
  have hb : b ≠ 2 := by
    intro he
    rw [he] at hn
    have hc := five hn h₂
    omega
  exact ⟨b/2,by omega,by rw [← show b=2*(b/2) by omega]; exact hn⟩

end ZeroRoots

theorem prime_power_binary_pairs {p m a b c d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) a b v) (h₂ : BinaryPair (p^m) c d y) :
    (a=c ∧ b=d) ∨ ∃ r, 2 ≤ r ∧ p^m=2^(2*r)+1 := by
  by_cases he : a=c ∧ b=d
  · exact Or.inl he
  right
  by_cases h₃ : Odd (a+b)
  · by_cases h₄ : Odd (c+d)
    · rcases le_total (a+b) (c+d) with hl|hl
      · exact ((pp_ordered_odd hp ho hm h₁ h₂ h₃ h₄ hl).resolve_left he).2
      · exact ((pp_ordered_odd hp ho hm h₂ h₁ h₄ h₃ hl).resolve_left (by omega)).2
    · exact even_exception hp ho hm h₂ h₁ h₄ (by omega)
  · exact even_exception hp ho hm h₁ h₂ h₃ he

namespace ZeroRoots

private theorem squares_pair {N a b u w : ℕ} (hab : a < b) (hw : 0 < w)
    (ha : N=u^2+2^a) (hb : N=w^2+2^b) : BinaryPair N a b (u*w) := by
  have hp := Nat.pow_pos (n := 2) hw
  exact ⟨hab,by omega,by rw [show N-2^a = u^2 by omega,show N-2^b = w^2 by omega,mul_pow]⟩

private theorem odd_zero_unique {p m b d v y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (h₁ : BinaryPair (p^m) 0 b v) (h₂ : BinaryPair (p^m) 0 d y)
    (h₃ : Odd (0+b)) (h₄ : Odd (0+d)) : b=d := by
  rcases le_total (0+b) (0+d) with hl|hl
  · exact ((pp_ordered_odd hp ho hm h₁ h₂ h₃ h₄ hl).resolve_right
      (fun h => Nat.lt_irrefl _ h.1)).2
  · exact ((pp_ordered_odd hp ho hm h₂ h₁ h₄ h₃ hl).resolve_right
      (fun h => Nat.lt_irrefl _ h.1)).2.symm

end ZeroRoots

theorem prime_power_binary_family {p m r a b : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : 0 < m) (hr : 2 ≤ r) (hn : p^m=2^(2*r)+1) :
    (∃ v, BinaryPair (p^m) a b v) ↔
      (a=0 ∧ b=r+1) ∨ (a=0 ∧ b=2*r) ∨ (a=r+1 ∧ b=2*r) := by
  obtain ⟨_,h₁,h₂,ha,hb,hc⟩ := equal_multiplier_family r hr
  have hpow := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show 0 < r by omega)
  have hpos : 0 < 2^r-1 := by omega
  have hX := squares_pair h₁ hpos (hn.trans ha) (hn.trans hb)
  have hY := squares_pair (h₁.trans h₂) (by decide : 0 < 1) (hn.trans ha) (hn.trans hc)
  have hZ := squares_pair h₂ (by decide : 0 < 1) (hn.trans hb) (hn.trans hc)
  have hP : PowerPair (p^m) (r+1) (2*r) ((2^r-1)*1) := ⟨h₁,hZ⟩
  constructor
  · rintro ⟨v,h⟩
    by_cases hzero : a=0
    · subst a
      by_cases hodd : Odd (0+b)
      · have hodd' := prime_power_pair_odd hp ho hm hP
        have hodd'' : Odd (0+(r+1)) := by rw [Nat.odd_iff] at hodd' ⊢; omega
        exact Or.inl ⟨rfl,odd_zero_unique hp ho hm h hX hodd hodd''⟩
      · have he := (pp_even hp ho hm h hodd).2
        have ht : (2:ℕ)^b=2^(2*r) := by omega
        exact Or.inr (Or.inl ⟨rfl,(Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp ht⟩)
    exact Or.inr (Or.inr (prime_power_pair_unique hp ho hm
      (show PowerPair (p^m) a b v from ⟨by omega,h⟩) hP))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨_,hX⟩
    · exact ⟨_,hY⟩
    · exact ⟨_,hZ⟩

end Erdos11

#print axioms Erdos11.normalized_odd_binary_pairs
#print axioms Erdos11.prime_power_binary_pairs
#print axioms Erdos11.prime_power_binary_family
end
