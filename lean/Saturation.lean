module

public import Cover

/-!
# Prime factors of the moduli in finite exponent covers

For a minimal cover, `weighted_saturation` counts matches along an arithmetic
progression that avoids every modulus of low q-adic valuation. Taking the
largest prime divisor of any modulus then forces many distinct Wieferich
primes with that same largest order factor. This is a necessary condition
for a finite cover. Existence of such a cover remains open.
-/

@[expose] public section

namespace Erdos11

/-- The modulus of the exponent class associated with an odd prime. -/
noncomputable def squareOrder (p : ℕ) : ℕ := orderOf (2 : ZMod (p ^ 2))

/-- The base-two Wieferich condition, including the odd prime hypotheses. -/
def Wieferich (p : ℕ) : Prop := p.Prime ∧ Odd p ∧ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]

private theorem order_dvd_iff_modEq {n i : ℕ} :
    orderOf (2 : ZMod n) ∣ i ↔ 2 ^ i ≡ 1 [MOD n] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

private theorem order_dvd_units_card {n : ℕ} [NeZero n] (h : Nat.Coprime 2 n) :
    orderOf (2 : ZMod n) ∣ Fintype.card (ZMod n)ˣ := by
  have hu := (ZMod.isUnit_iff_coprime 2 n).mpr h
  rw [Nat.cast_ofNat] at hu
  apply orderOf_dvd_of_pow_eq_one
  rw [← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one]
  rfl

/-- There are exactly p nonunits modulo p², represented by 0,p,…,(p−1)p. -/
private theorem square_units_card {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
  have hlt (a : Fin p) : p * a.val < p ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left a.isLt hp.pos
  let e : Fin p ≃ {x : ZMod (p ^ 2) // p ∣ x.val} :=
    { toFun := fun a => ⟨↑(p * a.val), by
        rw [ZMod.val_natCast_of_lt (hlt a)]
        exact dvd_mul_right ..⟩
      invFun := fun x => ⟨x.val.val / p, Nat.div_lt_of_lt_mul (by
        rw [← pow_two]
        exact x.val.val_lt)⟩
      left_inv := by
        intro a
        apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast_of_lt (hlt a), Nat.mul_div_cancel_left _ hp.pos]
      right_inv := by
        intro x
        apply Subtype.ext
        dsimp only
        rw [Nat.mul_div_cancel' x.prop, ZMod.natCast_zmod_val] }
  have he (x : ZMod (p ^ 2)) : x.val.Coprime (p ^ 2) = (¬ p ∣ x.val) := by
    exact propext ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).trans
      (Nat.coprime_comm.trans hp.coprime_iff_not_dvd))
  rw [Fintype.card_congr ZMod.unitsEquivCoprime]
  simp_rw [he]
  rw [Fintype.card_subtype_compl, ← Fintype.card_congr e, Fintype.card_fin,
    ZMod.card, pow_two, Nat.mul_sub_left_distrib, mul_one]

/-- Lagrange’s theorem in the unit group modulo p². -/
theorem squareOrder_dvd {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    squareOrder p ∣ p * (p - 1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [← square_units_card hp]
  exact order_dvd_units_card (ho.coprime_two_left.pow_right 2)

theorem squareOrder_pos {p : ℕ} (hp : p.Prime) (ho : Odd p) : 0 < squareOrder p :=
  Nat.pos_of_dvd_of_pos (squareOrder_dvd hp ho) (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt))

theorem prime_order_dvd {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he (x : ZMod p) : x.val.Coprime p = (x ≠ 0) := by
    apply propext
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ne_eq, ← ZMod.val_eq_zero]
    exact not_congr ⟨fun h => by
      by_contra hn
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) x.val_lt h,
      fun h => h.symm ▸ dvd_zero p⟩
  have h := order_dvd_units_card ho.coprime_two_left
  rw [Fintype.card_congr ZMod.unitsEquivCoprime] at h
  simp_rw [he] at h
  simpa only [Fintype.card_subtype_compl (fun x : ZMod p => x = 0),
    ZMod.card, Fintype.card_subtype_eq] using h

theorem wieferich_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    Wieferich p ↔ ¬ p ∣ squareOrder p := by
  constructor
  · rintro ⟨_, _, h⟩ hd
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos Nat.one_pos) (hd.trans (order_dvd_iff_modEq.mpr h))
  · exact fun h => ⟨hp, ho, order_dvd_iff_modEq.mp
      ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left (squareOrder_dvd hp ho))⟩

/-- Away from Wieferich primes the order acquires a factor p upon lifting. -/
theorem ordinary_order_dvd {p : ℕ} (hp : p.Prime) (ho : Odd p) (hw : ¬ Wieferich p) :
    p * orderOf (2 : ZMod p) ∣ squareOrder p := by
  have hcop := (Nat.coprime_of_lt_prime (Nat.sub_pos_of_lt hp.one_lt).ne'
    (Nat.sub_lt hp.pos Nat.one_pos) hp).of_dvd_right (prime_order_dvd hp ho)
  apply hcop.mul_dvd_of_dvd_of_dvd (by_contra fun hd => hw ((wieferich_iff hp ho).mpr hd))
  exact order_dvd_iff_modEq.mpr ((order_dvd_iff_modEq.mp (dvd_refl (squareOrder p))).of_dvd
    (dvd_pow_self p (by decide : 2 ≠ 0)))

/-! ## Minimal covers and q-adic weights -/

/-- Minimality refers to deleting indices, with the assigned classes unchanged. -/
def MinimalExponentCover (P : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ExponentCover P c ∧ ∀ T ⊂ P, ¬ ExponentCover T c

/-- Every finite cover contains a nonempty inclusion-minimal one. -/
theorem minimal_exponent_subcover {P : Finset ℕ} {c : ℕ → ℕ} (hc : ExponentCover P c) :
    ∃ S ⊆ P, S.Nonempty ∧ MinimalExponentCover S c := by
  classical
  let A := P.powerset.filter (fun S => ExponentCover S c)
  have hP : P ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hc⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image A Finset.card ⟨P, hP⟩
  obtain ⟨hsub, hcov⟩ := Finset.mem_filter.mp hS
  have h := Finset.mem_powerset.mp hsub
  obtain ⟨p, hp, _⟩ := hcov 0
  refine ⟨S, h, ⟨p, hp⟩, hcov, ?_⟩
  intro T ht htc
  exact (Finset.card_lt_card ht).not_ge (hmin T (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (ht.1.trans h), htc⟩))

/-- Indices whose exponent modulus has q-adic valuation strictly above k. -/
noncomputable def orderSlice (P : Finset ℕ) (q k : ℕ) : Finset ℕ :=
  P.filter fun p => k < (squareOrder p).factorization q

/-- Along the progression with step q^k D, matches of a class of valuation v > k
have parameter values congruent modulo q^(v-k). Count them by their quotients. -/
private theorem matches_bound {q k D m : ℕ} (hq : q.Prime) (hD : q.Coprime D)
    (hk : k < m.factorization q) (a c L : ℕ) :
    ((Finset.range (q ^ (L - k))).filter fun j => a + q ^ k * D * j ≡ c [MOD m]).card ≤
      q ^ (L - m.factorization q) := by
  let v := m.factorization q
  let b := q ^ (v - k)
  conv_rhs => rw [← Finset.card_range (q ^ (L - m.factorization q))]
  apply Finset.card_le_card_of_injOn fun j => j / b
  · intro j hj
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hq.pos)).mpr
    apply lt_of_lt_of_le hj'
    dsimp only [b, v]
    rw [← pow_add]
    exact Nat.pow_le_pow_right hq.pos (by omega)
  · intro i hi j hj he
    have h := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have h' := (Nat.ModEq.add_left_cancel' a h).of_dvd (Nat.ordProj_dvd m q)
    have hv : q ^ m.factorization q = q ^ k * b := by
      dsimp only [b, v]
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    rw [hv, mul_assoc, mul_assoc] at h'
    have hr : i ≡ j [MOD b] := Nat.ModEq.cancel_left_of_coprime (hD.pow_left _)
      (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hq.ne_zero) h')
    change i % b = j % b at hr
    change i / b = j / b at he
    exact (Nat.div_add_mod i b).symm.trans (by rw [he, hr, Nat.div_add_mod])

/-- A weighted obstruction for every nonempty slice of a minimal cover.
Natural subtraction truncates at zero. For L at least every valuation v,
division by q^(L-k) gives the sum of the weights q^(-(v-k)) at least one. -/
theorem weighted_saturation {P : Finset ℕ} {c : ℕ → ℕ} {q k : ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) (hq : q.Prime)
    (hs : (orderSlice P q k).Nonempty) (L : ℕ) :
    q ^ (L - k) ≤ ∑ p ∈ orderSlice P q k, q ^ (L - (squareOrder p).factorization q) := by
  let v (p : ℕ) := (squareOrder p).factorization q
  let U := P.filter fun p => v p ≤ k
  have hu : U ⊂ P := by
    obtain ⟨p, h⟩ := hs
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp h
    exact Finset.filter_ssubset.mpr ⟨p, hm, hv.not_ge⟩
  obtain ⟨a, ha⟩ := not_forall.mp (hc.2 U hu)
  let D := ∏ p ∈ U, squareOrder p / q ^ v p
  have hD : q.Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    have hm := (Finset.mem_filter.mp h).1
    exact Nat.coprime_ordCompl hq (squareOrder_pos (hp p hm).1 (hp p hm).2).ne'
  let hits (p : ℕ) := (Finset.range (q ^ (L - k))).filter fun j =>
    a + q ^ k * D * j ≡ c p [MOD squareOrder p]
  have hcov : Finset.range (q ^ (L - k)) ⊆ (orderSlice P q k).biUnion hits := by
    intro j hj
    obtain ⟨p, hm, he⟩ := hc.1 (a + q ^ k * D * j)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hm, ?_⟩,
      Finset.mem_filter.mpr ⟨hj, he⟩⟩
    by_contra! h
    have hm' : p ∈ U := Finset.mem_filter.mpr ⟨hm, h⟩
    have hd : squareOrder p ∣ q ^ k * D :=
      (Nat.ordProj_mul_ordCompl_eq_self (squareOrder p) q) ▸
        Nat.mul_dvd_mul (pow_dvd_pow q h) (Finset.dvd_prod_of_mem
          (fun r => squareOrder r / q ^ v r) hm')
    have he' : a ≡ a + q ^ k * D * j [MOD q ^ k * D] :=
      Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
    exact ha ⟨p, hm', (he'.of_dvd hd).trans he⟩
  calc
    q ^ (L - k) = (Finset.range (q ^ (L - k))).card := (Finset.card_range _).symm
    _ ≤ ((orderSlice P q k).biUnion hits).card := Finset.card_le_card hcov
    _ ≤ ∑ p ∈ orderSlice P q k, (hits p).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun p h =>
      matches_bound hq hD (Finset.mem_filter.mp h).2 a (c p) L

/-- In particular even the slice of highest positive valuation has at least q indices. -/
theorem slice_saturation {P : Finset ℕ} {c : ℕ → ℕ} {q k : ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) (hq : q.Prime)
    (hs : (orderSlice P q k).Nonempty) : q ≤ (orderSlice P q k).card := by
  have h := weighted_saturation hp hc hq hs (k + 1)
  have hsum : (∑ p ∈ orderSlice P q k, q ^ (k + 1 - (squareOrder p).factorization q)) =
      ∑ _p ∈ orderSlice P q k, 1 := by
    apply Finset.sum_congr rfl
    intro p hm
    rw [Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hm).2, pow_zero]
  simpa only [hsum, Nat.add_sub_cancel_left, pow_one, Finset.sum_const, smul_eq_mul,
    mul_one] using h

/-- All prime divisors of the moduli in a minimal subcover are saturated. -/
theorem prime_saturation {P : Finset ℕ} {c : ℕ → ℕ} {q : ℕ}
    (hp : OddPrimes P) (hc : MinimalExponentCover P c) (hq : q.Prime)
    (hs : ∃ p ∈ P, q ∣ squareOrder p) : q ≤ (P.filter fun p => q ∣ squareOrder p).card := by
  have he : (P.filter fun p => q ∣ squareOrder p) = orderSlice P q 0 := by
    apply Finset.filter_congr
    intro p hm
    exact hq.dvd_iff_one_le_factorization (squareOrder_pos (hp p hm).1 (hp p hm).2).ne'
  rw [he]
  apply slice_saturation hp hc hq
  obtain ⟨p, hm, hd⟩ := hs
  rw [← he]
  exact ⟨p, Finset.mem_filter.mpr ⟨hm, hd⟩⟩

/-! ## The largest prime divisor -/

/-- q is the largest prime factor of the order modulo p². -/
def LargestOrderPrime (p q : ℕ) : Prop :=
  q.Prime ∧ q ∣ squareOrder p ∧ ∀ r : ℕ, r.Prime → r ∣ squareOrder p → r ≤ q

private theorem squareOrder_ne_one {p : ℕ} (hp : p.Prime) : squareOrder p ≠ 1 := by
  intro h
  have h' : 2 ^ 1 ≡ 1 [MOD p ^ 2] := order_dvd_iff_modEq.mp (dvd_of_eq h)
  have h2 : 2 < p ^ 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_left hp.two_le 2)
  rw [pow_one] at h'
  exact (by decide : 2 ≠ (1 : ℕ)) (h'.eq_of_lt_of_lt h2 (by omega))

/-- Among all prime factors of all orders, take the largest. -/
private theorem largest_order_prime {S : Finset ℕ} (hp : OddPrimes S) (hs : S.Nonempty) :
    ∃ q : ℕ, q.Prime ∧ (∃ p ∈ S, q ∣ squareOrder p) ∧
      ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ squareOrder p → r ≤ q := by
  let F := S.biUnion fun p => (squareOrder p).primeFactors
  have mem (p : ℕ) (hm : p ∈ S) (r : ℕ) (hr : r.Prime) (hd : r ∣ squareOrder p) :
      r ∈ F := Finset.mem_biUnion.mpr ⟨p, hm, Nat.mem_primeFactors.mpr
        ⟨hr, hd, (squareOrder_pos (hp p hm).1 (hp p hm).2).ne'⟩⟩
  obtain ⟨p, hm⟩ := hs
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (squareOrder_ne_one (hp p hm).1)
  have hF : F.Nonempty := ⟨r, mem p hm r hr hd⟩
  obtain ⟨w, hw, hq⟩ := Finset.mem_biUnion.mp (F.max'_mem hF)
  exact ⟨F.max' hF, Nat.prime_of_mem_primeFactors hq, ⟨w, hw, Nat.dvd_of_mem_primeFactors hq⟩,
    fun p hm r hr hd => F.le_max' _ (mem p hm r hr hd)⟩

/-- A finite cover forces at least q−1 distinct Wieferich primes with common
largest order factor q. For q = 2 no index is lost, so at least two are needed.
Each such prime w exceeds q and is 1 modulo q. -/
theorem cover_wieferich_cluster {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, max 2 (q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ LargestOrderPrime w q ∧ q < w ∧ q ∣ w - 1 := by
  obtain ⟨S, hsub, hs, hmin⟩ := minimal_exponent_subcover hc
  have hS : OddPrimes S := fun p hm => hp p (hsub hm)
  obtain ⟨q, hq, hqS, hmax⟩ := largest_order_prime hS hs
  let A := S.filter fun p => q ∣ squareOrder p
  have hA : q ≤ A.card := prime_saturation hS hmin hq hqS
  refine ⟨q, hq, A.erase q, ?_, ?_, ?_⟩
  · exact fun _ hm => hsub (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
  · have h2 := hq.two_le
    by_cases h : q ∈ A
    · have ho := Nat.odd_iff.mp (hS q (Finset.mem_filter.mp h).1).2
      rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  · intro w hw
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hw
    obtain ⟨hsw, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hw', ho⟩ := hS w hsw
    have hd' : q ∣ w - 1 := (hq.dvd_mul.mp (hd.trans (squareOrder_dvd hw' ho))).resolve_left
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hw').mp h).symm)
    have hlt := lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hw'.one_lt) hd')
      (Nat.sub_lt hw'.pos Nat.one_pos)
    exact ⟨(wieferich_iff hw' ho).mpr (fun h => hlt.not_ge (hmax w hsw w hw' h)),
      ⟨hq, hd, hmax w hsw⟩, hlt, hd'⟩

/-- A two-power cover restricts to a one-power cover by fixing the second
exponent at zero. Every prime of the latter cover belongs to the given family. -/
theorem exponent_cover_of_two_cover {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ c, ExponentCover P c := by
  apply (square_cover_iff_exponent_cover hp).mp
  refine ⟨fun p => r p + p ^ 2 - 1, fun j => ?_⟩
  obtain ⟨p, hm, he⟩ := hc (j, 0)
  have hle : 1 ≤ r p + p ^ 2 :=
    (Nat.pow_pos (n := 2) (hp p hm).1.pos).trans_le (Nat.le_add_left ..)
  refine ⟨p, hm, ?_⟩
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hle]
  exact he.trans (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _))

theorem two_cover_wieferich_cluster {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, max 2 (q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ LargestOrderPrime w q ∧ q < w ∧ q ∣ w - 1 := by
  obtain ⟨_, he⟩ := exponent_cover_of_two_cover hp hc
  exact cover_wieferich_cluster hp he

/-! ## Removing 1093 and 3511 -/

private theorem order_from_prime_divisors {p n : ℕ} (hn : 0 < n)
    (h : 2 ^ n ≡ 1 [MOD p ^ 2])
    (hd : ∀ q ∈ n.primeFactors, ¬ 2 ^ (n / q) ≡ 1 [MOD p ^ 2]) :
    squareOrder p = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · exact orderOf_dvd_iff_pow_eq_one.mp (order_dvd_iff_modEq.mpr h)
  · intro q hq hqn he
    exact hd q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩)
      (order_dvd_iff_modEq.mp (orderOf_dvd_iff_pow_eq_one.mpr he))

/-- Exact orders for the two classical base-two Wieferich primes. -/
theorem known_square_orders :
    squareOrder 1093 = 364 ∧ squareOrder 3511 = 1755 := by
  constructor <;> apply order_from_prime_divisors (by decide) <;> decide +kernel

private theorem known_largest {w q : ℕ} (hw : w = 1093 ∨ w = 3511)
    (hq : LargestOrderPrime w q) : q = 13 := by
  have h : 13 ∈ (squareOrder w).primeFactors ∧
      ∀ r ∈ (squareOrder w).primeFactors, r ≤ 13 := by
    rcases hw with rfl | rfl
    · rw [known_square_orders.1]
      decide +kernel
    · rw [known_square_orders.2]
      decide +kernel
  obtain ⟨h13, hd, hn⟩ := Nat.mem_primeFactors.mp h.1
  exact le_antisymm (h.2 q (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2.1, hn⟩))
    (hq.2.2 13 h13 hd)

/-- There must be at least two further Wieferich primes with a common largest
order factor q. If q = 13, at least ten further primes are needed. -/
theorem cover_new_wieferich {P : Finset ℕ} {c : ℕ → ℕ}
    (hp : OddPrimes P) (hc : ExponentCover P c) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, 2 ≤ W.card ∧
      (if q = 13 then 10 else q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ w ≠ 1093 ∧ w ≠ 3511 ∧ LargestOrderPrime w q := by
  obtain ⟨q, hq, W, hsub, hsize, hW⟩ := cover_wieferich_cluster hp hc
  refine ⟨q, hq, ?_⟩
  by_cases h : q = 13
  · let T := (W.erase 1093).erase 3511
    have ht : T ⊆ W := fun _ hm => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    have h10 : 10 ≤ T.card := by
      have h1 : W.card - 1 ≤ (W.erase 1093).card := Finset.pred_card_le_card_erase
      have h2 : (W.erase 1093).card - 1 ≤ T.card := Finset.pred_card_le_card_erase
      omega
    refine ⟨T, ht.trans hsub, by omega, by rwa [ite_eq_left h], ?_⟩
    intro w hm
    obtain ⟨hw, hmax, _⟩ := hW w (ht hm)
    obtain ⟨h3511, h'⟩ := Finset.mem_erase.mp hm
    exact ⟨hw, (Finset.mem_erase.mp h').1, h3511, hmax⟩
  · refine ⟨W, hsub, (le_max_left ..).trans hsize, ?_, ?_⟩
    · rw [ite_eq_right h]
      exact (le_max_right ..).trans hsize
    · intro w hm
      obtain ⟨hw, hmax, _⟩ := hW w hm
      exact ⟨hw, fun he => h (known_largest (.inl he) hmax),
        fun he => h (known_largest (.inr he) hmax), hmax⟩

/-- The same necessary condition holds for an odd-prime cover of two powers. -/
theorem two_cover_new_wieferich {P : Finset ℕ} {r : ℕ → ℕ} (hp : OddPrimes P)
    (hc : SquareCover (fun ij : ℕ × ℕ => 2 ^ ij.1 + 2 ^ ij.2) P r) :
    ∃ q : ℕ, q.Prime ∧ ∃ W ⊆ P, 2 ≤ W.card ∧
      (if q = 13 then 10 else q - 1) ≤ W.card ∧
      ∀ w ∈ W, Wieferich w ∧ w ≠ 1093 ∧ w ≠ 3511 ∧ LargestOrderPrime w q := by
  obtain ⟨_, he⟩ := exponent_cover_of_two_cover hp hc
  exact cover_new_wieferich hp he

end Erdos11

#print axioms Erdos11.squareOrder_dvd
#print axioms Erdos11.squareOrder_pos
#print axioms Erdos11.prime_order_dvd
#print axioms Erdos11.wieferich_iff
#print axioms Erdos11.ordinary_order_dvd
#print axioms Erdos11.minimal_exponent_subcover
#print axioms Erdos11.weighted_saturation
#print axioms Erdos11.slice_saturation
#print axioms Erdos11.prime_saturation
#print axioms Erdos11.cover_wieferich_cluster
#print axioms Erdos11.exponent_cover_of_two_cover
#print axioms Erdos11.two_cover_wieferich_cluster
#print axioms Erdos11.known_square_orders
#print axioms Erdos11.cover_new_wieferich
#print axioms Erdos11.two_cover_new_wieferich
