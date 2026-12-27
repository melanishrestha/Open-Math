module

public import Diagonals
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

open Finset
open scoped Classical
namespace Erdos11.Diagonal

variable {p i r s t : ℕ}

private theorem unit_coefficient (hw : Wieferich p) (hi : i < 8) : ¬p ∣ c i := by
  intro he
  have hp := hw.1
  by_cases h : i = 0
  · subst i
    exact hp.coprime_iff_not_dvd.mp hw.2.1.coprime_two_right he
  have hh : (1:ZMod p) + 2^(4*i) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (1+2^(4*i)) p).mpr he
  have hd : orderOf (2 : ZMod p) ∣ (4*i)*2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_mul,eq_neg_of_add_eq_zero_right hh,neg_one_sq]
  rw [wieferich_prime_order_eq hw] at hd
  have := Nat.le_of_dvd (by omega : 0 < 4*i*2) hd
  have := wieferich_order_lower hw
  omega

private theorem lift_pth (hp : p.Prime) (he : r ≡ s [MOD p]) :
    r^p ≡ s^p [MOD p^2] := by
  have hd := Nat.modEq_iff_dvd.mp he
  have h1 := (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow _ hp.two_le)
  have h2 : (p:ℤ)^2 ∣ p*((s:ℤ)-r) := by rw [sq]; exact mul_dvd_mul_left _ hd
  have h := hp.dvd_add_pow_sub_pow_of_dvd ((s:ℤ)-r) r h1 h2
  rw [sub_add_cancel] at h
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
  exact h

private theorem unique_lift (hp : p.Prime) (ht : t ∣ p-1) (hu : ¬p ∣ r)
    (he : r ≡ s [MOD p]) (h : r^t ≡ s^t [MOD p^2]) :
    r ≡ s [MOD p^2] := by
  have h1 : r^(p-1) ≡ s^(p-1) [MOD p^2] := by
    obtain ⟨k,hk⟩ := ht
    rw [hk,pow_mul,pow_mul]
    exact h.pow k
  have h2 := lift_pth hp he
  have h3 : r^(p-1) * r ≡ s^(p-1) * s [MOD p^2] := by
    rw [← pow_succ,← pow_succ,Nat.sub_add_cancel hp.pos]
    exact h2
  exact Nat.ModEq.cancel_left_of_coprime
    (((hp.coprime_iff_not_dvd.mpr hu).pow_left 2).pow_right (p-1))
    (h3.trans (h1.symm.mul_right s))

open Polynomial in
theorem tag_residue_count (hw : Wieferich p) (hi : i < 8) :
    ((range (p^2)).filter fun r => i ∈ tags p r).card ≤ squareOrder p := by
  let t := squareOrder p
  have ht : 0 < t := squareOrder_pos hw.1 hw.2.1
  have hd : t ∣ p-1 := by
    unfold t
    rw [← wieferich_prime_order_eq hw]
    exact prime_order_dvd hw.1 hw.2.1
  let : Fact p.Prime := ⟨hw.1⟩
  let f := X^t - C ((c i : ZMod p)^t)
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero ht _
  have hb : f.roots.toFinset.card ≤ t :=
    f.roots.toFinset_card_le.trans ((card_roots' f).trans_eq (natDegree_X_pow_sub_C _))
  have h2 : p ∣ p^2 := dvd_pow_self _ (by decide : 2 ≠ 0)
  refine le_trans (card_le_card_of_injOn (fun r => (r:ZMod p)) ?_ ?_) hb
  · intro r rh
    have hm : c i ^ t ≡ r^t [MOD p^2] := (mem_filter.mp (mem_filter.mp rh).2).2
    have he := hm.symm.of_dvd h2
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow] at he
    exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (by
      rw [IsRoot.def]
      simp only [f,eval_sub,eval_pow,eval_X,eval_C,he,sub_self]))
  intro r rh s sh he
  have hr : c i ^ t ≡ r^t [MOD p^2] := (mem_filter.mp (mem_filter.mp rh).2).2
  have hs : c i ^ t ≡ s^t [MOD p^2] := (mem_filter.mp (mem_filter.mp sh).2).2
  have hu : ¬p ∣ r := fun h => unit_coefficient hw hi
    (hw.1.dvd_of_dvd_pow ((hr.dvd_iff h2).mpr (dvd_pow h ht.ne')))
  exact (unique_lift hw.1 hd hu ((ZMod.natCast_eq_natCast_iff ..).mp he) (hr.symm.trans hs))
    |>.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp rh).1) (mem_range.mp (mem_filter.mp sh).1)

noncomputable def score (p r : ℕ) : ℚ := 364*∑ i ∈ range 8, weight p r i

theorem score_nonneg (p r : ℕ) : 0 ≤ score p r := by
  unfold score
  refine mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ?_)
  unfold weight
  split <;> positivity

theorem score_le_one (hw : Wieferich p) (r : ℕ) : score p r ≤ 1 := by
  unfold score weight
  linarith only [weight_bound hw r]

theorem score_mod (he : r ≡ s [MOD p^2]) : score p r = score p s := by
  have ht : tags p r = tags p s := by
    ext i
    rw [tags,tags,mem_filter,mem_filter]
    exact and_congr_right fun _ => ⟨fun h => h.trans (he.pow _),fun h => h.trans (he.symm.pow _)⟩
  simp only [score,weight,ht]

theorem score_sum (hw : Wieferich p) :
    ∑ r ∈ range (p^2), score p r ≤ 2912 := by
  have hh (i) (ih : i ∈ range 8) : (∑ r ∈ range (p^2), weight p r i) ≤ 1 := by
    have ht := squareOrder_pos hw.1 hw.2.1
    unfold weight
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast tag_residue_count hw (mem_range.mp ih)
  rw [show (∑ r ∈ range (p^2), score p r) = 364 * (∑ i ∈ range 8, ∑ r ∈ range (p^2), weight p r i)
      by unfold score; rw [← mul_sum,sum_comm]]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum hh) (by norm_num : (0:ℚ) ≤ 364)).trans
    (by norm_num [sum_const])

#print axioms Erdos11.Diagonal.tag_residue_count
#print axioms Erdos11.Diagonal.score_nonneg
#print axioms Erdos11.Diagonal.score_le_one
#print axioms Erdos11.Diagonal.score_mod
#print axioms Erdos11.Diagonal.score_sum

end Erdos11.Diagonal
end

@[expose] public section
open Finset
open scoped Classical
namespace Erdos11.Diagonal

variable {k N d p : ℕ} {P X : Finset ℕ}

private theorem count_class (hd : 0 < d) (hdiv : d ∣ N) (hX : X ⊆ range N)
    (he : ∀ m ∈ X, ∀ n ∈ X, m ≡ n [MOD d]) :
    d * X.card ≤ N := by
  have h : X.card ≤ (range (N/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n nh
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hd,Nat.div_mul_cancel hdiv]
      exact mem_range.mp (hX nh)
    intro m mh n nh h
    have he' : m%d = n%d := he m mh n nh
    change m/d = n/d at h
    rw [← Nat.mod_add_div m d,he',h,Nat.mod_add_div]
  rw [card_range] at h
  exact (Nat.mul_le_mul_left d h).trans_eq (Nat.mul_div_cancel' hdiv)

private theorem score_fiber {f : ℕ → ℕ → ℚ} {b : ℕ}
    (f₀ : ∀ p n, 0 ≤ f p n)
    (fe : ∀ {p r s}, r ≡ s [MOD p^2] → f p r = f p s)
    (fs : ∀ {p}, Wieferich p → ∑ r ∈ range (p^2), f p r ≤ b)
    (hw : Wieferich p) {A B : ℚ} (hB : 0 ≤ B)
    (hb : ∀ r ∈ range (p^2), A * ((X.filter (fun n => n%p^2 = r)).card:ℚ) ≤ B) :
    A * (∑ n ∈ X, f p n) ≤ B*b := by
  have hm (n) (_ : n ∈ X) : n%p^2 ∈ range (p^2) :=
    mem_range.mpr (Nat.mod_lt _ (pow_pos hw.1.pos _))
  rw [← sum_fiberwise_of_maps_to hm (f p), mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fs hw) hB)
  rw [mul_sum]
  apply sum_le_sum
  intro r rh
  have he : (∑ n ∈ X with n%p^2 = r, f p n) =
      ((X.filter (fun n => n%p^2 = r)).card:ℚ) * f p r := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun n nh => fe (by
      rw [← (mem_filter.mp nh).2]
      exact (Nat.mod_modEq _ _).symm)
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb r rh) (f₀ ..)

private theorem score_tail (hP : ∀ p ∈ P, 100000 < p) {B : ℚ} (hB : 0 ≤ B)
    (g : ℕ → ℚ) (hg : ∀ p ∈ P, g p * (p:ℚ)^2 ≤ B) :
    100000 * (∑ p ∈ P, g p) ≤ B := by
  have hh (p) (ph : p ∈ P) : g p ≤ B*(1/(p:ℚ)^2) := by
    have hp : 0 < p := (by decide : 0 < 100000).trans (hP p ph)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact hg p ph
  have h := sum_le_sum hh
  rw [← mul_sum] at h
  linarith only [h.trans (mul_le_mul_of_nonneg_left (reciprocal_squares P 100000
    (by decide) hP) hB)]

private theorem weighted_crt {f : ℕ → ℕ → ℚ} {b : ℕ}
    (f₀ : ∀ p n, 0 ≤ f p n)
    (fe : ∀ {p r s}, r ≡ s [MOD p^2] → f p r = f p s)
    (fs : ∀ {p}, Wieferich p → ∑ r ∈ range (p^2), f p r ≤ b)
    (f₁ : ∀ {p}, Wieferich p → ∀ n, f p n ≤ 1)
    (k : ℕ) (hd : 0 < d) (hdiv : d ∣ N) (hX : X ⊆ range N)
    (he : ∀ m ∈ X, ∀ n ∈ X, m ≡ n [MOD d])
    (hp : ∀ p ∈ P, Wieferich p ∧ 100000 < p ∧ p^2 ∣ N ∧ d.Coprime p)
    (hc : ∀ n ∈ X, (k:ℚ) ≤ ∑ p ∈ P, f p n) :
    (100000:ℚ)^k * k.factorial * d * X.card ≤ (b:ℚ)^k * N := by
  induction k generalizing d X P with
  | zero =>
    simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul] using
      (show (d:ℚ)*X.card ≤ N by exact_mod_cast count_class hd hdiv hX he)
  | succ k ih =>
    let A := (100000:ℚ)^k * k.factorial * d
    let B := (b:ℚ)^k * N
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have hg (p) (ph : p ∈ P) :
        A * (∑ n ∈ X, f p n) * (p:ℚ)^2 ≤ B*b := by
      obtain ⟨hw,_,hl,hcop⟩ := hp p ph
      have hcop' := hcop.pow_right 2
      rw [mul_right_comm]
      apply score_fiber f₀ fe fs hw hB
      intro r _
      have hh : d*p^2 ∣ N := hcop'.mul_dvd_of_dvd_of_dvd hdiv hl
      let Y := X.filter fun n => n%p^2 = r
      have he' : ∀ m ∈ Y, ∀ n ∈ Y, m ≡ n [MOD d*p^2] := by
        intro m mh n nh
        obtain ⟨mh,hm⟩ := mem_filter.mp mh
        obtain ⟨nh,hn⟩ := mem_filter.mp nh
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop').mp
          ⟨he m mh n nh,hm.trans hn.symm⟩
      have hp' (q) (qh : q ∈ P.erase p) :
          Wieferich q ∧ 100000 < q ∧ q^2 ∣ N ∧ (d*p^2).Coprime q := by
        obtain ⟨hne,qh⟩ := mem_erase.mp qh
        obtain ⟨hw',hq',hl',hcop''⟩ := hp q qh
        exact ⟨hw',hq',hl',hcop''.mul_left
          (((Nat.coprime_primes hw.1 hw'.1).mpr (Ne.symm hne)).pow_left 2)⟩
      have hc' (n) (nh : n ∈ Y) : (k:ℚ) ≤ ∑ q ∈ P.erase p, f q n := by
        have hu := hc n (mem_filter.mp nh).1
        rw [← add_sum_erase P (fun q => f q n) ph,Nat.cast_succ] at hu
        linarith only [hu,f₁ hw n]
      have hi := ih (Nat.mul_pos hd (pow_pos hw.1.pos 2)) hh
        ((filter_subset _ _).trans hX) he' hp' hc'
      unfold A B
      rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc] at hi
      exact hi
    have hh := score_tail (fun p ph => (hp p ph).2.1) (mul_nonneg hB (by positivity))
      (fun p => A * (∑ n ∈ X, f p n)) hg
    rw [← mul_sum,sum_comm] at hh
    have hu := sum_le_sum hc
    rw [sum_const,nsmul_eq_mul,Nat.cast_succ] at hu
    calc
      _ = 100000*(A*(X.card*((k:ℚ)+1))) := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
        unfold A
        ring
      _ ≤ 100000*(A*(∑ n ∈ X, ∑ p ∈ P, f p n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hA) (by norm_num)
      _ ≤ B*b := hh
      _ = _ := by unfold B; rw [pow_succ]; ring

theorem score_moment {f : ℕ → ℕ → ℚ} {b : ℕ}
    (f₀ : ∀ p n, 0 ≤ f p n)
    (fe : ∀ {p r s}, r ≡ s [MOD p^2] → f p r = f p s)
    (fs : ∀ {p}, Wieferich p → ∑ r ∈ range (p^2), f p r ≤ b)
    (f₁ : ∀ {p}, Wieferich p → ∀ n, f p n ≤ 1)
    (k : ℕ) (hX : X ⊆ range N)
    (hp : ∀ p ∈ P, Wieferich p ∧ 100000 < p ∧ p^2 ∣ N)
    (hc : ∀ n ∈ X, (k:ℚ) ≤ ∑ p ∈ P, f p n) :
    100000^k * k.factorial * X.card ≤ b^k * N := by
  have h := weighted_crt f₀ fe fs f₁ k Nat.one_pos (one_dvd N) hX
    (fun _ _ _ _ => by simp [Nat.ModEq,Nat.mod_one])
    (fun p ph => ⟨(hp p ph).1,(hp p ph).2.1,(hp p ph).2.2,Nat.coprime_one_left _⟩) hc
  rw [Nat.cast_one,mul_one] at h
  exact_mod_cast h

#print axioms Erdos11.Diagonal.score_moment
end Erdos11.Diagonal
end

@[expose] public section

namespace Erdos11.Diagonal

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem score_decimal :
    10^7930 * 2912^1818 ≤ 100000^1818 * Nat.factorial 1818 := by
  decide +kernel

#print axioms Erdos11.Diagonal.score_decimal

end Erdos11.Diagonal
end

@[expose] public section

open Finset Filter Topology
open scoped Classical
namespace Erdos11
namespace Diagonal

variable {N : ℕ} {P X : Finset ℕ}

private theorem threshold (hp : OddPrimes P) {n : ℕ}
    (hc : SquareCover (fun ij : ℕ × ℕ => 2^ij.1+2^ij.2) P (fun _ => n)) :
    1818 ≤ ∑ p ∈ (P.filter Wieferich).filter (fun p => 100000 < p), score p n := by
  let W := P.filter Wieferich
  let E := W.filter (fun p => ¬100000 < p)
  have hs : E ⊆ {1093,3511} := by
    intro p ph
    obtain ⟨ph,hle⟩ := mem_filter.mp ph
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr fun h1 => Classical.byContradiction fun h2 =>
      hle (wieferich_gt (mem_filter.mp ph).2 h1 h2)
  have hE : E.card ≤ 2 := (card_le_card hs).trans (by decide)
  have he : (∑ p ∈ E, score p n) ≤ 2 := by
    refine (sum_le_sum (fun p ph => score_le_one (mem_filter.mp (mem_filter.mp ph).1).2 n)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hE
  have hh : 1820 < ∑ p ∈ W, score p n := by
    unfold score
    rw [← mul_sum]
    exact adjusted_budget hp hc
  rw [← sum_filter_add_sum_filter_not W (fun p => 100000 < p)] at hh
  unfold E W at he
  unfold W at hh
  linarith only [he,hh]

private theorem active_cover (hN : 0 < N) {n : ℕ} (ho : Odd n)
    (h : ∀ t, ¬Two (n+N*t)) :
    SquareCover (fun ij : ℕ × ℕ => 2^ij.1+2^ij.2)
      (N.primeFactors.filter fun p => Odd p ∧ p^2 ∣ N) (fun _ => n) := by
  let P := N.primeFactors.filter fun p => Odd p ∧ p^2 ∣ N
  have hp : OddPrimes P := fun _ ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1,(mem_filter.mp ph).2.1⟩
  apply (two_cover_iff_period hp _).mpr
  intro i j hi _ hj _
  let f := fun z : ℕ × ℕ => 2^z.1 + 2^z.2
  have ha (t : ℕ) : Avoids f (n+N*t) := fun z k hk he =>
    h t ⟨k,z.1,z.2,hk,he.trans (add_assoc ..).symm⟩
  obtain ⟨p,ph,hd,he⟩ := (avoids_progression_iff f n hN).mp ha (i,j)
  have hp' : Odd p := by
    apply ph.odd_of_ne_two
    rintro rfl
    have hv : 2 ∣ f (i,j) := dvd_add (dvd_pow_self 2 (by omega : i ≠ 0))
      (dvd_pow_self 2 (by omega : j ≠ 0))
    have hd' := (he.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp hv
    rw [Nat.odd_iff] at ho
    omega
  exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨ph,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd,hN.ne'⟩,hp',hd⟩,he⟩

set_option exponentiation.threshold 2048 in
theorem two_residue_moment (hN : 0 < N) (hX : X ⊆ range N)
    (hf : ∀ n ∈ X, Odd n ∧ ∀ t, ¬Two (n+N*t)) :
    100000^1818 * Nat.factorial 1818 * X.card ≤ 2912^1818 * N := by
  let P := N.primeFactors.filter fun p => Odd p ∧ p^2 ∣ N
  let W := (P.filter Wieferich).filter fun p => 100000 < p
  have hp : OddPrimes P := fun _ ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1,(mem_filter.mp ph).2.1⟩
  refine score_moment (b := 2912) (P:=W) score_nonneg score_mod score_sum score_le_one _ hX ?_ ?_
  · intro p ph
    obtain ⟨ph,hl⟩ := mem_filter.mp ph
    obtain ⟨ph,hw⟩ := mem_filter.mp ph
    exact ⟨hw,hl,(mem_filter.mp ph).2.2⟩
  intro n nh
  rw [Nat.cast_ofNat]
  exact threshold hp (active_cover hN (hf _ nh).1 (hf _ nh).2)

end Diagonal

private theorem decimal_transfer {A B C X N : ℕ} (hB : 0 < B)
    (ha : A*B ≤ C) (hc : C*X ≤ B*N) : A*X ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ hB
  rw [← mul_assoc,mul_comm B A]
  exact (Nat.mul_le_mul_right X ha).trans hc

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem two_residue_rarity {N : ℕ} {X : Finset ℕ} (hN : 0 < N) (hX : X ⊆ range N)
    (hf : ∀ n ∈ X, Odd n ∧ ∀ t, ¬Two (n+N*t)) :
    10^7930 * X.card ≤ N := by
  exact @decimal_transfer (10^7930) (2912^1818) (100000^1818*Nat.factorial 1818) X.card N
    (pow_pos (by decide : 0 < 2912) 1818) Diagonal.score_decimal
    (Diagonal.two_residue_moment hN hX hf)

private theorem density_bound {ι : Type} (f : ι → ℕ) (F : ℕ → Prop) (e : ℕ)
    (he : (fun n => Odd n ∧ Avoids f n) = (fun n => Odd n ∧ F n))
    (hr : ∀ {N : ℕ} {X : Finset ℕ}, 0 < N → X ⊆ range N →
      (∀ n ∈ X, Odd n ∧ ∀ t, F (n+N*t)) → 10^e * X.card ≤ N) :
    ∃ d : ℝ, Tendsto (frequency (fun n => Odd n ∧ F n)) atTop (𝓝 d) ∧
      d ≤ 1 / 10^e := by
  have h := failure_density f
  dsimp only at h
  rw [he] at h
  refine ⟨_,h,csSup_le ⟨0,1,by decide,∅,empty_subset _,by simp,by simp⟩ ?_⟩
  rintro x ⟨N,hN,X,hX,hs,rfl⟩
  have hf (n) (nh : n ∈ X) : Odd n ∧ ∀ t, F (n+N*t) := by
    have he := Nat.mod_eq_of_lt (mem_range.mp (hX nh))
    exact ⟨(hs n (by rwa [he])).1,fun t => (hs _ (by rwa [Nat.add_mul_mod_self_left,he])).2⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hr hN hX hf

theorem two_failure_density_upper :
    ∃ d : ℝ, Tendsto (frequency (fun n => Odd n ∧ ¬Two n)) atTop (𝓝 d) ∧
      d ≤ 1 / 10^7930 := by
  let f := fun ij : ℕ × ℕ => 2^ij.1+2^ij.2
  let S := fun n => Odd n ∧ ¬Two n
  have he : (fun n => Odd n ∧ Avoids f n) = S := by
    funext n
    apply propext
    refine and_congr_right fun _ => ?_
    constructor
    · rintro h ⟨k,i,j,hk,he⟩
      exact h (i,j) k hk (he.trans (add_assoc ..))
    · exact fun h z k hk he => h ⟨k,z.1,z.2,hk,he.trans (add_assoc ..).symm⟩
  exact density_bound f (fun n => ¬Two n) 7930 he two_residue_rarity

#print axioms Erdos11.Diagonal.two_residue_moment
#print axioms Erdos11.two_residue_rarity
#print axioms Erdos11.two_failure_density_upper

end Erdos11
end

@[expose] public section
open Finset Filter Topology
open scoped Classical
namespace Erdos11
namespace Diagonal

variable {p n N : ℕ} {P X : Finset ℕ}

noncomputable def oneScore (p n : ℕ) : ℚ := 364*weight p n 0

private theorem one_nonneg (p n : ℕ) : 0 ≤ oneScore p n := by
  unfold oneScore weight
  split <;> positivity

private theorem one_le (hp : Wieferich p) (n : ℕ) : oneScore p n ≤ 1 := by
  unfold oneScore weight
  split
  · rw [← mul_div_assoc,mul_one,div_le_iff₀
      (by exact_mod_cast squareOrder_pos hp.1 hp.2.1),one_mul]
    exact_mod_cast wieferich_order_lower hp
  norm_num

private theorem one_mod {r s : ℕ} (he : r ≡ s [MOD p^2]) : oneScore p r = oneScore p s := by
  have ht : tags p r = tags p s := by
    ext i
    rw [tags,tags,mem_filter,mem_filter]
    exact and_congr_right fun _ => ⟨fun h => h.trans (he.pow _),fun h => h.trans (he.symm.pow _)⟩
  simp only [oneScore,weight,ht]

private theorem one_sum (hp : Wieferich p) : ∑ n ∈ range (p^2), oneScore p n ≤ 364 := by
  have ht := squareOrder_pos hp.1 hp.2.1
  unfold oneScore weight
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  conv_rhs => rw [← mul_one (364:ℚ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast tag_residue_count hp (by decide : 0 < 8)

private theorem active_one (hN : 0 < N) (ho : Odd n) (h : ∀ t, ¬One (n+N*t)) :
    let P := N.primeFactors.filter fun p => Odd p ∧ p^2 ∣ N
    ∃ c, ExponentCover (P.filter fun p => 0 ∈ tags p n) c := by
  intro P
  have hp : OddPrimes (P.filter fun p => 0 ∈ tags p n) := by
    intro p ph
    obtain ⟨ph,hh⟩ := mem_filter.mp (mem_filter.mp ph).1
    exact ⟨Nat.prime_of_mem_primeFactors ph,hh.1⟩
  have ha : ∀ t, Avoids (fun i : ℕ => 2^(i+1)) (n+N*t) :=
    fun t i k hk he => h t ⟨k,i+1,hk,he⟩
  apply (square_cover_iff_exponent_cover hp).mp
  refine ⟨fun p => (n+p^2)/2, fun i => ?_⟩
  obtain ⟨p,ph,hd,he⟩ := (avoids_progression_iff _ n hN).mp ha i
  have hpo : Odd p := by
    apply ph.odd_of_ne_two
    rintro rfl
    exact ho.not_two_dvd_nat ((he.dvd_iff (by decide : 2 ∣ (2:ℕ)^2)).mp
      (dvd_pow_self 2 (Nat.succ_ne_zero i)))
  have hx : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨ph,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd,hN.ne'⟩,hpo,hd⟩
  have ht : 2^squareOrder p ≡ 1 [MOD p^2] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    exact pow_orderOf_eq_one _
  have hh : 0 ∈ tags p n := by
    refine mem_filter.mpr ⟨mem_range.mpr (by decide),?_⟩
    change 2^squareOrder p ≡ n^squareOrder p [MOD p^2]
    apply ht.trans
    apply Nat.ModEq.trans _ (he.pow _)
    rw [← pow_mul,pow_mul']
    simpa only [one_pow] using ht.symm.pow (i+1)
  refine ⟨p,mem_filter.mpr ⟨hx,hh⟩,?_⟩
  have ho2 : Odd (p^2) := hpo.pow
  apply Nat.ModEq.cancel_left_of_coprime ho2.coprime_two_right
  rw [Nat.mul_div_cancel' (ho.add_odd ho2).two_dvd, ← pow_succ']
  exact Nat.modEq_add_modulus_iff.mpr he

private theorem one_threshold (hp : OddPrimes P)
    (hc : ∃ c, ExponentCover (P.filter fun p => 0 ∈ tags p n) c) :
    241 ≤ ∑ p ∈ (P.filter Wieferich).filter (fun p => 100000 < p), oneScore p n := by
  let U := P.filter fun p => 0 ∈ tags p n
  let W := U.filter Wieferich
  let V := (W.erase 1093).erase 3511
  let T := (P.filter Wieferich).filter (fun p => 100000 < p)
  have hu : OddPrimes U := fun p ph => hp p (mem_filter.mp ph).1
  obtain ⟨c, hc⟩ := hc
  have h0 := lt_of_lt_of_le (mass_needed_for_cover hu hc) (weight_erase W 1093)
  have h1 := weight_erase (W.erase 1093) 3511
  rw [known_square_orders.1] at h0
  rw [known_square_orders.2] at h1
  have hs : V ⊆ T := by
    intro p ph
    obtain ⟨h2,ph⟩ := mem_erase.mp ph
    obtain ⟨h3,ph⟩ := mem_erase.mp ph
    obtain ⟨ph,hw⟩ := mem_filter.mp ph
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ph).1,hw⟩,wieferich_gt hw h3 h2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun p => oneScore p n) hs
    (fun _ _ _ => one_nonneg ..))
  have h2 : (∑ p ∈ V, oneScore p n) = 364*(∑ p ∈ V, 1/(squareOrder p:ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p ph
    have hv : p ∈ W := mem_of_mem_erase (mem_of_mem_erase ph)
    rw [oneScore,weight,ite_eq_left (mem_filter.mp (mem_filter.mp hv).1).2]
  rw [h2]
  unfold V
  norm_num at h0 h1 ⊢
  linarith only [h0,h1]

theorem one_residue_moment (hN : 0 < N) (hX : X ⊆ range N)
    (hf : ∀ n ∈ X, Odd n ∧ ∀ t, ¬One (n+N*t)) :
    100000^241 * Nat.factorial 241 * X.card ≤ 364^241 * N := by
  let P := N.primeFactors.filter fun p => Odd p ∧ p^2 ∣ N
  let W := (P.filter Wieferich).filter fun p => 100000 < p
  have hp : OddPrimes P := fun _ ph =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1,(mem_filter.mp ph).2.1⟩
  refine score_moment (b := 364) (P:=W) one_nonneg one_mod one_sum one_le 241 hX ?_ ?_
  · intro p ph
    obtain ⟨ph,hl⟩ := mem_filter.mp ph
    obtain ⟨ph,hw⟩ := mem_filter.mp ph
    exact ⟨hw,hl,(mem_filter.mp ph).2.2⟩
  intro n nh
  rw [Nat.cast_ofNat]
  exact one_threshold hp (active_one hN (hf _ nh).1 (hf _ nh).2)

end Diagonal
set_option exponentiation.threshold 2048 in
theorem one_residue_rarity {N : ℕ} {X : Finset ℕ} (hN : 0 < N) (hX : X ⊆ range N)
    (hf : ∀ n ∈ X, Odd n ∧ ∀ t, ¬One (n+N*t)) :
    10^1058 * X.card ≤ N := by
  have h : 10^1058 * 364^241 ≤ 100000^241 * Nat.factorial 241 := by decide +kernel
  have hb := Diagonal.one_residue_moment hN hX hf
  exact decimal_transfer (by positivity) h hb

theorem one_failure_density_upper :
    ∃ d : ℝ, Tendsto (frequency (fun n => Odd n ∧ ¬One n)) atTop (𝓝 d) ∧
      d ≤ 1 / 10^1058 := by
  let f := fun i : ℕ => 2^i
  let S := fun n => Odd n ∧ ¬One n
  have he : (fun n => Odd n ∧ Avoids f n) = S := by
    funext n
    apply propext
    refine and_congr_right fun _ => ?_
    constructor
    · rintro h ⟨k,i,hk,he⟩
      exact h i k hk he
    · exact fun h i k hk he => h ⟨k,i,hk,he⟩
  exact density_bound f (fun n => ¬One n) 1058 he one_residue_rarity

#print axioms Erdos11.Diagonal.one_residue_moment
#print axioms Erdos11.one_residue_rarity
#print axioms Erdos11.one_failure_density_upper
end Erdos11
end
