module

public import Obstructions
public import ShortWindows

@[expose] public section
open Finset
namespace Erdos11

def Screened (n M t : ℕ) : Prop :=
  ∀ d : ℕ, d^2 ∣ n-t → M*d^2 < n-t

def ShiftMatching (n M : ℕ) (S P : Finset ℕ) : Prop :=
  OddPrimes P ∧ ∃ f : ℕ → ℕ, Set.InjOn f P ∧
    ∀ p ∈ P, f p ∈ S ∧ p^2 ∣ n-f p ∧ Screened n M (f p)

theorem ShiftMatching.mono {n M : ℕ} {S P Q : Finset ℕ}
    (h : ShiftMatching n M S P) (hs : Q ⊆ P) : ShiftMatching n M S Q := by
  obtain ⟨hp,f,hi,h⟩ := h
  exact ⟨fun p ph => hp p (hs ph),f,hi.mono hs,fun p ph => h p (hs ph)⟩

private theorem small_cofactor {n M t : ℕ} (hn : t < n) (h : ¬Screened n M t) :
    ∃ m ∈ Icc 1 M, ∃ d : ℕ, n-t = m*d^2 := by
  unfold Screened at h
  push Not at h
  obtain ⟨d,⟨m,he⟩,hc⟩ := h
  have hz := Nat.sub_pos_of_lt hn
  rw [he] at hz
  rw [he,mul_comm] at hc
  exact ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hz,
    Nat.le_of_mul_le_mul_right hc (Nat.pos_of_mul_pos_right hz)⟩,d,he.trans (mul_comm ..)⟩

theorem screen_loss {n M A : ℕ} {S : Finset ℕ}
    (hn : A^3+A ≤ n) (hs : ∀ t ∈ S, t ≤ A) (hf : ∀ t ∈ S, ¬Screened n M t)
    (hp : A < n) : S.card ≤ M := by
  have ex (t) (th : t ∈ S) := small_cofactor ((hs t th).trans_lt hp) (hf t th)
  choose! f hm d he using ex
  have hi : Set.InjOn f S := by
    intro t th u uh hu
    have hx : (n-t)*(n-u) = (f u*d t*d u)^2 := by
      rw [he t th,he u uh,hu]
      ring
    have h1 := hs t th
    have h2 := hs u uh
    rcases lt_trichotomy t u with h|h|h
    · rw [mul_comm] at hx
      exact False.elim (near_two_nonsquare (H:=A) (by omega) (by omega) (by omega) hx)
    · exact h
    exact False.elim (near_two_nonsquare (H:=A) (by omega) (by omega) (by omega) hx)
  simpa using card_le_card_of_injOn f hm hi

#print axioms Erdos11.ShiftMatching.mono
#print axioms Erdos11.screen_loss

theorem shift_assignment {n : ℕ} (ho : Odd n) (M : ℕ) {S : Finset ℕ}
    (hs : ∀ t ∈ S, 2 ∣ t ∧ t < n ∧ ¬Squarefree (n-t)) :
    ∃ P, ShiftMatching n M S P ∧
      ∀ t ∈ S, Screened n M t → ∃ p ∈ P, p^2 ∣ n-t := by
  classical
  let T := S.filter (Screened n M)
  have ex (t) (h : t ∈ T) : ∃ p, p.Prime ∧ Odd p ∧ p^2 ∣ n-t := by
    obtain ⟨ht,hlt,hf⟩ := hs t (mem_filter.mp h).1
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,hd⟩ := hf
    refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa only [pow_two]⟩
    rintro rfl
    rw [Nat.odd_iff] at ho
    omega
  choose! f hp hw hd using ex
  let P := T.image f
  have inv (p) (ph : p ∈ P) : ∃ t ∈ T, f t = p := mem_image.mp ph
  choose! g hg he using inv
  refine ⟨P,⟨?_,g,?_,?_⟩,?_⟩
  · intro p ph
    rw [← he p ph]
    exact ⟨hp _ (hg p ph),hw _ (hg p ph)⟩
  · intro p ph q qh h
    exact (he p ph).symm.trans ((congrArg f h).trans (he q qh))
  · intro p ph
    obtain ⟨hs',hv⟩ := mem_filter.mp (hg p ph)
    have h := hd _ (hg p ph)
    rw [he p ph] at h
    exact ⟨hs',h,hv⟩
  intro t th hh
  have hz : t ∈ T := mem_filter.mpr ⟨th,hh⟩
  exact ⟨f t,mem_image_of_mem f hz,hd _ hz⟩

#print axioms Erdos11.shift_assignment

def KernelBudget (M D : ℕ) : Prop :=
  M ≤ D ∨ ∃ t : ℕ, 1 ≤ t ∧ M ≤ t^6 ∧ largeSquareCost t ≤ D

theorem KernelBudget.dyadic {k D : ℕ} (hk : 5 ≤ k) (hd : (2^k)^6 ≤ k*D) :
    KernelBudget ((2^k)^6) D :=
  .inr ⟨2^k,Nat.two_pow_pos _,le_rfl,Nat.le_of_mul_le_mul_left
    ((dyadic_square_cost hk).trans hd) (by omega)⟩

theorem KernelBudget.loss {M D A n : ℕ} {S : Finset ℕ} (hb : KernelBudget M D)
    (hn : A^3+A ≤ n) (hp : A < n) (hs : ∀ t ∈ S, t ≤ A)
    (hf : ∀ t ∈ S, ¬Screened n M t) : S.card ≤ D := by
  rcases hb with hb|⟨t,ht,hm,hd⟩
  · exact (screen_loss hn hs hf hp).trans hb
  let f (s : ℕ) := n-s
  have hi : Set.InjOn f S := by
    intro a ha b hb h
    have := hs a ha
    have := hs b hb
    unfold f at h
    omega
  rw [← card_image_of_injOn hi]
  refine le_trans ?_ hd
  refine short_kernel_count (N:=n-A) (H:=A) (by omega) ?_ ht ?_
  · intro a ha
    obtain ⟨s,sh,rfl⟩ := mem_image.mp ha
    have := hs s sh
    unfold f
    exact mem_Icc.mpr (by omega)
  intro a ha
  obtain ⟨s,sh,rfl⟩ := mem_image.mp ha
  obtain ⟨m,h,d,e⟩ := small_cofactor ((hs s sh).trans_lt hp) (hf s sh)
  exact ⟨m,d,(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hm,e⟩

#print axioms Erdos11.KernelBudget.dyadic
#print axioms Erdos11.KernelBudget.loss

def sieveDen (N : ℕ) := 2^(N+N.log2+17)

theorem sieveDen_pos (N : ℕ) : 0 < sieveDen N := Nat.two_pow_pos _

theorem sieveDen_gap (N : ℕ) : sieveGap N = 1/(sieveDen N : ℚ) := by
  unfold sieveGap sieveDen
  rw [Nat.cast_pow,Nat.cast_ofNat]

theorem sieveDen_size {x N : ℕ} (hl : sieveLength N ≤ x^60) : 1024*sieveDen N ≤ x := by
  by_contra! h
  suffices (1024*sieveDen N)^60 ≤ sieveLength N from
    (Nat.pow_lt_pow_left h (by decide : 60 ≠ 0)).not_ge (this.trans hl)
  rw [sieveDen,show 1024 = (2:ℕ)^10 by decide,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms Erdos11.sieveDen_pos
#print axioms Erdos11.sieveDen_gap
#print axioms Erdos11.sieveDen_size

def LowMatches (n M B N : ℕ) (S : Finset ℕ) : Prop :=
  ∃ W : Finset ℕ, ShiftMatching n M S W ∧ N ≤ W.card ∧
    ∀ p ∈ W, squareOrder p ≤ B ∧ Wieferich p

theorem shift_partition {x N M n : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hl : sieveLength N ≤ x^60) (ho : Odd n)
    (hs : ∀ t ∈ S, 2 ∣ t ∧ t < n ∧ ¬Squarefree (n-t)) :
    LowMatches n M (x^89) N S ∨
    ∃ P Q : Finset ℕ, ShiftMatching n M S P ∧ ShiftMatching n M S Q ∧
      WieferichCap P (N-1) ∧ LocalWindow P (x^60) (sieveGap N) ∧
      (∀ p ∈ Q, x^89 < squareOrder p) ∧
      ∀ t ∈ S, Screened n M t → ∃ p ∈ P ∪ Q, p^2 ∣ n-t := by
  classical
  obtain ⟨R,hr,h⟩ := shift_assignment ho M hs
  let P := R.filter fun p => squareOrder p ≤ x^89
  let Q := R.filter fun p => x^89 < squareOrder p
  have hp : ShiftMatching n M S P := hr.mono (filter_subset ..)
  by_cases hw : WieferichCap P (N-1)
  · have hq : ShiftMatching n M S Q := hr.mono (filter_subset ..)
    refine .inr ⟨P,Q,hp,hq,hw,WieferichCap.power_windows hp.1 hw (by omega) hl ?_,
      fun _ hph => (mem_filter.mp hph).2,?_⟩
    · intro p ph _
      refine (Nat.pow_le_pow_left (mem_filter.mp ph).2 60).trans_eq ?_
      rw [← pow_mul,← pow_mul,mul_comm 89]
    intro t th hscr
    obtain ⟨p,ph,hd⟩ := h t th hscr
    refine ⟨p,mem_union.mpr ?_,hd⟩
    exact (le_or_gt (squareOrder p) (x^89)).imp
      (fun h => mem_filter.mpr ⟨ph,h⟩) (fun h => mem_filter.mpr ⟨ph,h⟩)
  unfold WieferichCap at hw
  push Not at hw
  obtain ⟨W,hW,hw,hc⟩ := hw
  exact .inl ⟨W,hp.mono hW,by omega,fun p ph => ⟨(mem_filter.mp (hW ph)).2,hw p ph⟩⟩

#print axioms Erdos11.shift_partition

def singleShifts (L : ℕ) : Finset ℕ := (range L).image (fun i => 2^(i+1))

def pairShifts (L : ℕ) : Finset ℕ := (range L ×ˢ range L).image pairShift

private theorem single_limit {i L : ℕ} (hi : i < L) : (2:ℕ)^(i+1) ≤ 2^L :=
  Nat.pow_le_pow_right (by decide) hi

private theorem pair_limit {z : ℕ × ℕ} {L : ℕ} (hz : z ∈ range L ×ˢ range L) :
    pairShift z ≤ 2^(L+1) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  have := single_limit (mem_range.mp ha)
  have := single_limit (mem_range.mp hb)
  rw [pairShift,pow_succ 2 L]
  omega

private theorem dynamic_order {x N : ℕ} (hl : sieveLength N ≤ x^60) :
    2*x^60 < x^89 := by
  have hx := sieveDen_size hl
  have hg := sieveDen_pos N
  have hb : 2 < x^29 := lt_of_lt_of_le (by omega : 2 < x) (Nat.le_self_pow (by decide) x)
  rw [show 89 = 29+60 by decide,pow_add]
  have : 0 < x := by omega
  exact Nat.mul_lt_mul_of_pos_right hb (by positivity)

private theorem dynamic_size {x N n : ℕ} (hl : sieveLength N ≤ x^60) (hn : 2^(4*x^60) ≤ n) :
    (2^(x^60+1))^3+2^(x^60+1) ≤ n ∧ 2^(x^60+1) < n := by
  have h1 := sieveDen_size hl
  have h2 := sieveDen_pos N
  have h3 : x ≤ x^60 := Nat.le_self_pow (by decide) x
  have h4 : 2^(x^60+1) ≤ (2:ℕ)^((x^60+1)*3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : 2^((x^60+1)*3+1) ≤ (2:ℕ)^(4*x^60) := Nat.pow_le_pow_right (by decide) (by omega)
  have h6 := Nat.two_pow_pos ((x^60+1)*3)
  rw [pow_succ] at h5
  rw [← pow_mul]
  omega

theorem single_window_cost {P Q : Finset ℕ} {n M D K L g : ℕ} (ho : Odd n)
    (hp : ShiftMatching n M (singleShifts L) P) (hq : ShiftMatching n M (singleShifts L) Q)
    (hk : WieferichCap P K) (hw : LocalWindow P L (1/g))
    (ht : ∀ p ∈ Q, L ≤ squareOrder p) (hg : 0 < g)
    (ha : (2^(L+1))^3+2^(L+1) ≤ n) (hb : 2^(L+1) < n)
    (hc : ∀ t ∈ singleShifts L, Screened n M t → ∃ p ∈ P ∪ Q, p^2 ∣ n-t)
    (hn : ¬Obstructed 0 K n) (hd : KernelBudget M D) :
    L ≤ g*(D+Q.card) ∧ ∀ p ∈ Q, ¬p ∣ n := by
  classical
  have h2 (i) (h : i < L) : (2:ℕ)^(i+1) ≤ 2^(L+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hh (p) (ph : p ∈ P ∪ Q) :
      (p.Prime ∧ Odd p) ∧ ∃ i < L, 2^(i+1) ≡ n [MOD p^2] := by
    have hm : ShiftMatching n M (singleShifts L) {p} := by
      rcases mem_union.mp ph with h|h
      · exact hp.mono (singleton_subset_iff.mpr h)
      exact hq.mono (singleton_subset_iff.mpr h)
    obtain ⟨h,f,_,he⟩ := hm
    obtain ⟨hs,hd,_⟩ := he p (mem_singleton_self _)
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hs
    have hl := mem_range.mp hi
    rw [← hi'] at hd
    exact ⟨h p (mem_singleton_self _),i,hl,(Nat.modEq_iff_dvd'
      ((h2 _ hl).trans hb.le)).mpr hd⟩
  choose! c hc' hc'' using fun p ph => (hh p ph).2
  have hn' : ¬ExponentCover P c := fun h => hn
    (single_residue ho hp.1 hk h (fun p ph => hc'' p (mem_union_left Q ph))).2
  let B := (range L).filter fun i => ¬Screened n M (2^(i+1))
  have hl : B.card ≤ D := by
    let f (i : ℕ) := (2:ℕ)^(i+1)
    have hi : Set.InjOn f B := by
      intro i _ j _ he
      exact Nat.add_right_cancel ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective he)
    rw [← card_image_of_injOn hi]
    apply hd.loss ha hb
    · intro t th
      obtain ⟨i,ih,rfl⟩ := mem_image.mp th
      exact h2 _ (mem_range.mp (mem_filter.mp ih).1)
    intro t th
    obtain ⟨i,ih,rfl⟩ := mem_image.mp th
    exact (mem_filter.mp ih).2
  have hwin : (L:ℚ)*(1/g) ≤ (B ∪ Q.image c).card := by
    apply hw P Subset.rfl c hn'
    intro i ih
    by_cases hv : Screened n M (2^(i+1))
    · obtain ⟨p,ph,hdiv⟩ := hc _ (mem_image_of_mem _ (mem_range.mpr ih)) hv
      have hi := (Nat.modEq_iff_dvd' ((h2 _ ih).trans hb.le)).mpr hdiv
      obtain ⟨hpr,hod⟩ := (hh p ph).1
      have he : i ≡ c p [MOD squareOrder p] := Nat.ModEq.add_right_cancel' 1
        ((pow_two_modEq_iff hpr hod _ _).mp (hi.trans (hc'' _ ph).symm))
      rcases mem_union.mp ph with h|h
      · exact .inr ⟨p,h,he⟩
      have ht' := ht p h
      have hi' := he.eq_of_lt_of_lt (ih.trans_le ht') ((hc' p ph).trans_le ht')
      exact .inl (mem_union_right _ (by rw [hi']; exact mem_image_of_mem c h))
    exact .inl (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr ih,hv⟩))
  constructor
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : (0:ℚ) < g),mul_comm] at hwin
    have h : L ≤ g*(B ∪ Q.image c).card := by exact_mod_cast hwin
    exact h.trans (Nat.mul_le_mul_left _ ((card_union_le ..).trans (Nat.add_le_add hl card_image_le)))
  intro p ph h
  have hs := hc'' _ (mem_union_right P ph)
  have he := (hs.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr h
  exact (hq.1 p ph).1.coprime_iff_not_dvd.mp (hq.1 p ph).2.coprime_two_right
    ((hq.1 p ph).1.dvd_of_dvd_pow he)

#print axioms Erdos11.single_window_cost

theorem pair_window_cost {P Q : Finset ℕ} {n M D K L g : ℕ} (ho : Odd n)
    (hp : OddPrimes P) (hq : OddPrimes Q)
    (hk : WieferichCap P K) (hw : LocalWindow P L (1/g)) (hg : 0 < g)
    (ha : (2^(L+1))^3+2^(L+1) ≤ n) (hb : 2^(L+1) < n)
    (hc : ∀ t ∈ pairShifts L, Screened n M t → ∃ p ∈ P ∪ Q, p^2 ∣ n-t)
    (hn : ¬Obstructed 1 K n) (hd : KernelBudget M D) :
    L^2 ≤ g^2*(2*D + ∑ p ∈ Q, (pairHits L p (pairTarget n p)).card) := by
  classical
  let S := screenGrid P n L
  let B := S.filter fun z => ¬Screened n M (pairShift z)
  have hlim (z) (h : z ∈ S) := pair_limit (mem_filter.mp h).1
  have hl : B.card ≤ 2*D := by
    refine (pair_image_card B).trans (Nat.mul_le_mul_left _ (hd.loss ha hb ?_ ?_))
    · intro t th
      obtain ⟨z,zh,rfl⟩ := mem_image.mp th
      exact hlim z (mem_filter.mp zh).1
    intro t th
    obtain ⟨z,zh,rfl⟩ := mem_image.mp th
    exact (mem_filter.mp zh).2
  have hi : S ⊆ B ∪ Q.biUnion (fun p => pairHits L p (pairTarget n p)) := by
    intro z zh
    by_cases hs : Screened n M (pairShift z)
    · obtain ⟨p,ph,hdiv⟩ := hc _ (mem_image_of_mem pairShift (mem_filter.mp zh).1) hs
      have he := (Nat.modEq_iff_dvd' ((hlim z zh).trans hb.le)).mpr hdiv
      have hq' : p ∈ Q := (mem_union.mp ph).resolve_left (fun h =>
        (mem_filter.mp (mem_filter.mp zh).2).2 p h he)
      refine mem_union_right _ (mem_biUnion.mpr ⟨p,hq',
        mem_filter.mpr ⟨(mem_filter.mp zh).1,?_⟩⟩)
      have h2 : Odd (p^2) := (hq p hq').2.pow
      apply Nat.ModEq.cancel_left_of_coprime h2.coprime_two_right
      rw [pairTarget,Nat.mul_div_cancel' (ho.add_odd h2).two_dvd,mul_add,← pow_succ',← pow_succ']
      exact Nat.modEq_add_modulus_iff.mpr he
    exact mem_union_left _ (mem_filter.mpr ⟨zh,hs⟩)
  have hwin := screenGrid_card hp hw (by positivity) ho
    (fun h => hn (shifted_pair_obstructed ho hp hk h))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : (0:ℚ) < (g:ℚ)^2),
    mul_comm] at hwin
  have h : L^2 ≤ g^2*S.card := by exact_mod_cast hwin
  exact h.trans (Nat.mul_le_mul_left _ ((card_le_card hi).trans
    ((card_union_le ..).trans (Nat.add_le_add hl card_biUnion_le))))

#print axioms Erdos11.pair_window_cost

def ManySingle (x N M n : ℕ) : Prop :=
  ∃ Q : Finset ℕ, ShiftMatching n M (singleShifts (x^60)) Q ∧
    x^60 ≤ 2*sieveDen N*Q.card ∧
    ∀ p ∈ Q, x^89 < squareOrder p ∧ ¬p ∣ n

def ManyPair (x N M n : ℕ) : Prop :=
  ∃ Q : Finset ℕ, ShiftMatching n M (pairShifts (x^60)) Q ∧
    x^80 ≤ 2^21*sieveDen N^4*Q.card ∧
    ∀ p ∈ Q, x^89 < squareOrder p ∧ AboveThreshold p n (x^20) (16384*sieveDen N^2)

theorem single_growing {x N n M D : ℕ} (hN : 0 < N) (hl : sieveLength N ≤ x^60)
    (ho : Odd n) (hn : 2^(4*x^60) ≤ n) (hf : ¬One n)
    (hk : KernelBudget M D) (hd : 2*sieveDen N*D ≤ x^60) :
    Obstructed 0 (N-1) n ∨ LowMatches n M (x^89) N (singleShifts (x^60)) ∨
      ManySingle x N M n := by
  classical
  by_cases h : Obstructed 0 (N-1) n
  · exact .inl h
  right
  obtain ⟨ha,hb⟩ := dynamic_size hl hn
  have hs (t) (th : t ∈ singleShifts (x^60)) : 2 ∣ t ∧ t < n ∧ ¬Squarefree (n-t) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp th
    have ht := single_limit (mem_range.mp hi)
    have h1 : 2^(i+1) < n := ht.trans_lt ((Nat.pow_lt_pow_right
      (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _)).trans hb)
    exact ⟨dvd_pow_self _ (by omega),h1,fun h => hf ⟨n-2^(i+1),i+1,h,(Nat.sub_add_cancel h1.le).symm⟩⟩
  rcases shift_partition (M:=M) hN hl ho hs with h|⟨P,Q,hp,hq,hc,hw,ht,hv⟩
  · exact .inl h
  rw [sieveDen_gap] at hw
  have hhigh (p) (ph : p ∈ Q) : x^60 ≤ squareOrder p := by
    have := dynamic_order hl
    have := ht p ph
    omega
  obtain ⟨hcost,he⟩ := single_window_cost ho hp hq hc hw hhigh (sieveDen_pos _) ha hb hv h hk
  exact .inr ⟨Q,hq,by linarith only [hcost,hd],fun p ph => ⟨ht p ph,he p ph⟩⟩

#print axioms Erdos11.single_growing

theorem pair_growing {x N n M D : ℕ} (hN : 0 < N) (hl : sieveLength N ≤ x^60)
    (ho : Odd n) (hn : 2^(4*x^60) ≤ n) (hu : n ≤ 2^(8*x^60)) (hf : ¬Two n)
    (hk : KernelBudget M D) (hd : 4*sieveDen N^2*D ≤ (x^60)^2) :
    Obstructed 1 (N-1) n ∨ LowMatches n M (x^89) N (pairShifts (x^60)) ∨
      ManyPair x N M n := by
  classical
  by_cases h : Obstructed 1 (N-1) n
  · exact .inl h
  right
  obtain ⟨ha,hb⟩ := dynamic_size hl hn
  have hs (t) (th : t ∈ pairShifts (x^60)) : 2 ∣ t ∧ t < n ∧ ¬Squarefree (n-t) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp th
    have h1 := (pair_limit hz).trans_lt hb
    refine ⟨dvd_add (dvd_pow_self _ (Nat.succ_ne_zero _))
      (dvd_pow_self _ (Nat.succ_ne_zero _)),h1,?_⟩
    intro h
    apply hf
    exact ⟨n-pairShift z,z.1+1,z.2+1,h,by rw [add_assoc]; exact (Nat.sub_add_cancel h1.le).symm⟩
  rcases shift_partition (M:=M) hN hl ho hs with h|⟨P,Q,hp,hq,hc,hw,ht,hv⟩
  · exact .inl h
  rw [sieveDen_gap] at hw
  have hcost := pair_window_cost ho hp.1 hq.1 hc hw (sieveDen_pos _) ha hb hv h hk
  have he := high_pair_many (sieveDen_pos N) (sieveDen_size hl) hq.1
    (fun _ ph => (dynamic_order hl).trans (ht _ ph)) ho hu (by linarith only [hcost,hd])
  exact .inr ⟨_,hq.mono (fun _ ph => (mem_strongPrimes.mp ph).1),he,fun p ph =>
    ⟨ht p (mem_strongPrimes.mp ph).1,(mem_strongPrimes.mp ph).2⟩⟩

#print axioms Erdos11.pair_growing

def growthScale (n : ℕ) : ℕ :=
  Nat.findGreatest (fun x => 4*x^60 ≤ n.log2) n.log2

def growthCap (n a : ℕ) : ℕ := n.log2.log2 / (120*a) - 10

private theorem scale_succ {x : ℕ} (hx : 1024 ≤ x) : (x+1)^60 ≤ 2*x^60 := by
  have h : 1024*(x+1) ≤ 1025*x := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1024^60)
  rw [← mul_pow]
  have hh : 1025^60 ≤ 2*1024^60 := by decide
  exact (Nat.pow_le_pow_left h 60).trans (by rw [mul_pow]; linarith only [Nat.mul_le_mul_right (x^60) hh])

theorem growthScale_spec {n : ℕ} (hn : 4*1024^60 ≤ n.log2) :
    4*(growthScale n)^60 ≤ n.log2 ∧ n.log2 < 8*(growthScale n)^60 := by
  let T := n.log2
  let P (x : ℕ) := 4*x^60 ≤ T
  let x := growthScale n
  have hT : 1024 ≤ T := (by decide : 1024 ≤ 4*1024^60).trans hn
  have hlo : 1024 ≤ x := Nat.le_findGreatest (P:=P) hT hn
  have hx : 4*x^60 ≤ T := Nat.findGreatest_spec (P:=P) hT hn
  have hp : x ≤ x^60 := Nat.le_self_pow (by decide) x
  have hh : x+1 ≤ T := by omega
  have h : T < 4*(x+1)^60 := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self x) hh)
  have := scale_succ hlo
  exact ⟨hx,show T < 8*x^60 by omega⟩

#print axioms Erdos11.growthScale_spec

theorem growth_parameters {n a : ℕ} (ha : 2 ≤ a) (hn : 1320*a ≤ n.log2.log2) :
    0 < growthCap n a ∧ sieveLength (growthCap n a) ≤ (growthScale n)^60 ∧
    (sieveDen (growthCap n a))^a ≤ growthScale n ∧
    2^(4*(growthScale n)^60) ≤ n ∧ n ≤ 2^(8*(growthScale n)^60) := by
  let T := n.log2
  let N := growthCap n a
  let x := growthScale n
  have ha' : 0 < 120*a := by omega
  change 1320*a ≤ T.log2 at hn
  have h1 : 11 ≤ T.log2/(120*a) := (Nat.le_div_iff_mul_le ha').mpr (by linarith only [hn])
  have hN : 0 < N := by change 0 < T.log2/(120*a)-10; omega
  have hb : (N+10)*(120*a) ≤ T.log2 := by
    rw [show N+10 = T.log2/(120*a) by change T.log2/(120*a)-10+10 = _; omega]
    exact Nat.div_mul_le_self _ _
  have h2 := Nat.mul_le_mul_left (N+10) ha
  have h3 : N.log2 ≤ N := Nat.log2_le_self _
  have hT : T ≠ 0 := by have := Nat.log2_le_self T; omega
  have h4 : 8*sieveLength N ≤ T := by
    refine le_trans ?_ (Nat.log2_self_le hT)
    unfold sieveLength
    rw [show 8 = (2:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [h2,h3,hb,hN])
  have h5 : 8*((sieveDen N)^a)^60 ≤ T := by
    refine le_trans ?_ (Nat.log2_self_le hT)
    unfold sieveDen
    rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [hb,Nat.mul_le_mul_right a h3,ha])
  have h6 : 4*1024^60 ≤ T := by
    have h7 : 1024^60 ≤ sieveLength N := by
      rw [show 1024 = (2:ℕ)^10 by decide,← pow_mul]
      unfold sieveLength
      apply Nat.pow_le_pow_right (by decide)
      omega
    omega
  obtain ⟨hx,hx'⟩ := growthScale_spec (n:=n) h6
  change 4*x^60 ≤ T at hx
  change T < 8*x^60 at hx'
  have h0 : n ≠ 0 := by
    have : T ≤ n := Nat.log2_le_self n
    omega
  refine ⟨hN,show sieveLength N ≤ x^60 by omega,?_,(Nat.le_log2 h0).mp hx,?_⟩
  · by_contra! he
    have hh : x^60 ≤ ((sieveDen N)^a)^60 := Nat.pow_le_pow_left he.le _
    omega
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) hx')

#print axioms Erdos11.growth_parameters

theorem growing_alternatives {n a : ℕ} (ha : 2 ≤ a) (hn : 1320*a ≤ n.log2.log2) (ho : Odd n) :
    let N := growthCap n a
    let x := growthScale n
    let M := x^60/(2*sieveDen N)
    let R := (x^60)^2/(4*sieveDen N^2)
    (¬One n → Obstructed 0 (N-1) n ∨ LowMatches n M (x^89) N (singleShifts (x^60)) ∨
      ManySingle x N M n) ∧
    (¬Two n → Obstructed 1 (N-1) n ∨ LowMatches n R (x^89) N (pairShifts (x^60)) ∨
      ManyPair x N R n) := by
  obtain ⟨hN,hl,_,h1,h2⟩ := growth_parameters ha hn
  exact ⟨fun h => single_growing hN hl ho h1 h (.inl le_rfl) (Nat.mul_div_le _ _),
    fun h => pair_growing hN hl ho h1 h2 h (.inl le_rfl) (Nat.mul_div_le _ _)⟩

#print axioms Erdos11.growing_alternatives

theorem ManySingle.trim {x N M n : ℕ} (h : ManySingle x N M n) (hx : 2 ≤ x) :
    ∃ Q : Finset ℕ, ShiftMatching n M (singleShifts (x^60)) Q ∧
      x^60 ≤ 4*sieveDen N*Q.card ∧
      ∀ p ∈ Q, x^89 < squareOrder p ∧ ¬p ∣ n ∧
        x^60*(44*x.log2) < 20*sieveDen N*p ∧
        x^60*(44*x.log2) < 20*sieveDen N*orderOf (2:ZMod p)^2 := by
  classical
  obtain ⟨P,hp,hc,ht⟩ := h
  let g := sieveDen N
  let k := 44*x.log2
  let H := x^60*k/(20*g)
  let Q := P.filter fun p => H < p ∧ H < orderOf (2:ZMod p)^2
  have hq : Q ⊆ P := filter_subset ..
  have hg : 0 < g := sieveDen_pos N
  have hk : 0 < k := by
    have : 1 ≤ x.log2 := (Nat.le_log2 (by omega : x ≠ 0)).mpr hx
    unfold k
    omega
  have h2 (p) (ph : p ∈ P) : 2^k ≤ p := by
    obtain ⟨hpr,hod⟩ := hp.1 p ph
    have hd := Nat.le_of_dvd (Nat.mul_pos hpr.pos (Nat.sub_pos_of_lt hpr.one_lt))
      (squareOrder_dvd hpr hod)
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,pow_two p]
    refine le_trans ?_ ((ht p ph).1.le.trans (hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))))
    have h : k*2 = x.log2*88 := by unfold k; ring
    rw [h,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : x ≠ 0)) 88).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hb : k*(P \ Q).card ≤ (Nat.sqrt H)^2 + 4*H := by
    refine prime_order_cost (fun p h => hp.1 p (mem_sdiff.mp h).1)
      (fun p h => h2 p (mem_sdiff.mp h).1) ?_
    intro p ph
    obtain ⟨ph,h⟩ := mem_sdiff.mp ph
    by_cases he : H < p
    · exact .inl (Nat.le_sqrt'.mpr (le_of_not_gt fun hu => h (mem_filter.mpr ⟨ph,he,hu⟩)))
    exact .inr (le_of_not_gt he)
  refine ⟨Q,hp.mono hq,?_,?_⟩
  · have h3 : k*(P \ Q).card ≤ 5*H := by have := Nat.sqrt_le' H; omega
    have h4 : 20*g*H ≤ x^60*k := Nat.mul_div_le _ _
    change x^60 ≤ 2*g*P.card at hc
    nth_rw 1 [← card_sdiff_add_card_eq_card hq] at hc
    apply Nat.le_of_mul_le_mul_left _ hk
    change k*x^60 ≤ k*(4*g*Q.card)
    linarith only [h4,Nat.mul_le_mul_left (4*g) h3,Nat.mul_le_mul_left k hc]
  intro p ph
  obtain ⟨ph,h1,h2'⟩ := mem_filter.mp ph
  have hden : 0 < 20*g := by positivity
  exact ⟨(ht p ph).1,(ht p ph).2,((Nat.div_lt_iff_lt_mul hden).mp h1).trans_eq (mul_comm ..),
    ((Nat.div_lt_iff_lt_mul hden).mp h2').trans_eq (mul_comm ..)⟩

#print axioms Erdos11.ManySingle.trim

theorem growthCap_ge {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    b ≤ growthCap n a ↔ 120*a*(b+10) ≤ n.log2.log2 := by
  rw [growthCap,mul_comm (120*a),← Nat.le_div_iff_mul_le (by positivity : 0 < 120*a)]
  omega

private theorem growth_card {x a b c g A m : ℕ} (hx : 0 < x) (hg : g^a ≤ x)
    (hs : x^b ≤ A*g^c*m) (h : c ≤ b*a) : x^(b*a-c) ≤ (A*m)^a := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < x^c)
  rw [← pow_add,Nat.sub_add_cancel h,pow_mul]
  refine (Nat.pow_le_pow_left hs a).trans ?_
  rw [show A*g^c*m = A*m*g^c by ring,mul_pow _ (g^c),← pow_mul,mul_comm c,pow_mul g]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg c)

theorem ManySingle.count {x N M n a : ℕ} (h : ManySingle x N M n) (hx : 0 < x)
    (ha : 0 < a) (hg : (sieveDen N)^a ≤ x) :
    ∃ Q : Finset ℕ, ShiftMatching n M (singleShifts (x^60)) Q ∧
      x^(60*a-1) ≤ (2*Q.card)^a ∧ ∀ p ∈ Q, x^89 < squareOrder p ∧ ¬p ∣ n := by
  obtain ⟨Q,hq,h1,h2⟩ := h
  exact ⟨Q,hq,growth_card hx hg (c:=1) (by rw [pow_one]; exact h1) (by omega),h2⟩

theorem ManyPair.count {x N M n a : ℕ} (h : ManyPair x N M n) (hx : 0 < x)
    (ha : 0 < a) (hg : (sieveDen N)^a ≤ x) :
    ∃ Q : Finset ℕ, ShiftMatching n M (pairShifts (x^60)) Q ∧
      x^(80*a-4) ≤ (2^21*Q.card)^a ∧
      ∀ p ∈ Q, x^89 < squareOrder p ∧ AboveThreshold p n (x^20) (16384*sieveDen N^2) := by
  obtain ⟨Q,hq,h1,h2⟩ := h
  exact ⟨Q,hq,growth_card hx hg h1 (by omega),h2⟩

#print axioms Erdos11.growthCap_ge
#print axioms Erdos11.ManySingle.count
#print axioms Erdos11.ManyPair.count

end Erdos11
end
