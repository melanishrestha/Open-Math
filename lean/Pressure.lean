module
public import OrderedLemma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Splitting events with many possible earlier histories

The support of the light score begins at the first fresh coordinate. Each
overflow term can use just two older supports, together with the fresh one.
Here all expectations are finite sums.
-/

@[expose] public section
noncomputable section
namespace Erdos11.Ordered
open Finset

variable {I : Type*} [Fintype I]

/-- One score below the threshold and one for each ordered pair of indices. -/
def splitScore (d : ℝ) (f h : I → ℝ) : Option (I × I) → ℝ
  | none => if ∑ j, h j ≤ d then ∑ i, f i else 0
  | some (i,j) => f i * h j / d

theorem splitScore_nonneg {d : ℝ} {f h : I → ℝ}
    (hd : 0 < d) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i)
    (v : Option (I × I)) : 0 ≤ splitScore d f h v := by
  rcases v with _ | ⟨i,j⟩
  · simp only [splitScore]
    split
    · exact sum_nonneg fun i _ ↦ hf i
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (hf i) (hh j)) hd.le

theorem splitScore_overflow (d : ℝ) (f h : I → ℝ) :
    ∑ p : I × I, splitScore d f h (some p) = (∑ i, f i) * (∑ j, h j) / d := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [splitScore, div_eq_mul_inv, sum_mul, mul_sum]

theorem splitScore_majorant {d : ℝ} {f h : I → ℝ}
    (hd : 0 < d) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i) :
    ∑ i, f i ≤ ∑ v, splitScore d f h v := by
  rw [Fintype.sum_option, splitScore_overflow]
  have hf0 : 0 ≤ ∑ i, f i := sum_nonneg fun i _ ↦ hf i
  simp only [splitScore]
  split
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hf0 (sum_nonneg fun j _ ↦ hh j)) hd.le)
  · rename_i ht
    rw [zero_add]
    exact (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (not_le.mp ht).le hf0)

variable {A : Type*} [DecidableEq A] {B : A → Type*} [∀ a, Fintype (B a)]
    {μ : ∀ a, B a → ℝ}

private theorem mean_sum (μ : ∀ a, B a → ℝ) (f : I → (∀ a, B a) → ℝ)
    (l : List A) (y : ∀ a, B a) :
    mean μ (fun z ↦ ∑ i, f i z) l y = ∑ i, mean μ (f i) l y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    simp only [mean, ih, mul_sum]
    exact sum_comm

private theorem mean_le {f g : (∀ a, B a) → ℝ}
    (hμ : ∀ a b, 0 ≤ μ a b) (h : ∀ y, f y ≤ g y)
    (l : List A) (y : ∀ a, B a) :
    mean μ f l y ≤ mean μ g l y := by
  induction l generalizing y with
  | nil => exact h y
  | cons a l ih =>
    rw [mean, mean]
    exact sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ih _) (hμ a b)

private theorem mean_append (μ : ∀ a, B a → ℝ) (f : (∀ a, B a) → ℝ)
    (l t : List A) (y : ∀ a, B a) :
    mean μ f (l ++ t) y = mean μ (mean μ f t) l y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, mean, ih]

private theorem mean_times_history (μ : ∀ a, B a → ℝ)
    (f h : (∀ a, B a) → ℝ) (l : List A) (y : ∀ a, B a)
    (hs : ∀ a ∈ l, ∀ y b, h (Function.update y a b) = h y) :
    mean μ (fun z ↦ f z * h z) l y = mean μ f l y * h y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [mean, mean, sum_mul]
    exact sum_congr rfl fun b _ ↦ by
      rw [ih _ (fun k hk ↦ hs k (List.mem_cons_of_mem _ hk)), hs a (by simp), mul_assoc]

private theorem mean_div (μ : ∀ a, B a → ℝ)
    (f : (∀ a, B a) → ℝ) (d : ℝ) (l : List A) (y : ∀ a, B a) :
    mean μ (fun z ↦ f z / d) l y = mean μ f l y / d := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    simp only [mean, ih]
    simp only [div_eq_mul_inv, sum_mul, mul_assoc]

/-- Conditional cost charged to the fresh coordinates. -/
theorem splitScore_light (μ : ∀ a, B a → ℝ)
    (f h : I → (∀ a, B a) → ℝ) (l : List A) (y : ∀ a, B a)
    {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ i, ∀ a ∈ l, ∀ y b, h i (Function.update y a b) = h i y)
    (hf : ∀ i, mean μ (f i) l y ≤ h i y) :
    mean μ (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) none) l y ≤ d := by
  let g : (∀ a, B a) → ℝ := fun z ↦ if ∑ j, h j z ≤ d then 1 else 0
  have hg : ∀ a ∈ l, ∀ z b, g (Function.update z a b) = g z := by
    intro a ha z b
    simp only [g, fun i ↦ hs i a ha z b]
  have eq : (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) none) =
      fun z ↦ (∑ i, f i z) * g z := by
    funext z
    simp only [splitScore, g]
    split <;> simp
  rw [eq, mean_times_history _ _ _ _ _ hg, mean_sum]
  unfold g
  split
  · rename_i hle
    rw [mul_one]
    exact (sum_le_sum fun i _ ↦ hf i).trans hle
  · simpa only [mul_zero] using hd

/-- Charge a pair of earlier tests by their mixed second moment. -/
theorem splitScore_pair (hμ : ∀ a b, 0 ≤ μ a b)
    (f h : I → (∀ a, B a) → ℝ) (u l : List A) (y : ∀ a, B a)
    {d : ℝ} (hd : 0 < d)
    (hs : ∀ i, ∀ a ∈ l, ∀ z b, h i (Function.update z a b) = h i z)
    (hh : ∀ i z, 0 ≤ h i z)
    (hf : ∀ i z, mean μ (f i) l z ≤ h i z)
    (i j : I) :
    mean μ (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z)
      (some (i,j))) (u ++ l) y ≤ mean μ (fun z ↦ h i z * h j z) u y / d := by
  simp only [splitScore]
  rw [mean_div, mean_append]
  apply div_le_div_of_nonneg_right _ hd.le
  apply mean_le hμ _ u y
  intro z
  rw [mean_times_history _ _ _ _ _ (hs j)]
  exact mul_le_mul_of_nonneg_right (hf i z) (hh j z)

variable {f h : I → (∀ a, B a) → ℝ} {d p : ℝ} {S : Finset A} {l : List A}

/-- Turn the first-moment calculation into the ordered bound for a light score. -/
theorem ordered_light {u t : List A} {a : A} (hl : l = u ++ a :: t)
    (ha : a ∈ S) (hu : ∀ k ∈ u, k ∉ S) (hd : 0 ≤ d)
    (hst : ∀ i, Stable S (f i) t)
    (hs : ∀ i, ∀ k ∈ a :: t, ∀ y b, h i (Function.update y k b) = h i y)
    (hf : ∀ i z, mean μ (f i) (a :: t) z ≤ h i z) :
    OrderedScore μ l S
      (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) none) d := by
  refine ⟨u,a,t,hl,ha,hu,?_,fun y ↦ splitScore_light μ f h _ y hd hs (fun i ↦ hf i y)⟩
  intro k hk hn y b
  have h₁ : (fun i ↦ f i (Function.update y k b)) = fun i ↦ f i y :=
    funext fun i ↦ hst i k hk hn y b
  have h₂ : (fun i ↦ h i (Function.update y k b)) = fun i ↦ h i y :=
    funext fun i ↦ hs i k (List.mem_cons_of_mem _ hk) y b
  dsimp only
  rw [h₁,h₂]

/-- For an overflow term the split happens further along the same list.
Only the variables used by the two terms need to be retained in S. -/
theorem ordered_pair {u t v r : List A} {a : A} (hl : l = u ++ a :: t)
    (ha : a ∈ S) (hu : ∀ k ∈ u, k ∉ S) (hr : a :: t = v ++ r)
    (hμ : ∀ k b, 0 ≤ μ k b) (hd : 0 < d)
    (hs : ∀ i, ∀ k ∈ r, ∀ z b, h i (Function.update z k b) = h i z)
    (hh : ∀ i z, 0 ≤ h i z)
    (hf : ∀ i z, mean μ (f i) r z ≤ h i z)
    (i j : I) (hsi : Stable S (f i) t) (hsj : Stable S (h j) t)
    (hp : ∀ y, mean μ (fun z ↦ h i z * h j z) v y ≤ p * d) :
    OrderedScore μ l S
      (fun z ↦ splitScore d (fun i ↦ f i z) (fun i ↦ h i z) (some (i,j))) p := by
  refine ⟨u,a,t,hl,ha,hu,?_,?_⟩
  · intro k hk hn y b
    simp only [splitScore, hsi k hk hn y b, hsj k hk hn y b]
  · intro y
    rw [hr]
    exact (splitScore_pair hμ f h v r y hd hs hh hf i j).trans ((div_le_iff₀ hd).mpr (hp y))

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [∀ a, Fintype (B a)] in
/-- A clique of scores strictly below one forces the total weight of
the original tests to be strictly below one on this assignment. -/
theorem splitScore_recover {U : J → Finset A} {F : J → (∀ a, B a) → ℝ}
    {y : ∀ a, B a} {v : Option (I × I) → J}
    (hv : Function.Injective v) {a : A} (ha : ∀ t, a ∈ U (v t))
    {f h : I → ℝ} (hd : 0 < d) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ h i)
    (hs : ∀ t, F (v t) y = splitScore d f h t)
    (hg : Good (compatible U) F y) :
    ∑ i, f i < 1 := by
  have hq : Clique (compatible U) (univ.image v) := by
    intro i hi j hj _ he
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    exact disjoint_left.mp (mem_filter.mp he).2 (ha s) (ha t)
  have hc := hg _ hq
  rw [sum_image hv.injOn] at hc
  simp_rw [hs] at hc
  exact lt_of_le_of_lt (splitScore_majorant hd hf hh) hc

/-- Simultaneously avoid every unit-cost obstruction in every block.
Scores for different blocks may share variables. Extra scores may encode
further exclusions. -/
theorem exists_split_avoidance {K : Type*}
    (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    {U : J → Finset A} {F : J → (∀ a, B a) → ℝ}
    {p x : J → ℝ} (hF : ∀ j y, 0 ≤ F j y)
    (ho : ∀ j, OrderedScore μ l (U j) (F j) (p j))
    (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, 0 ≤ x j) (hx' : ∀ j, x j < 1)
    (hb : ∀ j, p j ≤ x j * ∏ i ∈ univ.erase j \ compatible U j, (1 - x i))
    {v : K → Option (I × I) → J} {a : K → A}
    (hv : ∀ k, Function.Injective (v k)) (ha : ∀ k t, a k ∈ U (v k t))
    {d : K → ℝ} {f h : K → I → (∀ a, B a) → ℝ}
    (hd : ∀ k, 0 < d k) (hf : ∀ k i z, 0 ≤ f k i z) (hh : ∀ k i z, 0 ≤ h k i z)
    (hs : ∀ k t z, F (v k t) z =
      splitScore (d k) (fun i ↦ f k i z) (fun i ↦ h k i z) t) :
    ∃ y, Good (compatible U) F y ∧ ∀ k i, f k i y < 1 := by
  obtain ⟨y,hy⟩ := exists_ordered_assignment hμ h1 hF ho hp hx hx' hb
  refine ⟨y,hy,fun k i ↦ ?_⟩
  have ht := splitScore_recover (hv k) (ha k) (hd k)
    (fun j ↦ hf k j y) (fun j ↦ hh k j y) (fun t ↦ hs k t y) hy
  exact lt_of_le_of_lt (single_le_sum (f := fun j ↦ f k j y)
    (fun j _ ↦ hf k j y) (mem_univ i)) ht

end Erdos11.Ordered
end

#print axioms Erdos11.Ordered.splitScore_nonneg
#print axioms Erdos11.Ordered.splitScore_overflow
#print axioms Erdos11.Ordered.splitScore_majorant
#print axioms Erdos11.Ordered.splitScore_light
#print axioms Erdos11.Ordered.splitScore_pair
#print axioms Erdos11.Ordered.ordered_light
#print axioms Erdos11.Ordered.ordered_pair
#print axioms Erdos11.Ordered.splitScore_recover
#print axioms Erdos11.Ordered.exists_split_avoidance
