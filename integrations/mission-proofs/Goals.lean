import Conjectures

open Filter Finset Erdos11 Erdos11.Ordered
open scoped Topology

example : erdos_11 ↔ ∀ᶠ n : ℕ in atTop, Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l := Iff.rfl

example {ι : Type*} (f : ι → ℕ) :
    let S := fun n => Odd n ∧ Avoids f n
    Tendsto (frequency S) atTop (𝓝 (sSup (innerDensities S))) :=
  failure_density f

example {ι A : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq A]
    {B : A → Type*} [∀ a, Fintype (B a)] {μ : ∀ a, B a → ℝ}
    {l : List A} {S : ι → Finset A} {F : ι → (∀ a, B a) → ℝ} {p x : ι → ℝ}
    (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (hf : ∀ i y, 0 ≤ F i y) (ho : ∀ i, OrderedScore μ l (S i) (F i) (p i))
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i < 1)
    (hb : ∀ i, p i ≤ x i * ∏ j ∈ univ.erase i \ compatible S i, (1 - x j))
    (y : ∀ a, B a) : (∏ i, (1 - x i)) ≤ success (compatible S) μ F l y :=
  ordered_local_lemma hμ h1 hf ho hp hx hx' hb y

#print axioms Erdos11.failure_density
#print axioms Erdos11.Ordered.ordered_local_lemma
