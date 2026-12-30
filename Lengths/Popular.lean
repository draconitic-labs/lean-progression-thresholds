module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

/-!
# Restricted sums and popular differences

Counting missing pairs in neighborhoods supplies the popular differences
for the three-edge argument. All estimates use natural numbers.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Lengths.Popular

lemma filter_prod {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    #((A ×ˢ B).filter P) = ∑ x ∈ A, #{y ∈ B | P (x,y)} := by
  simp only [card_eq_sum_ones, sum_filter, sum_product]

lemma exchange {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    (∑ x ∈ A, #{y ∈ B | P x y}) = ∑ y ∈ B, #{x ∈ A | P x y} := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def reps (T : Finset G) (d : G) := (T ×ˢ T).filter fun q ↦ q.1 - q.2 = d

def freq (T : Finset G) (n L : ℕ) :=
  (T-T).filter fun d ↦ n ≤ L * #(reps T d)

lemma freq_bound (T : Finset G) (n L : ℕ) :
    #(freq T n L) * n ≤ L * #T^2 := by
  let Q := freq T n L
  calc
    #Q * n = ∑ _d ∈ Q, n := by simp
    _ ≤ ∑ d ∈ Q, L * #(reps T d) := sum_le_sum fun _ h ↦ (mem_filter.mp h).2
    _ = L * #((T ×ˢ T).filter (fun q ↦ q.1 - q.2 ∈ Q)) := by
      rw [← mul_sum]
      exact congrArg (L * ·) (sum_card_fiberwise_eq_card_filter (T ×ˢ T) Q (fun q ↦ q.1 - q.2))
    _ ≤ L * #T^2 := Nat.mul_le_mul_left _
      ((card_filter_le (T ×ˢ T) (fun q ↦ q.1 - q.2 ∈ Q)).trans_eq (by simp [pow_two]))

lemma freq_intro {T : Finset G} {d : G} {n L : ℕ} (hn : 0 < n)
    (h : n ≤ L * #(reps T d)) : d ∈ freq T n L := by
  have hp : 0 < #(reps T d) := Nat.pos_of_mul_pos_left (hn.trans_le h)
  obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp hp
  obtain ⟨ht,he⟩ := mem_filter.mp hab
  exact mem_filter.mpr ⟨he ▸ sub_mem_sub (mem_product.mp ht).1 (mem_product.mp ht).2,h⟩

def holes (B Q : Finset G) := (B ×ˢ B).filter fun p ↦ p.1 - p.2 ∉ Q
def miss (B Q : Finset G) (x : G) := B.filter fun y ↦ x-y ∉ Q
def nbr (A T : Finset G) (y : G) := A.filter fun x ↦ x+y ∈ T
def edges (A T : Finset G) := (A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ T

lemma degree_sum (A T : Finset G) : (∑ y ∈ A, #(nbr A T y)) = #(edges A T) := by
  unfold edges nbr
  rw [filter_prod]
  apply sum_congr rfl
  intro y _
  simp only [add_comm y]

lemma common (A T : Finset G) (x z : G) :
    #{y ∈ A | x+y ∈ T ∧ z+y ∈ T} ≤ #(reps T (x-z)) := by
  apply card_le_card_of_injOn (fun y ↦ (x+y,z+y))
  · intro y hy
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩, by simp⟩
  · intro u _ v _ he
    exact add_left_cancel (congrArg Prod.fst he)

lemma hole_sum (A T Q : Finset G) :
    (∑ y ∈ A, #(holes (nbr A T y) Q)) =
      ∑ p ∈ holes A Q, #{y ∈ A | p.1+y ∈ T ∧ p.2+y ∈ T} := by
  rw [exchange (holes A Q) A (fun p y ↦ p.1+y ∈ T ∧ p.2+y ∈ T)]
  apply sum_congr rfl
  intro y _
  apply congrArg Finset.card
  ext ⟨x,z⟩
  simp only [holes,nbr,mem_filter,mem_product]
  tauto

lemma few_holes (A T : Finset G) (hA : A.Nonempty) (L : ℕ) :
    L * (∑ y ∈ A, #(holes (nbr A T y) (freq T #A L))) ≤ #A^3 := by
  let Q := freq T #A L
  rw [hole_sum, mul_sum]
  calc
    _ ≤ ∑ _ ∈ holes A Q, #A := by
      apply sum_le_sum
      intro p hp
      have hl : L * #(reps T (p.1-p.2)) < #A :=
        lt_of_not_ge fun h ↦ (mem_filter.mp hp).2 (freq_intro hA.card_pos h)
      exact (Nat.mul_le_mul_left L (common A T p.1 p.2)).trans hl.le
    _ = #(holes A Q) * #A := by simp
    _ ≤ #A^3 := (Nat.mul_le_mul_right #A (card_filter_le _ _)).trans_eq
      (by rw [card_product]; ring)

end Lengths.Popular
