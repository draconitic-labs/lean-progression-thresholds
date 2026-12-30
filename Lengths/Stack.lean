module

public import Lengths.Extremal

/-!
# Stacks of progression-free sets

The low digit runs through one set. For each digit independently the high
part may come from a different set. Both kinds of set exclude k terms.
-/

@[expose] public section

open Finset

namespace Lengths

def stack (B : Finset ℕ) (n : ℕ) (P : ℕ → Finset ℕ) :=
  B.biUnion fun j ↦ (P j).image fun x ↦ j + (2*n)*x

lemma mem_stack {B : Finset ℕ} {n a : ℕ} {P : ℕ → Finset ℕ} :
    a ∈ stack B n P ↔ ∃ j ∈ B, ∃ x ∈ P j, j + 2*n*x = a := by
  simp [stack]

theorem stack_free {k n : ℕ} (hk : 3 ≤ k) {B : Finset ℕ} (hb : B ⊆ range n)
    (hf : ¬Contains k B) {P : ℕ → Finset ℕ} (hp : ∀ j ∈ B, ¬Contains k (P j)) :
    ¬Contains k (stack B n P) := by
  rintro ⟨a,d,hd,ha⟩
  have hex : ∀ i : ℕ, ∃ j x : ℕ, i < k → j ∈ B ∧ x ∈ P j ∧ j + 2*n*x = a + i*d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨j,hj,x,hx,he⟩ := mem_stack.mp (ha i hi)
      exact ⟨j,x,fun _ ↦ ⟨hj,hx,he⟩⟩
    exact ⟨0,0,fun h ↦ False.elim (hi h)⟩
  choose j x hx using hex
  have rel : ∀ i, i + 2 < k → j i + j (i+2) = j (i+1) + j (i+1) ∧
      x i + x (i+2) = x (i+1) + x (i+1) := by
    intro i hi
    obtain ⟨hj0,_,h0⟩ := hx i (by omega)
    obtain ⟨hj1,_,h1⟩ := hx (i+1) (by omega)
    obtain ⟨hj2,_,h2⟩ := hx (i+2) hi
    have l0 := mem_range.mp (hb hj0)
    have l1 := mem_range.mp (hb hj1)
    have l2 := mem_range.mp (hb hj2)
    exact Layers.split (b := 2*n) (by omega) (by omega) (by nlinarith only [h0,h1,h2])
  obtain ⟨hj0,_,h0⟩ := hx 0 (by omega)
  have h1 := (hx 1 (by omega)).2.2
  have low : ∀ i, i + 2 < k → j i + j (i+2) = j (i+1) + j (i+1) :=
    fun i hi ↦ (rel i hi).1
  have h01 : j 0 = j 1 := by
    by_contra h
    exact hf (from_chain (by omega) j (fun i hi ↦ (hx i hi).1) h low)
  apply hp _ hj0
  refine from_chain (by omega) x ?_ ?_ (fun i hi ↦ (rel i hi).2)
  · intro i hi
    have he := aligned j low i hi
    rw [← h01] at he
    rw [← show j i = j 0 by omega]
    exact (hx i hi).2.1
  · intro he
    rw [h01,he] at h0
    omega

lemma range_free {s k : ℕ} (hk : s < k) : ¬Contains k (range s) := by
  rintro ⟨a,d,hd,h⟩
  have := mem_range.mp (h s hk)
  have ht := Nat.mul_le_mul_left s hd
  omega

lemma shift_free {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ} (hf : ¬Contains k S) (u : ℕ) :
    ¬Contains k (S.image fun x ↦ u + x) := by
  rintro ⟨a,d,hd,h⟩
  obtain ⟨x,_,he⟩ := mem_image.mp (h 0 hk)
  apply hf
  refine ⟨x,d,hd,fun i hi ↦ ?_⟩
  obtain ⟨z,hz,hz'⟩ := mem_image.mp (h i hi)
  rw [show x + i*d = z by omega]
  exact hz

lemma product_card {n : ℕ} {B : Finset ℕ} (hb : B ⊆ range n) (P : Finset ℕ) :
    #B * #P ≤ #(stack B n (fun _ ↦ P)) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p ↦ p.1 + (2*n)*p.2) ?_ ?_
  · intro p h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact mem_stack.mpr ⟨_,h1,_,h2,rfl⟩
  · intro p h q h' he
    have h1 := mem_range.mp (hb (mem_product.mp h).1)
    have h2 := mem_range.mp (hb (mem_product.mp h').1)
    obtain ⟨e0,e1⟩ := Layers.split (b := 2*n) (a := p.1) (c := q.1)
      (u := p.2) (v := q.2) (by omega) (by omega) he
    exact Prod.ext e0 e1

lemma product_range {n L : ℕ} {B P : Finset ℕ} (hb : B ⊆ range n) (hp : P ⊆ range L) :
    stack B n (fun _ ↦ P) ⊆ range (2*n*L) := by
  intro a ha
  obtain ⟨j,hj,x,hx,rfl⟩ := mem_stack.mp ha
  apply mem_range.mpr
  have hj' := mem_range.mp (hb hj)
  have h := Nat.mul_le_mul_left (2*n) (mem_range.mp (hp hx))
  rw [Nat.mul_succ] at h
  omega

end Lengths
