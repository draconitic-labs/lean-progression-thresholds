module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# The progression threshold

A nonconstant progression is counted once, in increasing order. We keep the
first two terms as its key. The single-term convention is handled separately.
-/

@[expose] public section

open Finset

namespace Lengths

def Contains (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

def pairs (s : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧
    ∀ i ∈ range s, p.1 + i * (p.2 - p.1) ∈ A

def count (s : ℕ) (A : Finset ℕ) : ℕ :=
  if s = 1 then #A else #(pairs s A)

lemma mem_pairs {s a b : ℕ} {A : Finset ℕ} :
    (a, b) ∈ pairs s A ↔ a ∈ A ∧ b ∈ A ∧ a < b ∧
      ∀ i : ℕ, i < s → a + i * (b - a) ∈ A := by
  simp [pairs, and_assoc]

lemma count_le_sq (s : ℕ) (A : Finset ℕ) : count s A ≤ #A ^ 2 := by
  by_cases h : s = 1
  · simp only [count, ite_eq_left h]
    rcases Nat.eq_zero_or_pos #A with hA | hA
    · simp [hA]
    simpa using Nat.pow_le_pow_right hA (show 1 ≤ 2 by decide)
  simp only [count, ite_eq_right h, pairs]
  exact (card_filter_le _ _).trans_eq (by simp [pow_two])

def Forces (s k n t : ℕ) : Prop :=
  ∀ A : Finset ℕ, #A = n → t ≤ count s A → Contains k A

lemma threshold_exists (s k n : ℕ) : ∃ t, Forces s k n t := by
  refine ⟨n ^ 2 + 1, ?_⟩
  intro A hA h
  have := count_le_sq s A
  rw [hA] at this
  omega

/-- The least t for which every n-element set with at least t short
progressions contains a k-term progression. Arguments are s, k, n. -/
noncomputable def F (s k n : ℕ) : ℕ := by
  classical
  exact Nat.find (threshold_exists s k n)

lemma forces_F (s k n : ℕ) : Forces s k n (F s k n) := by
  classical
  exact Nat.find_spec (threshold_exists s k n)

lemma F_le_of_forces {s k n t : ℕ} (h : Forces s k n t) : F s k n ≤ t := by
  classical
  exact Nat.find_min' (threshold_exists s k n) h

lemma F_le (s k n : ℕ) : F s k n ≤ n ^ 2 + 1 := by
  apply F_le_of_forces
  intro A hA h
  have := count_le_sq s A
  rw [hA] at this
  omega

lemma witness {s k n : ℕ} (h : 0 < F s k n) :
    ∃ A : Finset ℕ, #A = n ∧ ¬Contains k A ∧ F s k n ≤ count s A + 1 := by
  have ht : ¬Forces s k n (F s k n - 1) := fun h' ↦ by
    have := F_le_of_forces h'
    omega
  unfold Forces at ht
  push Not at ht
  obtain ⟨A, hA, hC, hK⟩ := ht
  exact ⟨A, hA, hK, by omega⟩

lemma count_mono (s : ℕ) {A B : Finset ℕ} (h : A ⊆ B) :
    count s A ≤ count s B := by
  unfold count
  split
  · exact card_le_card h
  apply card_le_card
  rintro ⟨a,b⟩ hp
  obtain ⟨ha, hb, hab, hr⟩ := mem_pairs.mp hp
  exact mem_pairs.mpr ⟨h ha, h hb, hab, fun i hi ↦ h (hr i hi)⟩

private lemma enlarge {k : ℕ} (hk : 3 ≤ k) (A : Finset ℕ) (hf : ¬Contains k A) :
    ∃ B : Finset ℕ, A ⊆ B ∧ #B = #A + 1 ∧ ¬Contains k B := by
  let x := 2 * A.sup id + 1
  have big : ∀ a ∈ A, 2 * a < x := by
    intro a ha
    have h : a ≤ A.sup id := Finset.le_sup (f := id) ha
    dsimp [x]
    omega
  have hx : x ∉ A := fun h ↦ by have := big x h; omega
  refine ⟨insert x A, subset_insert _ _, card_insert_of_notMem hx, ?_⟩
  rintro ⟨a,d,hd,hr⟩
  apply hf
  refine ⟨a,d,hd,?_⟩
  intro i hi
  rcases mem_insert.mp (hr i hi) with he | he
  · have hlast := mem_insert.mp (hr (k-1) (by omega))
    have hle : a + (k-1)*d ≤ x := by
      rcases hlast with h|h
      · exact h.le
      have := big _ h
      omega
    have hprev := mem_insert.mp (hr (k-2) (by omega))
    have hstep : a + (k-1)*d = a + (k-2)*d + d := by
      rw [show k-1 = k-2+1 by omega, Nat.add_mul, one_mul, add_assoc]
    have hbound := Nat.mul_le_mul_right d (show 1 ≤ k-2 by omega)
    rw [one_mul] at hbound
    have him := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    rcases hprev with h | h
    · omega
    have := big _ h
    omega
  · exact he

theorem pad {k n : ℕ} (hk : 3 ≤ k) {A : Finset ℕ} (hf : ¬Contains k A)
    (hn : #A ≤ n) : ∃ B : Finset ℕ, A ⊆ B ∧ #B = n ∧ ¬Contains k B := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨A, Subset.rfl, rfl, hf⟩
  | succ n _ ih =>
    obtain ⟨B, hB, hBn, hb⟩ := ih
    obtain ⟨C, hC, hCn, hc⟩ := enlarge hk B hb
    exact ⟨C, hB.trans hC, hCn.trans (congrArg (· + 1) hBn), hc⟩

lemma count_lt_F {k n : ℕ} (s : ℕ) (hk : 3 ≤ k) {A : Finset ℕ} (hf : ¬Contains k A)
    (hn : #A ≤ n) : count s A < F s k n := by
  obtain ⟨B, hB, hBn, hb⟩ := pad hk hf hn
  exact (count_mono s hB).trans_lt (lt_of_not_ge fun h ↦ hb (forces_F s k n B hBn h))

lemma empty_free {k : ℕ} (hk : 1 ≤ k) : ¬Contains k ∅ := by
  rintro ⟨a,d,_,hr⟩
  exact notMem_empty _ (hr 0 hk)

lemma F_pos {k : ℕ} (s n : ℕ) (hk : 3 ≤ k) : 0 < F s k n :=
  lt_of_le_of_lt (Nat.zero_le _) (count_lt_F s hk (empty_free (by omega)) (by simp))

lemma count_two (A : Finset ℕ) : count 2 A = (#A).choose 2 := by
  have h : pairs 2 A = (A ×ˢ A).filter (fun p ↦ p.1 < p.2) := by
    ext ⟨a,b⟩
    rw [mem_pairs, mem_filter, mem_product]
    constructor
    · exact fun ⟨ha,hb,hab,_⟩ ↦ ⟨⟨ha,hb⟩,hab⟩
    rintro ⟨⟨ha,hb⟩,hab⟩
    refine ⟨ha, hb, hab, ?_⟩
    intro i hi
    interval_cases i
    · simpa using ha
    · simpa [Nat.add_sub_of_le hab.le] using hb
  simp [count, h, card_product_filter_lt]

theorem F_single {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : F 1 k n = n + 1 := by
  obtain ⟨A, _, hA, hf⟩ := pad (n := n) hk (empty_free (by omega)) (by simp)
  have h := count_lt_F 1 hk hf hA.le
  simp [count, hA] at h
  apply le_antisymm _ h
  apply F_le_of_forces
  intro B hB hc
  simp [count, hB] at hc

theorem F_two {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : F 2 k n = n.choose 2 + 1 := by
  obtain ⟨A, _, hA, hf⟩ := pad (n := n) hk (empty_free (by omega)) (by simp)
  have h := count_lt_F 2 hk hf hA.le
  rw [count_two, hA] at h
  apply le_antisymm _ h
  apply F_le_of_forces
  intro B hB hc
  rw [count_two, hB] at hc
  omega

end Lengths
