module

public import Lengths.Interval

/-!
# Comparing the threshold to the largest progression-free subset of an interval

The upper comparison is stated with integer powers to keep the finite
constants explicit. The exponent 21 arises from the three-edge argument.
-/

@[expose] public section

open Finset

namespace Lengths

open scoped Classical in
noncomputable def extremal (k n : ℕ) :=
  ((range n).powerset.filter fun S ↦ ¬ Contains k S).sup Finset.card

open scoped Classical in
lemma le_extremal {S : Finset ℕ} {k n : ℕ} (hs : S ⊆ range n)
    (hf : ¬ Contains k S) : #S ≤ extremal k n :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs,hf⟩)

lemma extremal_set {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ S ⊆ range n, ¬ Contains k S ∧ #S = extremal k n := by
  classical
  let T := (range n).powerset.filter fun S ↦ ¬ Contains k S
  have hT : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    empty_free hk⟩⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image T Finset.card hT
  obtain ⟨hs,hf⟩ := mem_filter.mp hS
  exact ⟨S,mem_powerset.mp hs,hf,le_antisymm
    (le_extremal (mem_powerset.mp hs) hf) (Finset.sup_le hm)⟩

lemma extremal_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : extremal k n ≤ n := by
  obtain ⟨S,hs,_,he⟩ := extremal_set hk n
  exact he.symm.trans_le ((card_le_card hs).trans_eq (card_range n))

lemma extremal_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) : 0 < extremal k n := by
  have hf : ¬ Contains k {0} := by
    rintro ⟨a,d,hd,h⟩
    have := mem_singleton.mp (h 1 hk)
    omega
  exact (card_singleton 0).symm.trans_le (le_extremal (singleton_subset_iff.mpr
    (mem_range.mpr hn)) hf)

private lemma loss_le {H : ℕ} (hH : 0 < H) : loss H ≤ loss 1 * H^21 := by
  have ha : H ≤ H^21 := by simpa using Nat.pow_le_pow_right hH (show 1 ≤ 21 by decide)
  unfold loss
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ha) _).trans_eq (by ring)

/-- If the maximum number of s-term progressions in a k-free set of n
integers is p n², then p^21 ≤ (2^21 * loss 1) r_k(n) / n. -/
theorem upper_comparison {s k : ℕ} (hs : 3 ≤ s) (hk : 3 ≤ k) (n : ℕ) :
    n * (F s k n - 1)^21 ≤ loss 1 * (2*n^2)^21 * extremal k n := by
  obtain ⟨A,hA,hf,hw⟩ := witness (F_pos s n hk)
  let u := F s k n - 1
  by_cases hu : u = 0
  · change n * u^21 ≤ _
    simp [hu]
  have hle : u ≤ count s A := by unfold u; omega
  have hle' : u ≤ n^2 := hle.trans ((count_le_sq s A).trans_eq (by rw [hA]))
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ hu (by simpa [h] using hle'))
  let H := n^2 / u + 1
  have hH : 0 < H := Nat.succ_pos _
  have hi : n^2 ≤ H * count s A :=
    (Nat.lt_mul_div_succ (n^2) (Nat.pos_of_ne_zero hu)).le.trans
      ((Nat.mul_comm u H).le.trans (Nat.mul_le_mul_left H hle))
  have hj : H * u ≤ 2*n^2 := by
    unfold H
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hle'
  have hna : 0 < #A := hA.symm ▸ hn
  rw [← hA] at hi
  obtain ⟨Y,hy,hno,hd⟩ := transfer hs (by omega : 2 ≤ k) (card_pos.mp hna) hf hi
  rw [hA] at hy hd
  calc
    _ ≤ (loss 1 * H^21 * extremal k n) * u^21 :=
      Nat.mul_le_mul_right _ (hd.trans (Nat.mul_le_mul (loss_le hH) (le_extremal hy hno)))
    _ = loss 1 * (H*u)^21 * extremal k n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _))

end Lengths
