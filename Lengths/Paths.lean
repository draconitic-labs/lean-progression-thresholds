module

public import Lengths.Popular

/-!
# A model using three-edge paths

An auxiliary set need only have a small expansion ratio when the
good vertices are added. Count paths into all right vertices at once,
then take a level set. This avoids a logarithmic loss from pigeonholing
degrees into dyadic ranges.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Lengths.Popular

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma flip (A B T : Finset G) :
    (∑ y ∈ A, #(nbr B T y)) = ∑ z ∈ B, #(nbr A T z) := by
  unfold nbr
  rw [exchange A B (fun y z ↦ z + y ∈ T)]
  apply sum_congr rfl
  intro z _
  simp only [add_comm z]

def heavy (A T : Finset G) (H : ℕ) := A.filter fun x ↦ #A ≤ 4 * H * #(nbr A T x)

private lemma reserve {A T : Finset G} {H : ℕ} (he : #A^2 ≤ H * #(edges A T)) :
    3 * #A^2 ≤ 4 * H * ∑ y ∈ A, #(nbr (heavy A T H) T y) := by
  let R := heavy A T H
  have hr : R ⊆ A := filter_subset _ _
  have hm : 4 * H * (∑ x ∈ A \ R, #(nbr A T x)) ≤ #A^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _x ∈ A \ R, #A := by
        apply sum_le_sum
        intro x hx
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun h ↦ h2 (mem_filter.mpr ⟨h1,h⟩)
      _ ≤ #A^2 := by
        rw [sum_const, Nat.nsmul_eq_mul, sq]
        exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  have hs := sum_sdiff hr (f := fun x ↦ #(nbr A T x))
  rw [degree_sum] at hs
  rw [flip]
  change 3 * #A^2 ≤ 4 * H * ∑ y ∈ R, #(nbr A T y)
  rw [← hs] at he
  linarith only [he,hm]

private lemma pick {A T : Finset G} {H : ℕ} (hA : A.Nonempty)
    (he : #A^2 ≤ H * #(edges A T)) :
    ∃ B ⊆ heavy A T H, #A ≤ 2*H*#B ∧
      16*H * #(holes B (freq T #A (128*H^3))) ≤ #B^2 := by
  let R := heavy A T H
  let Q := freq T #A (128*H^3)
  have hn := hA.card_pos
  have hH : 0 < H := Nat.pos_of_mul_pos_right ((by positivity : 0 < #A^2).trans_le he)
  have hz : ∃ y ∈ A, #A^2 + 64*H^3 * #(holes (nbr A T y) Q) ≤
      2 * H * #A * #(nbr R T y) := by
    by_contra! h
    have hi := sum_lt_sum_of_nonempty hA h
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, Nat.nsmul_eq_mul] at hi
    have hj : 128*H^3 * (∑ y ∈ A, #(holes (nbr A T y) Q)) ≤ #A^3 :=
      few_holes A T hA (128*H^3)
    have hk : 3 * #A^2 ≤ 4 * H * ∑ y ∈ A, #(nbr R T y) := reserve he
    linarith only [hi,hj,Nat.mul_le_mul_left #A hk]
  obtain ⟨y,_,hy⟩ := hz
  let B := nbr R T y
  have hB : B ⊆ nbr A T y := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
  have hv : holes B Q ⊆ holes (nbr A T y) Q := by
    intro u hu
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨product_subset_product hB hB h1,h2⟩
  have hb : #A ≤ 2*H*#B := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = #A^2 := (sq _).symm
      _ ≤ _ := (Nat.le_add_right _ _).trans hy
      _ = _ := by dsimp [B]; ring
  refine ⟨B,filter_subset _ _,hb,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * H^2 by positivity)
  calc
    _ = 64*H^3 * #(holes B Q) := by ring
    _ ≤ 64*H^3 * #(holes (nbr A T y) Q) := Nat.mul_le_mul_left _ (card_le_card hv)
    _ ≤ 2*H*#A*#B := (Nat.le_add_left _ _).trans hy
    _ ≤ 2*H*(2*H*#B)*#B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = _ := by ring

private lemma prune {B Q : Finset G} (hb : B.Nonempty) {H : ℕ}
    (hh : 16 * H * #(holes B Q) ≤ #B^2) :
    ∃ C ⊆ B, #B ≤ 2 * #C ∧ ∀ x ∈ C, 8 * H * #(miss B Q x) ≤ #B := by
  let C := B.filter fun x ↦ 8 * H * #(miss B Q x) ≤ #B
  let U := B \ C
  have hC : C ⊆ B := filter_subset _ _
  have hU : U ⊆ B := sdiff_subset
  have hbound : #U * #B ≤ 8 * H * #(holes B Q) := by
    calc
      _ = ∑ _x ∈ U, #B := by simp
      _ ≤ ∑ x ∈ U, 8 * H * #(miss B Q x) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun h ↦ h2 (mem_filter.mpr ⟨h1,h⟩)
      _ ≤ ∑ x ∈ B, 8 * H * #(miss B Q x) :=
        sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ ↦ Nat.zero_le _)
      _ = _ := by rw [← mul_sum, holes, filter_prod]; rfl
  have h2 : 2 * #U ≤ #B := by
    apply Nat.le_of_mul_le_mul_right _ hb.card_pos
    linarith only [hh,hbound]
  have htotal : #U + #C = #B := card_sdiff_add_card_eq_card hC
  exact ⟨C,hC,by omega,fun _ hx ↦ (mem_filter.mp hx).2⟩

private def layer {α : Type*} (A : Finset α) (w : α → ℕ) (i : ℕ) :=
  A.filter fun x ↦ i < w x

private lemma layer_sum {α : Type*} (A : Finset α) (w : α → ℕ) (n : ℕ) :
    (∑ i ∈ range n, #(layer A w i)) = ∑ x ∈ A, min n (w x) := by
  unfold layer
  rw [exchange (range n) A (fun i x ↦ i < w x)]
  apply sum_congr rfl
  intro x _
  have he : (range n).filter (fun i ↦ i < w x) = range (min n (w x)) := by
    ext i
    simp [lt_min_iff]
  rw [he,card_range]

/-- One ratio is no larger than the ratio of the sums. Empty
level sets contribute zero and can be discarded. -/
private lemma level {A C : Finset G} {w : G → ℕ} {n K : ℕ}
    (h : 0 < ∑ i ∈ range n, #(layer A w i))
    (he : (∑ i ∈ range n, #(layer A w i + C)) ≤ K * ∑ i ∈ range n, #(layer A w i)) :
    ∃ Y ⊆ A, Y.Nonempty ∧ #(Y+C) ≤ K * #Y := by
  by_contra! hh
  have hz : ∀ i ∈ range n, K * #(layer A w i) ≤ #(layer A w i + C) := by
    intro i _
    by_cases hp : (layer A w i).Nonempty
    · exact (hh _ (filter_subset _ _) hp).le
    · rw [not_nonempty_iff_eq_empty.mp hp, card_empty,mul_zero]
      exact Nat.zero_le _
  have hu : ∃ i ∈ range n, K * #(layer A w i) < #(layer A w i + C) := by
    obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨i,hi,hh _ (filter_subset _ _) (card_pos.mp (Nat.pos_of_ne_zero hp))⟩
  rw [mul_sum] at he
  exact (not_lt_of_ge he) (sum_lt_sum hz hu)

private def mass (Q T : Finset G) (u : G) :=
  #((Q ×ˢ T).filter fun p ↦ p.1 + p.2 = u)

private def weight (B T : Finset G) (H : ℕ) (y : G) :=
  #(nbr B T y) - #B / (8*H)

private lemma lower {A B T : Finset G} {H : ℕ}
    (hB : B ⊆ heavy A T H) :
    #A * #B ≤ 8*H * ∑ i ∈ range #B, #(layer A (weight B T H) i) := by
  have h1 : #B * #A ≤ 4*H * ∑ z ∈ B, #(nbr A T z) := by
    rw [mul_sum]
    calc
      _ = ∑ _z ∈ B, #A := by simp
      _ ≤ _ := sum_le_sum fun z hz ↦ (mem_filter.mp (hB hz)).2
  rw [← flip] at h1
  have hl : 8*H * (∑ y ∈ A, #(nbr B T y)) ≤
      8*H * (∑ y ∈ A, min #B (weight B T H y)) + #A * #B := by
    have hconst : #A * #B = ∑ _x ∈ A, #B := by simp
    rw [mul_sum, mul_sum, hconst, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have ht : #(nbr B T y) ≤ #B := card_filter_le _ _
    have ht' : weight B T H y ≤ #B := (Nat.sub_le _ _).trans ht
    rw [min_eq_right ht',weight]
    have hd := Nat.div_mul_le_self #B (8*H)
    have he : #(nbr B T y) ≤ #(nbr B T y) - #B / (8*H) + #B / (8*H) := by omega
    linarith only [hd, Nat.mul_le_mul_left (8*H) he]
  rw [layer_sum]
  linarith only [h1,hl]

private lemma covers {B Q T C : Finset G} {H : ℕ} (hH : 0 < H)
    (hc : ∀ x ∈ C, 8*H * #(miss B Q x) ≤ #B) (x : G) (hx : x ∈ C) (y : G) :
    weight B T H y ≤ mass Q T (y+x) := by
  let U := nbr B T y
  let V := miss B Q x
  have ht : #V ≤ #B / (8*H) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hc x hx)
  have hcount : #U ≤ #(U \ V) + #V := by
    calc
      _ ≤ #((U \ V) ∪ V) := by
        apply card_le_card
        intro z hz
        by_cases hm : z ∈ V
        · exact mem_union_right _ hm
        exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hm⟩)
      _ ≤ _ := card_union_le _ _
  apply le_trans (show weight B T H y ≤ #(U \ V) from by
    change #U - #B / (8*H) ≤ _
    omega)
  unfold mass
  apply card_le_card_of_injOn (fun z ↦ (x-z,z+y))
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hz
    obtain ⟨hb,he⟩ := mem_filter.mp hu
    have hq : x-z ∈ Q := by
      by_contra hn
      exact hv (mem_filter.mpr ⟨hb,hn⟩)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,he⟩, by dsimp; abel⟩
  · intro z _ w _ he
    exact add_right_cancel (congrArg Prod.snd he)

private lemma upper {B Q T C : Finset G} (A : Finset G) {H : ℕ} (hH : 0 < H)
    (hc : ∀ x ∈ C, 8*H * #(miss B Q x) ≤ #B) :
    (∑ i ∈ range #B, #(layer A (weight B T H) i + C)) ≤ #Q * #T := by
  calc
    _ ≤ ∑ i ∈ range #B, #(layer (Q+T) (mass Q T) i) := by
      apply sum_le_sum
      intro i _
      apply card_le_card
      intro u hu
      obtain ⟨y,hy,x,hx,rfl⟩ := mem_add.mp hu
      have ht := lt_of_lt_of_le (mem_filter.mp hy).2 (covers (T := T) hH hc x hx y)
      have ht' : 0 < mass Q T (y+x) := Nat.zero_le _ |>.trans_lt ht
      obtain ⟨⟨z,v⟩,hp⟩ := card_pos.mp ht'
      obtain ⟨hzt,he⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨?_, ht⟩
      rw [← he]
      exact add_mem_add (mem_product.mp hzt).1 (mem_product.mp hzt).2
    _ = ∑ u ∈ Q+T, min #B (mass Q T u) := layer_sum _ _ _
    _ ≤ ∑ u ∈ Q+T, mass Q T u := sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = #((Q ×ˢ T).filter fun z ↦ z.1 + z.2 ∈ Q+T) :=
      sum_card_fiberwise_eq_card_filter (Q ×ˢ T) (Q+T) (fun z ↦ z.1 + z.2)
    _ ≤ _ := (card_filter_le _ _).trans_eq (card_product _ _)

/-- A graph with many edges and few edge sums gives an auxiliary subset
Y of right vertices that expands by at most 2048 H^5 on addition of C. -/
theorem paths {A T : Finset G} {H : ℕ} (hA : A.Nonempty) (hT : #T ≤ #A)
    (he : #A^2 ≤ H * #(edges A T)) :
    ∃ C ⊆ A, C.Nonempty ∧ #A ≤ 4 * H * #C ∧
      ∃ Y ⊆ A, Y.Nonempty ∧ #(Y+C) ≤ 2048 * H^5 * #Y := by
  have hn := hA.card_pos
  have hH : 0 < H := Nat.pos_of_mul_pos_right ((by positivity : 0 < #A^2).trans_le he)
  obtain ⟨B,hB,hb,hh⟩ := pick hA he
  have hb0 := Nat.pos_of_mul_pos_left (hn.trans_le hb)
  let Q := freq T #A (128*H^3)
  change 16 * H * #(holes B Q) ≤ #B^2 at hh
  obtain ⟨C,hC,hc,hgood⟩ := prune (card_pos.mp hb0) hh
  have hc0 : 0 < #C := by omega
  have hsub : heavy A T H ⊆ A := filter_subset _ _
  refine ⟨C,hC.trans (hB.trans hsub),card_pos.mp hc0,?_,?_⟩
  · exact hb.trans ((Nat.mul_le_mul_left _ hc).trans_eq (by ring))
  let m := ∑ i ∈ range #B, #(layer A (weight B T H) i)
  have hm : #A^2 ≤ 16 * H^2 * m := by
    calc
      _ = #A * #A := sq _
      _ ≤ #A * (2*H*#B) := Nat.mul_le_mul_left _ hb
      _ = 2 * H * (#A * #B) := by ring
      _ ≤ 2 * H * (8*H*m) := Nat.mul_le_mul_left _ (lower hB)
      _ = _ := by ring
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left ((by positivity : 0 < #A^2).trans_le hm)
  apply level (A := A) (w := weight B T H) (n := #B) hm0
  calc
    _ ≤ #Q * #T := upper A hH hgood
    _ ≤ #Q * #A := Nat.mul_le_mul_left _ hT
    _ ≤ 128 * H^3 * #T^2 := freq_bound T _ _
    _ ≤ 128 * H^3 * #A^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT 2)
    _ ≤ 128 * H^3 * (16 * H^2 * m) := Nat.mul_le_mul_left _ hm
    _ = 2048 * H^5 * m := by ring

end Lengths.Popular
