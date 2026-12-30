module

public import Lengths.Stack
public import Lengths.Moments

/-!
# Increasing the size of a progression-free set by a prescribed factor

Multiply by a sphere of dimension m+2 in base 2d. The product gains at
least d^m/(m+3) in size at cost 2(2d)^(m+2) in the length of the interval.
-/

@[expose] public section

open Finset

namespace Lengths
namespace Layers

lemma code_lt {m b : ℕ} {x : Vec m} (hx : ∀ i, x i < b) : code b x < b^m := by
  induction m with
  | zero => simp [code]
  | succ n ih =>
    have hl := ih (x := fun i ↦ x i.succ) (fun i ↦ hx _)
    have h := Nat.mul_le_mul_left b hl
    rw [Nat.mul_succ] at h
    rw [pow_succ',code]
    have := hx 0
    omega

private lemma one_sphere {k m d r : ℕ} (hk : 3 ≤ k) :
    ¬ Contains k (((box m d).filter fun x ↦ size x = r).image (code (2*d))) := by
  rintro ⟨a,u,hu,ha⟩
  obtain ⟨x,hx,h0⟩ := mem_image.mp (ha 0 (by omega))
  obtain ⟨y,hy,h1⟩ := mem_image.mp (ha 1 (by omega))
  obtain ⟨z,hz,h2⟩ := mem_image.mp (ha 2 (by omega))
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  have he : code (2*d) x + code (2*d) z = code (2*d) y + code (2*d) y := by omega
  rw [← code_add,← code_add] at he
  have rel := code_inj (2*d)
    (fun i ↦ show x i + z i < 2*d by
      have := box_mem.mp hx i; have := box_mem.mp hz i; omega)
    (fun i ↦ show y i + y i < 2*d by have := box_mem.mp hy i; omega) he
  rw [sphere (ex.trans ey.symm) (ez.trans ey.symm) (fun i ↦ congrFun rel i)] at h0
  omega

theorem sphere_box {m k d : ℕ} (hk : 3 ≤ k) (hd : 0 < d) :
    ∃ T ⊆ range ((2*d)^(m+2)), ¬ Contains k T ∧ d^m ≤ (m+3) * #T := by
  let M := (m+2)*(d-1)^2 + 1
  let D := box (m+2) d
  have hmap : ∀ x ∈ D, size x ∈ range M := by
    intro x hx
    have := choices_mem (x,x) (mem_product.mpr ⟨hx,hx⟩)
    exact (mem_product.mp this).1
  let fiber (r : ℕ) := D.filter fun x ↦ size x = r
  have hM : (range M).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨r,_,hr⟩ := exists_max_image (range M) (fun r ↦ #(fiber r)) hM
  have hf : #D ≤ #(range M) * #(fiber r) := by
    by_contra! h
    obtain ⟨v,hv,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap h
    exact hbig.not_ge (hr v hv)
  have hb : ∀ x ∈ fiber r, ∀ i, x i < 2*d := by
    intro x hx i
    have := box_mem.mp (mem_filter.mp hx).1 i
    omega
  refine ⟨(fiber r).image (code (2*d)),?_,one_sphere hk,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (code_lt (hb x hx))
  have hinj : Set.InjOn (code (2*d)) (fiber r) :=
    fun x hx y hy ↦ code_inj _ (hb x hx) (hb y hy)
  rw [card_image_of_injOn hinj]
  have hle : M ≤ (m+3) * d^2 := by
    have := Nat.mul_le_mul_left (m+2) (Nat.pow_le_pow_left (Nat.sub_le d 1) 2)
    unfold M
    nlinarith
  rw [card_range,show #D = d^(m+2) by simp [D]] at hf
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2 by positivity)
  calc
    _ = d^(m+2) := (pow_add _ _ _).symm
    _ ≤ (m+3)*d^2 * #(fiber r) := hf.trans (Nat.mul_le_mul_right _ hle)
    _ = _ := by ring

end Layers

/-- A direct product with an explicit set containing no three-term progression. -/
theorem amplify {k n d m : ℕ} (hk : 3 ≤ k) (hd : 0 < d) :
    ∃ A ⊆ range (2*n*(2*d)^(m+2)), ¬ Contains k A ∧
      extremal k n * d^m ≤ (m+3) * #A := by
  obtain ⟨B,hb,hf,he⟩ := extremal_set (by omega : 1 ≤ k) n
  obtain ⟨T,ht,hg,hsize⟩ := Layers.sphere_box (m := m) hk hd
  refine ⟨stack B n (fun _ ↦ T),product_range hb ht,
    stack_free hk hb hf (fun _ _ ↦ hg),?_⟩
  rw [← he]
  calc
    _ ≤ #B * ((m+3) * #T) := Nat.mul_le_mul_left _ hsize
    _ = (m+3) * (#B * #T) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (product_card hb T)

end Lengths
