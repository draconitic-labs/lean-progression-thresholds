module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Lengths.Digits

/-!
# A one-way progression model

Divide a large prime circle into short arcs after a suitable dilation.
Equal sums of two arc numbers imply equal sums in the original group.
The map need only reflect additive relations, so there is no restriction
of the set to an arc and no loss of points.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Lengths.Projection

variable {p : ℕ} [Fact p.Prime]

def span4 (B : Finset (ZMod p)) := (B+B) - (B+B)

lemma span_bound (B : Finset (ZMod p)) : #(span4 B) ≤ #B ^ 4 := by
  exact card_sub_le.trans ((Nat.mul_le_mul card_add_le card_add_le).trans_eq (by ring))

lemma span_lower {B : Finset (ZMod p)} (hB : B.Nonempty) : #B ≤ #(span4 B) :=
  (card_le_card_add_left (t := B) hB).trans (card_le_card_sub_left (hB.add hB))

def short (p b : ℕ) : Finset (ZMod p) :=
  (range (2*b)).image (fun i : ℕ ↦ (i : ZMod p))

lemma dilation (D : Finset (ZMod p)) {b : ℕ} (hc : #D * (2*b) < p) :
    ∃ u : ZMod p, ∀ z ∈ D, u*z ∈ short p b → z = 0 := by
  let bad := fun z : ZMod p ↦ (short p b).image (fun y ↦ y / z)
  have h : #(D.biUnion bad) < #(@univ (ZMod p) _) := by
    rw [card_univ, ZMod.card]
    apply lt_of_le_of_lt _ hc
    refine card_biUnion_le_card_mul D bad (2*b) ?_
    intro z _
    exact card_image_le.trans (card_image_le.trans_eq (card_range _))
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨u, fun z hz hsmall ↦ ?_⟩
  by_contra hn
  exact hu (mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨u*z,hsmall,mul_div_cancel_right₀ _ hn⟩⟩)

private lemma interval {b : ℕ} (hb : 0 < b) {x y v w : ZMod p}
    (ha : x.val / b + y.val / b = v.val / b + w.val / b)
    (hl : v.val + w.val ≤ x.val + y.val) : x+y-(v+w) ∈ short p b := by
  have hr : x.val + y.val - (v.val + w.val) < 2*b := by
    have hd := congrArg (fun t ↦ b*t) ha
    simp only [Nat.mul_add] at hd
    have hx := Nat.mod_add_div x.val b
    have hy := Nat.mod_add_div y.val b
    have hv := Nat.mod_add_div v.val b
    have hw := Nat.mod_add_div w.val b
    have hx' := Nat.mod_lt x.val hb
    have hy' := Nat.mod_lt y.val hb
    omega
  refine mem_image.mpr ⟨_,mem_range.mpr hr,?_⟩
  simp only [Nat.cast_sub hl, Nat.cast_add, ZMod.natCast_zmod_val]

/-- An inverse Freiman homomorphism on at most four times the span size. -/
theorem project {B : Finset (ZMod p)} (hB : B.Nonempty) (hp : 4 * #(span4 B) < p) :
    ∃ f : ZMod p → ℕ, (∀ x, f x < 4 * #(span4 B)) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ v ∈ B, ∀ w ∈ B, f x + f y = f v + f w → x+y = v+w := by
  let D := span4 B
  let b := p / (4 * #D) + 1
  have hD : 0 < #D := hB.card_pos.trans_le (span_lower hB)
  have hb : 0 < b := Nat.succ_pos _
  have hc : #D * (2*b) < p := by
    change 4 * #D < p at hp
    have h := Nat.mul_div_le p (4 * #D)
    dsimp [b]
    nlinarith only [h,hp]
  obtain ⟨u,hu⟩ := dilation D hc
  let f := fun x : ZMod p ↦ (u*x).val / b
  have hf : ∀ x, f x < 4 * #D :=
    fun x ↦ (Nat.div_lt_iff_lt_mul hb).mpr
      ((u*x).val_lt.trans (Nat.lt_mul_div_succ p (by positivity : 0 < 4 * #D)))
  have step : ∀ x ∈ B, ∀ y ∈ B, ∀ v ∈ B, ∀ w ∈ B, f x + f y = f v + f w →
      (u*v).val + (u*w).val ≤ (u*x).val + (u*y).val → x+y = v+w := by
    intro x hx y hy v hv w hw ha hl
    have hd : x+y-(v+w) ∈ D :=
      sub_mem_sub (add_mem_add hx hy) (add_mem_add hv hw)
    apply sub_eq_zero.mp
    apply hu _ hd
    rw [mul_sub, mul_add, mul_add]
    exact interval hb ha hl
  refine ⟨f,hf,?_⟩
  intro x hx y hy v hv w hw ha
  rcases le_total ((u*v).val + (u*w).val) ((u*x).val + (u*y).val) with h|h
  · exact step x hx y hy v hv w hw ha h
  · exact (step v hv w hw x hx y hy ha.symm h).symm

end Lengths.Projection

namespace Lengths

/-- Progressions in either orientation give a progression with positive step. -/
lemma from_chain {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ} (x : ℕ → ℕ)
    (hx : ∀ i, i < k → x i ∈ A) (hd : x 0 ≠ x 1)
    (h : ∀ i, i + 2 < k → x i + x (i+2) = x (i+1) + x (i+1)) : Contains k A := by
  rcases lt_or_gt_of_ne hd with h01|h01
  · refine ⟨x 0, x 1 - x 0, Nat.sub_pos_of_lt h01, ?_⟩
    intro i hi
    have ht := aligned x h i hi
    have hw := Nat.mul_le_mul_left i h01.le
    have he : x 0 + i * (x 1 - x 0) = x i := by
      rw [Nat.mul_sub]
      omega
    exact he.symm ▸ hx i hi
  · refine ⟨x (k-1), x 0 - x 1, Nat.sub_pos_of_lt h01, ?_⟩
    intro i hi
    have hl := aligned x h (k-1) (by omega)
    have ht := aligned x h (k-1-i) (by omega)
    have hu := Nat.mul_le_mul_right (x 0) (show i ≤ k-1 by omega)
    have hv := Nat.mul_le_mul_right (x 1) (show i ≤ k-1 by omega)
    have hw := Nat.mul_le_mul_left i h01.le
    rw [Nat.sub_mul (k-1) i (x 0), Nat.sub_mul (k-1) i (x 1)] at ht
    have he : x (k-1) + i * (x 0 - x 1) = x (k-1-i) := by
      rw [Nat.mul_sub]
      omega
    rw [he]
    exact hx _ (by omega)

/-- A map that reflects sums of two terms cannot introduce progressions. -/
lemma pull_back {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ} (f : ℕ → ℕ)
    (hf : ∀ x ∈ A, ∀ y ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      f x + f y = f v + f w → x+y = v+w)
    (ha : Contains k (A.image f)) : Contains k A := by
  obtain ⟨a,d,hd,hr⟩ := ha
  have he : ∀ i : ℕ, ∃ x : ℕ, i < k → x ∈ A ∧ f x = a + i*d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x,hx,h⟩ := mem_image.mp (hr i hi)
      exact ⟨x, fun _ ↦ ⟨hx,h⟩⟩
    exact ⟨0,fun h ↦ False.elim (hi h)⟩
  choose x hx using he
  apply from_chain hk x (fun i hi ↦ (hx i hi).1)
  · intro he
    have h0 := (hx 0 (by omega)).2
    have h1 := (hx 1 (by omega)).2
    rw [he] at h0
    omega
  · intro i hi
    obtain ⟨h0,e0⟩ := hx i (by omega)
    obtain ⟨h1,e1⟩ := hx (i+1) (by omega)
    obtain ⟨h2,e2⟩ := hx (i+2) hi
    apply hf _ h0 _ h2 _ h1 _ h1
    rw [e0,e1,e2]
    ring

end Lengths
