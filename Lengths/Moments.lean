module

public import Lengths.Digits

/-!
# A uniform finite lower bound

Color each pair (x,y) of digit vectors by three integers. Within a color
class the squared length of x+j y is fixed for every j at once. Only three
colors' worth of data are lost, regardless of the length of the progression.
-/

@[expose] public section

open Finset

namespace Lengths.Layers
variable {m d : ℕ}

def coeff (p : Vec m × Vec m) : ℕ × ℕ × ℕ :=
  (size p.1, ∑ i, p.1 i * p.2 i, size p.2)

def evalAt (c : ℕ × ℕ × ℕ) (j : ℕ) := c.1 + 2*j*c.2.1 + j^2*c.2.2

lemma quadratic (p : Vec m × Vec m) (j : ℕ) :
    size (fun i ↦ p.1 i + j*p.2 i) = evalAt (coeff p) j := by
  simp only [evalAt, coeff, size, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def choices (m d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let R := range (m * (d-1)^2 + 1)
  R ×ˢ R ×ˢ R

lemma choices_mem (p : Vec m × Vec m) (hp : p ∈ box m d ×ˢ box m d) :
    coeff p ∈ choices m d := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have bd : ∀ x ∈ box m d, ∀ y ∈ box m d, ∑ i, x i * y i ≤ m * (d-1)^2 := by
    intro x hx y hy
    calc
      _ ≤ ∑ _i : Fin m, (d-1)^2 := by
        apply sum_le_sum
        intro i _
        rw [pow_two]
        exact Nat.mul_le_mul (by have := box_mem.mp hx i; omega) (by have := box_mem.mp hy i; omega)
      _ = _ := by simp
  unfold choices
  simp only [mem_product, coeff, mem_range, Nat.lt_succ_iff, size]
  exact ⟨by simpa only [← pow_two] using bd p.1 hx p.1 hx,
    bd p.1 hx p.2 hy, by simpa only [← pow_two] using bd p.2 hy p.2 hy⟩

def keys (b : ℕ) (p : Vec m × Vec m) : ℕ × ℕ :=
  (b * code b p.1, b * code b p.1 + (1 + b * code b p.2))

lemma keys_inj {b : ℕ} (hb : d ≤ b) (hd : 0 < d) :
    Set.InjOn (keys (m := m) b) ↑(box m d ×ˢ box m d) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  simp only [mem_coe, mem_product, box_mem] at hxy huv
  have hp : 0 < b := hd.trans_le hb
  simp only [keys, Prod.mk.injEq] at he
  have h0 := Nat.eq_of_mul_eq_mul_left hp he.1
  have h1 : b * code b y = b * code b v := by omega
  exact Prod.ext (code_inj b (fun i ↦ (hxy.1 i).trans_le hb)
    (fun i ↦ (huv.1 i).trans_le hb) h0)
    (code_inj b (fun i ↦ (hxy.2 i).trans_le hb)
      (fun i ↦ (huv.2 i).trans_le hb) (Nat.eq_of_mul_eq_mul_left hp h1))

lemma keys_mem {s b : ℕ} (hs : 2 ≤ s) (p : Vec m × Vec m)
    (hp : p ∈ box m d ×ˢ box m d) :
    keys b p ∈ pairs s (shell m s (s*d) b (evalAt (coeff p))) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hr : ∀ j, j < s → b*code b p.1 + j*(1+b*code b p.2) ∈
      shell m s (s*d) b (evalAt (coeff p)) := by
    intro j hj
    refine in_shell.mpr ⟨j,fun i ↦ p.1 i + j*p.2 i, hj, ?_, quadratic p j, ?_⟩
    · intro i
      calc
        _ < d + j*d := Nat.add_lt_add_of_lt_of_le (box_mem.mp hx i)
          (Nat.mul_le_mul_left _ (box_mem.mp hy i).le)
        _ = (j+1)*d := by ring
        _ ≤ s*d := Nat.mul_le_mul_right _ hj
    · simp only [tag, code_lin]
      ring
  unfold keys
  apply mem_pairs.mpr
  refine ⟨by simpa using hr 0 (by omega), by simpa using hr 1 (by omega), by omega, ?_⟩
  intro i hi
  rw [Nat.add_sub_cancel_left]
  exact hr i hi

/-- A progression-free set of size at most s(sd)^m containing at least one
s-term progression for each pair of vectors in the given color class. -/
theorem color_bound {s k n : ℕ} (hs : 2 ≤ s) (hk : s < k) (hd : 0 < d)
    (hn : s * (s*d)^m ≤ n) (c : ℕ × ℕ × ℕ) :
    #{p ∈ box m d ×ˢ box m d | coeff p = c} < F s k n := by
  let b := 2 * (s*d)
  have hb : 2*s ≤ b := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left s hd)
  have hb' : d ≤ b := by
    have : d ≤ s*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ s by omega)
    unfold b
    omega
  let A := shell m s (s*d) b (evalAt c)
  have hf : ¬Contains k A := shell_free hk (by omega) hb le_rfl (evalAt c)
  apply lt_of_le_of_lt _ (count_lt_F s (by omega) hf ((shell_bound ..).trans hn))
  rw [count, ite_eq_right (show s ≠ 1 by omega)]
  apply card_le_card_of_injOn (keys b)
  · intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    unfold A
    rw [← he]
    exact keys_mem hs p h
  · exact (keys_inj hb' hd).mono (fun _ h ↦ (mem_filter.mp h).1)

end Lengths.Layers

namespace Lengths
open Layers

/-- A finite estimate, uniform even when the short length s varies with n. -/
theorem moments {m d s k n : ℕ} (hs : 2 ≤ s) (hk : s < k) (hd : 0 < d)
    (hn : s * (s*d)^m ≤ n) :
    d^(2*m) < (m * (d-1)^2 + 1)^3 * F s k n := by
  by_contra! h
  have h1 : (choices m d).Nonempty := ⟨(0,0,0), by simp [choices]⟩
  have h2 : #(choices m d) * F s k n ≤ #(box m d ×ˢ box m d) := by
    simp only [choices, card_product, card_range, card_box]
    convert h using 1
    · ring
    · rw [two_mul, pow_add]
  obtain ⟨c, _, hc⟩ :=
    exists_le_card_fiber_of_mul_le_card_of_maps_to choices_mem h1 h2
  exact (color_bound hs hk hd hn c).not_ge hc

end Lengths
