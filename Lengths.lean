module

public import Lengths.Integers
public import Lengths.Scale
public import Lengths.Comparison
public import LeanPool.DensityHalesJewett.Solution

/-!
# Forcing long progressions from shorter ones

The threshold is subquadratic for every fixed target length. Its
logarithmic exponent nevertheless tends to two, even for certain
variable lengths.
-/

@[expose] public section

open Finset Filter Asymptotics
open scoped Topology

namespace Lengths

/-- Finite form of the upper estimate with an explicit transfer constant. -/
theorem forcing_bound {n s k H : ℕ} (hn : 0 < n) (hs : 3 ≤ s) (hk : 3 ≤ k)
    (h : ∀ Y ⊆ range n, n ≤ loss H * #Y → Contains k Y) :
    H * F s k n ≤ n^2 + H := by
  obtain ⟨A,hA,hf,hc⟩ := witness (F_pos s n hk)
  have hnA : 0 < #A := by omega
  have he : H * count s A < n^2 := by
    by_contra! he
    rw [← hA] at he
    obtain ⟨Y,hy,hno,hd⟩ := transfer hs (by omega : 2 ≤ k) (card_pos.mp hnA) hf he
    rw [hA] at hy hd
    exact hno (h Y hy hd)
  have := Nat.mul_le_mul_left H hc
  rw [mul_add, mul_one] at this
  omega

lemma dense_interval {k H : ℕ} (hk : 3 ≤ k) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ Y ⊆ range n, n ≤ loss H * #Y → Contains k Y := by
  have hl : 0 < loss H := by unfold loss; positivity
  have hpos : (0 : ℝ) < loss H := by exact_mod_cast hl
  filter_upwards [Combinatorics.ArithmeticProgression.exists_of_density_nat_atTop k hk
    (1 / (loss H : ℝ)) (by positivity)] with n hn
  intro Y hy hd
  have hd' : (1 / (loss H : ℝ)) * n ≤ #Y := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos, mul_comm]
    exact_mod_cast hd
  obtain ⟨a,d,hd,ha⟩ := hn Y hy hd'
  exact ⟨a,d,Nat.pos_of_ne_zero hd, fun i hi ↦ ha ⟨i,hi⟩⟩

/-- The small-o estimate is uniform in the short length. -/
theorem subquadratic {k : ℕ} (hk : 3 ≤ k) (s : ℕ → ℕ)
    (hs : ∀ᶠ n in atTop, 3 ≤ s n) :
    (fun n : ℕ ↦ (F (s n) k n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)^2) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨H,hH⟩ := exists_nat_gt (2 / c)
  have hp : (0 : ℝ) < H := lt_trans (by positivity) hH
  have hp' : 0 < H := by exact_mod_cast hp
  have hcoeff := (div_lt_iff₀ hc).mp hH
  filter_upwards [dense_interval hk hp', hs, eventually_ge_atTop H] with n hden hsn hn
  have hn' := hp'.trans_le hn
  have htwo : H ≤ n^2 := hn.trans (by
    simpa using Nat.pow_le_pow_right hn' (show 1 ≤ 2 by decide))
  have hbound : (H : ℝ) * F (s n) k n ≤ (n : ℝ)^2 + H :=
    by exact_mod_cast forcing_bound hn' hsn hk hden
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (n : ℝ)^2 + H := hbound
    _ ≤ 2 * (n : ℝ)^2 := by linarith [show (H : ℝ) ≤ (n : ℝ)^2 by exact_mod_cast htwo]
    _ ≤ (H : ℝ) * c * (n : ℝ)^2 := mul_le_mul_of_nonneg_right hcoeff.le (sq_nonneg _)
    _ = _ := mul_assoc _ _ _

theorem all_lengths {s k : ℕ} (hs : 3 ≤ s) (hk : s < k) :
    ((fun n : ℕ ↦ (F s k n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)^2)) ∧
      Tendsto (fun n : ℕ ↦ Real.log (F s k n) / Real.log n) atTop (𝓝 2) :=
  ⟨subquadratic (by omega) (fun _ ↦ s) (Eventually.of_forall fun _ ↦ hs),
    fixed_log (by omega) hk⟩

/-- The two questions from Erdős Problem 179, in the order asked. -/
theorem erdos_179 :
    ((fun n : ℕ ↦ (F 3 4 n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)^2)) ∧
    ∀ k : ℕ, 3 < k → Tendsto (fun n : ℕ ↦ Real.log (F 3 k n) / Real.log n)
      atTop (𝓝 2) :=
  ⟨(all_lengths (s := 3) (k := 4) le_rfl (by decide)).1, fun _ hk ↦
    (all_lengths le_rfl hk).2⟩

/-- If two terms are the target, no singletons are needed as a hypothesis. -/
theorem F_single_pair {n : ℕ} (hn : 2 ≤ n) : F 1 2 n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply F_le_of_forces
  intro A hA _
  have hp : 0 < #(pairs 2 A) := by
    have := count_two A
    simp only [count, show (2 : ℕ) ≠ 1 by decide, ite_false] at this
    rw [this,hA]
    exact Nat.choose_pos hn
  obtain ⟨⟨a,b⟩,h⟩ := card_pos.mp hp
  obtain ⟨_,_,hab,hr⟩ := mem_pairs.mp h
  exact ⟨a,b-a,Nat.sub_pos_of_lt hab,hr⟩

/-- No pair exists for sizes zero and one. -/
theorem F_small_pair {n : ℕ} (hn : n < 2) : F 1 2 n = n+1 := by
  have hf : ¬ Contains 2 (range n) := by
    rintro ⟨a,d,hd,h⟩
    have := mem_range.mp (h 1 (by decide))
    omega
  apply le_antisymm
  · apply F_le_of_forces
    intro A hA hc
    simp [count,hA] at hc
  apply Nat.succ_le_iff.mpr
  by_contra! h
  exact hf (forces_F 1 2 n (range n) (card_range n) (by rw [count,ite_eq_left rfl,card_range]; exact h))

end Lengths
