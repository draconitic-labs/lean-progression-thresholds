module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Lengths.Moments

/-!
# Varying lengths

The finite moment bound gives an estimate without rounding terms. In
particular the logarithmic exponent remains two for a short length that
grows more slowly than every positive power of the set size.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Lengths

private lemma digit_choice {s n : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ n ≤ s * (2*s*d)^(m+3) ∧
      (d = 1 ∨ s * (s*d)^(m+3) ≤ n) := by
  have h : ∃ r : ℕ, n < s * (s*(r+1))^(m+3) := by
    refine ⟨n, ?_⟩
    have h1 : 1 ≤ s := by omega
    have h2 : n+1 ≤ s*(n+1) := by simpa using Nat.mul_le_mul_right (n+1) h1
    calc
      _ < n+1 := by omega
      _ ≤ s*(n+1) := h2
      _ ≤ (s*(n+1))^(m+3) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < s*(n+1)) (show 1 ≤ m+3 by omega)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right ((s*(n+1))^(m+3)) h1
  let r := Nat.find h
  have hhi : n < s * (s*(r+1))^(m+3) := Nat.find_spec h
  by_cases hzero : r = 0
  · refine ⟨1, by decide, hhi.le.trans ?_, Or.inl rfl⟩
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [hzero]
    simp
    omega
  refine ⟨r, Nat.pos_of_ne_zero hzero, hhi.le.trans ?_, Or.inr ?_⟩
  · apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    nlinarith [Nat.mul_le_mul_left s (show 1 ≤ r by omega)]
  · have hmin : ¬ n < s * (s*((r-1)+1))^(m+3) :=
      Nat.find_min h (show r-1 < r by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at hmin
    exact le_of_not_gt hmin

private lemma moment_power {m d s k n : ℕ} (hs : 2 ≤ s) (hk : s < k)
    (hd : 0 < d) (h : d = 1 ∨ s * (s*d)^(m+3) ≤ n) :
    d^(2*m) ≤ (m+4)^3 * F s k n := by
  rcases h with rfl|hn
  · rw [one_pow]
    have hp := F_pos s n (show 3 ≤ k by omega)
    exact Nat.succ_le_of_lt (by positivity)
  have ho := moments hs hk hd hn
  have hc : (m+3)*(d-1)^2 + 1 ≤ (m+4)*d^2 := by
    have h1 : (m+3)*(d-1)^2 ≤ (m+3)*d^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le d 1) 2)
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^6 by positivity)
  calc
    d^(2*m) * d^6 = d^(2*(m+3)) := by rw [← pow_add]; ring
    _ ≤ _ := ho.le
    _ ≤ ((m+4)*d^2)^3 * F s k n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = _ := by ring

def coefficient (m : ℕ) := (2^(m+3))^(2*m) * ((m+4)^3)^(m+3)

/-- An integer bound with a constant depending only on the dimension parameter. -/
theorem power_bound {s k : ℕ} (hs : 2 ≤ s) (hk : s < k) (n m : ℕ) :
    n^(2*m) ≤ coefficient m * s^(2*m*(m+4)) * (F s k n)^(m+3) := by
  obtain ⟨d,hd,hn,ht⟩ := digit_choice (n := n) hs m
  have h := moment_power hs hk hd ht
  calc
    _ ≤ (s * (2*s*d)^(m+3))^(2*m) := Nat.pow_le_pow_left hn _
    _ = (2^(m+3))^(2*m) * s^(2*m*(m+4)) * (d^(2*m))^(m+3) := by
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ (2^(m+3))^(2*m) * s^(2*m*(m+4)) * ((m+4)^3 * F s k n)^(m+3) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow]; unfold coefficient; ring

lemma F_le_square {n s k : ℕ} (hn : 0 < n) (hs : 2 ≤ s) : F s k n ≤ n^2 := by
  apply F_le_of_forces
  intro A hA hc
  have hlt : pairs s A ⊂ A ×ˢ A := by
    refine ⟨filter_subset _ _, ?_⟩
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
    have := (mem_pairs.mp (h (mem_product.mpr ⟨hx,hx⟩))).2.2.1
    omega
  have ht := card_lt_card hlt
  rw [count, ite_eq_right (by omega)] at hc
  rw [card_product, hA, ← pow_two] at ht
  omega

private lemma log_bound {n s k : ℕ} (hn : 0 < n) (hs : 2 ≤ s) (hk : s < k) (m : ℕ) :
    2 * (m : ℝ) * Real.log n ≤ Real.log (coefficient m) +
      2 * m * (m+4) * Real.log s + (m+3) * Real.log (F s k n) := by
  have hs' : 0 < s := by omega
  have hf := F_pos s n (show 3 ≤ k by omega)
  have hc : 0 < coefficient m := by unfold coefficient; positivity
  have hl : (n : ℝ)^(2*m) ≤ (coefficient m : ℝ) * (s : ℝ)^(2*m*(m+4)) *
      (F s k n : ℝ)^(m+3) := by exact_mod_cast power_bound hs hk n m
  have h := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
  push_cast at h
  exact h

theorem log_limit {s k : ℕ → ℕ} (hs : ∀ᶠ n in atTop, 2 ≤ s n ∧ s n < k n)
    (hsmall : Tendsto (fun n ↦ Real.log (s n) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (F (s n) (k n) n) / Real.log n) atTop (𝓝 2) := by
  have ht : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_order.2 ⟨fun b hb ↦ ?_,fun b hb ↦ ?_⟩
  · obtain ⟨m,hm⟩ := exists_nat_gt (3*b/(2-b))
    have hm' := (div_lt_iff₀ (by linarith : 0 < 2-b)).mp hm
    have he : 0 < 2 * (m : ℝ) - b * (m+3) := by nlinarith
    have hlim : Tendsto (fun n : ℕ ↦ Real.log (coefficient m) / Real.log n +
        (2 * (m : ℝ) * (m+4)) * (Real.log (s n) / Real.log n)) atTop (𝓝 0) := by
      simpa using (ht.const_div_atTop (Real.log (coefficient m))).add
        (hsmall.const_mul (2 * (m : ℝ) * (m+4)))
    filter_upwards [hs, hlim.eventually (gt_mem_nhds he), eventually_ge_atTop 2]
      with n hsn herror hn
    have hpos := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
    rw [← mul_div_assoc, ← add_div] at herror
    have h1 := (div_lt_iff₀ hpos).mp herror
    have h2 := log_bound (by omega : 0 < n) hsn.1 hsn.2 m
    apply (lt_div_iff₀ hpos).mpr
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m : ℝ) + 3 by positivity)
    nlinarith only [h1,h2]
  · filter_upwards [hs,eventually_ge_atTop 2] with n hsn hn
    have hpos := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
    have hf := F_pos (s n) n (show 3 ≤ k n by omega)
    have hl : (F (s n) (k n) n : ℝ) ≤ (n : ℝ)^2 :=
      by exact_mod_cast F_le_square (k := k n) (by omega : 0 < n) hsn.1
    have hlog := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact lt_of_le_of_lt ((div_le_iff₀ hpos).mpr hlog) hb

theorem fixed_log {s k : ℕ} (hs : 2 ≤ s) (hk : s < k) :
    Tendsto (fun n : ℕ ↦ Real.log (F s k n) / Real.log n) atTop (𝓝 2) := by
  apply log_limit (s := fun _ ↦ s) (k := fun _ ↦ k) (Eventually.of_forall fun _ ↦ ⟨hs,hk⟩)
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (Real.log s)

end Lengths
