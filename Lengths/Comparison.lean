module

public import Lengths.Amplify
public import Lengths.Translates

/-!
# A lower comparison with a freely chosen exponent

Inflating an extremal set by a sphere gives an interval of length
O_m(n (n/r_k(n))^(1+2/m)) with at least n admissible points. Using
translates then gives a comparison with exponent (1+2/m)(s-2).
-/

@[expose] public section

open Finset

namespace Lengths

private lemma tune {r n m : ℕ} (hr : 0 < r) (hrn : r ≤ n) (hm : 0 < m) :
    ∃ d : ℕ, 0 < d ∧ (m+3) * n ≤ r * d^m ∧
      r * d^m ≤ (2^m * (m+3)) * n := by
  let L := (m+3) * n
  have hn : 0 < n := hr.trans_le hrn
  have hl : 0 < L := by unfold L; positivity
  have ex : ∃ d : ℕ, L ≤ r * d^m := by
    refine ⟨L,?_⟩
    have hu : L ≤ L^m := by simpa using Nat.pow_le_pow_right hl hm
    exact hu.trans (by simpa using Nat.mul_le_mul_right (L^m) hr)
  let d := Nat.find ex
  have hd : L ≤ r * d^m := Nat.find_spec ex
  have hpos : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_pow hm.ne',mul_zero] at hd
    omega
  refine ⟨d,hpos,hd,?_⟩
  by_cases h : d = 1
  · rw [h,one_pow,mul_one]
    apply hrn.trans
    simpa using Nat.mul_le_mul_right n (show 0 < 2^m * (m+3) by positivity)
  have hmin : ¬ L ≤ r * (d-1)^m := Nat.find_min ex (by omega : d-1 < d)
  calc
    _ ≤ r * (2*(d-1))^m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : d ≤ 2*(d-1)) _)
    _ = 2^m * (r * (d-1)^m) := by rw [mul_pow]; ring
    _ ≤ 2^m * L := Nat.mul_le_mul_left _ (lt_of_not_ge hmin).le
    _ = _ := by unfold L; ring

def inflateCost (m : ℕ) := (2*2^(m+2))^m * (2^m * (m+3))^(m+2)

private lemma stretch {r n m d : ℕ} (h : r * d^m ≤ 2^m * (m+3) * n) :
    (2*n*(2*d)^(m+2))^m * r^(m+2) ≤ inflateCost m * n^m * n^(m+2) := by
  calc
    _ = (2*2^(m+2))^m * n^m * (r * d^m)^(m+2) := by
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ (2*2^(m+2))^m * n^m * (2^m * (m+3) * n)^(m+2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by unfold inflateCost; rw [mul_pow (2^m * (m+3)) n]; ring

theorem inflate {m k n : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (hn : 0 < n) :
    ∃ M : ℕ, 0 < M ∧ M^m * (extremal k n)^(m+2) ≤ inflateCost m * n^m * n^(m+2) ∧
      ∃ A ⊆ range M, ¬Contains k A ∧ n ≤ #A := by
  obtain ⟨d,hd,hlo,hhi⟩ := tune (extremal_pos (by omega : 2 ≤ k) hn)
    (extremal_le (by omega) n) hm
  obtain ⟨A,hA,hf,ha⟩ := amplify (m := m) (n := n) hk hd
  refine ⟨2*n*(2*d)^(m+2),by positivity,stretch hhi,A,hA,hf,?_⟩
  exact Nat.le_of_mul_le_mul_left (hlo.trans ha) (by omega)

def layerCost (s : ℕ) := (2*s)^s * (s+1)^s

private lemma sample {s k M n : ℕ} (hs : 2 ≤ s) (hk : s < k) (hn : s ≤ n)
    (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ range M) (hf : ¬Contains k A)
    (ha : n ≤ #A) :
    n^s < layerCost s * M^(s-2) * F s k n := by
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq ((Nat.div_le_self n s).trans ha)
  have hsn : s * #S ≤ n := by rw [hc]; exact Nat.mul_div_le n s
  have hbig : n ≤ 2*s*#S := by
    have hs' : 0 < s := by omega
    have h1 : 1 ≤ n/s := (Nat.le_div_iff_mul_le hs').mpr (by simpa)
    have h2 := Nat.mul_le_mul_left s (show n/s+1 ≤ 2*(n/s) by omega)
    rw [hc]
    exact (Nat.lt_mul_div_succ n hs').le.trans (h2.trans_eq (by ring))
  have h := translates hs hk hM (hS.trans hA) (sub_free hS hf) hsn
  calc
    _ ≤ (2*s*#S)^s := Nat.pow_le_pow_left hbig _
    _ = (2*s)^s * #S^s := mul_pow _ _ _
    _ < (2*s)^s * ((s+1)^s * M^(s-2) * F s k n) :=
      Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by unfold layerCost; ring

def lowerCost (m s : ℕ) := layerCost s ^ m * inflateCost m ^ (s-2)

/-- The density exponent m+2 on the left is divided by m on taking
m-th roots. Every integer m ≥ 1 is admissible, uniformly in k. -/
theorem lower_comparison {s k m n : ℕ} (hm : 0 < m) (hs : 2 ≤ s) (hk : s < k)
    (hn : s ≤ n) :
    n^(2*m) * (extremal k n)^((m+2)*(s-2)) <
      lowerCost m s * n^((m+2)*(s-2)) * (F s k n)^m := by
  have hn' : 0 < n := by omega
  have hr := extremal_pos (by omega : 2 ≤ k) hn'
  obtain ⟨M,hM,hbound,A,hA,hf,ha⟩ := inflate hm (by omega : 3 ≤ k) hn'
  have h := sample hs hk hn hM hA hf ha
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ n^(m*(s-2)) by exact Nat.zero_le _)
  calc
    _ = (n^s)^m * ((extremal k n)^(m+2))^(s-2) := by
      rw [← mul_assoc,← pow_add,← pow_mul,← pow_mul]
      have he : m*(s-2) + 2*m = s*m := by
        have := congrArg (m * ·) (Nat.sub_add_cancel hs)
        rw [Nat.mul_add] at this
        rw [mul_comm 2 m,this,mul_comm]
      rw [he]
    _ < (layerCost s * M^(s-2) * F s k n)^m * ((extremal k n)^(m+2))^(s-2) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h hm.ne') (by positivity)
    _ = layerCost s ^ m * (M^m * (extremal k n)^(m+2))^(s-2) * (F s k n)^m := by
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ layerCost s ^ m * (inflateCost m * n^m * n^(m+2))^(s-2) * (F s k n)^m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound _))
    _ = _ := by
      unfold lowerCost
      simp only [mul_pow, ← pow_mul]
      ring

end Lengths
