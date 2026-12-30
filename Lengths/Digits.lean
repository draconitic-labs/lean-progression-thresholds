module

public import Lengths.Basic

/-!
# Progressions in layers of spheres

The low digit is the layer number. Every other digit is a coordinate of a
vector on the sphere assigned to that layer. No carries occur in sums of
two points, so a long progression would have to remain in one sphere.
-/

@[expose] public section

open Finset

namespace Lengths

lemma aligned {k : ℕ} (u : ℕ → ℕ)
    (h : ∀ i, i + 2 < k → u i + u (i+2) = u (i+1) + u (i+1)) :
    ∀ i, i < k → u i + i * u 0 = u 0 + i * u 1 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => simp
    | 1 => simp [add_comm]
    | i+2 =>
      have h0 := ih i (by omega) (by omega)
      have h1 := ih (i+1) (by omega) (by omega)
      have h2 := h i hi
      simp only [Nat.add_mul, one_mul, two_mul] at h1 ⊢
      omega

namespace Layers
abbrev Vec (m : ℕ) := Fin m → ℕ
variable {m : ℕ}

/-- The first coordinate is the least significant digit. -/
def code (b : ℕ) : {m : ℕ} → Vec m → ℕ
  | 0, _ => 0
  | n+1, x => x 0 + b * code b (m := n) (fun i ↦ x i.succ)

lemma code_lin (b j : ℕ) (x y : Vec m) :
    code b (fun i ↦ x i + j * y i) = code b x + j * code b y := by
  induction m with
  | zero => simp [code]
  | succ n ih =>
    simp only [code]
    rw [ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)]
    ring

lemma code_add (b : ℕ) (x y : Vec m) :
    code b (fun i ↦ x i + y i) = code b x + code b y := by
  simpa using code_lin b 1 x y

lemma split {b a c u v : ℕ} (ha : a < b) (hc : c < b)
    (h : a + b * u = c + b * v) : a = c ∧ u = v := by
  have he := congrArg (· % b) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at he
  subst c
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel h)⟩

lemma code_inj (b : ℕ) {x y : Vec m}
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b) (he : code b x = code b y) :
    x = y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [code, code] at he
    obtain ⟨h0, h1⟩ := split (hx 0) (hy 0) he
    have h := ih (x := fun i ↦ x i.succ) (y := fun i ↦ y i.succ)
      (fun i ↦ hx _) (fun i ↦ hy _) h1
    funext i
    refine Fin.cases h0 (fun j ↦ congrFun h j) i

def box (m e : ℕ) : Finset (Vec m) :=
  Fintype.piFinset (fun _ : Fin m ↦ range e)

@[simp] lemma box_mem {e : ℕ} {x : Vec m} : x ∈ box m e ↔ ∀ i, x i < e := by
  simp [box, Fintype.mem_piFinset]

@[simp] lemma card_box (m e : ℕ) : #(box m e) = e ^ m := by
  simp [box]

def size (x : Vec m) := ∑ i, (x i)^2

lemma sphere {x y z : Vec m} (h0 : size x = size y) (h1 : size z = size y)
    (hc : ∀ i, x i + z i = y i + y i) : x = y := by
  have strict : ∀ a b c : ℕ, a + c = b + b → a ≠ b → b^2 + b^2 < a^2 + c^2 := by
    intro a b c he hn
    have he' : (a : ℤ) + c = b + b := by exact_mod_cast he
    have hne : (a : ℤ) - c ≠ 0 := by omega
    have hsq : ((a : ℤ) + c)^2 = ((b : ℤ) + b)^2 := by rw [he']
    have h : (b : ℤ)^2 + b^2 < (a : ℤ)^2 + c^2 := by
      nlinarith only [hsq, sq_pos_of_ne_zero hne]
    exact_mod_cast h
  have aux : ∀ a b c : ℕ, a + c = b + b → b^2 + b^2 ≤ a^2 + c^2 := by
    intro a b c he
    by_cases h : a = b
    · have h' : c = b := by omega
      simp [h,h']
    exact (strict _ _ _ he h).le
  by_contra h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have strong := strict _ _ _ (hc i) hi
  have hl : (∑ i, ((y i)^2 + (y i)^2)) < ∑ i, ((x i)^2 + (z i)^2) :=
    sum_lt_sum (fun j _ ↦ aux _ _ _ (hc j)) ⟨i, mem_univ i, strong⟩
  rw [sum_add_distrib, sum_add_distrib] at hl
  change size y + size y < size x + size z at hl
  omega

def tag (b : ℕ) (p : ℕ × Vec m) := p.1 + b * code b p.2

def shell (m s e b : ℕ) (L : ℕ → ℕ) : Finset ℕ :=
  (((range s) ×ˢ box m e).filter (fun p ↦ size p.2 = L p.1)).image (tag b)

lemma shell_bound (m s e b : ℕ) (L : ℕ → ℕ) : #(shell m s e b L) ≤ s * e^m := by
  unfold shell
  exact card_image_le.trans ((card_filter_le _ _).trans_eq (by simp))

lemma in_shell {s e b : ℕ} {L : ℕ → ℕ} {a : ℕ} :
    a ∈ shell m s e b L ↔ ∃ j : ℕ, ∃ x : Vec m, j < s ∧ (∀ i, x i < e) ∧
      size x = L j ∧ tag b (j,x) = a := by
  simp [shell, and_assoc]

lemma shell_free {k s e b : ℕ} (hk : s < k) (hk3 : 3 ≤ k) (hb : 2*s ≤ b)
    (he : 2*e ≤ b) (L : ℕ → ℕ) : ¬Contains k (shell m s e b L) := by
  rintro ⟨a,d,hd,hr⟩
  have hex : ∀ t : ℕ, ∃ j : ℕ, ∃ x : Vec m, t < k →
      j < s ∧ (∀ i, x i < e) ∧ size x = L j ∧ tag b (j,x) = a + t*d := by
    intro t
    by_cases ht : t < k
    · obtain ⟨j,x,h⟩ := in_shell.mp (hr t ht)
      exact ⟨j,x, fun _ ↦ h⟩
    exact ⟨0, fun _ ↦ 0, fun h ↦ False.elim (ht h)⟩
  choose j x hx using hex
  have rel : ∀ t, t + 2 < k → j t + j (t+2) = j (t+1) + j (t+1) ∧
      ∀ i, x t i + x (t+2) i = x (t+1) i + x (t+1) i := by
    intro t ht
    obtain ⟨hj0,hx0,_,h0⟩ := hx t (by omega)
    obtain ⟨hj1,hx1,_,h1⟩ := hx (t+1) (by omega)
    obtain ⟨hj2,hx2,_,h2⟩ := hx (t+2) ht
    have hsum : j t + j (t+2) + b * (code b (x t) + code b (x (t+2))) =
        j (t+1) + j (t+1) + b * (code b (x (t+1)) + code b (x (t+1))) := by
      dsimp [tag] at h0 h1 h2
      nlinarith only [h0,h1,h2]
    obtain ⟨hj,hu⟩ := split (by omega) (by omega) hsum
    rw [← code_add, ← code_add] at hu
    have hv := code_inj b
      (fun i ↦ show x t i + x (t+2) i < b by have := hx0 i; have := hx2 i; omega)
      (fun i ↦ show x (t+1) i + x (t+1) i < b by have := hx1 i; omega) hu
    exact ⟨hj, fun i ↦ congrFun hv i⟩
  obtain ⟨hj0,_,hl0,h0⟩ := hx 0 (by omega)
  obtain ⟨_,_,hl1,h1⟩ := hx 1 (by omega)
  obtain ⟨_,_,hl2,_⟩ := hx 2 (by omega)
  have hj := aligned j (fun t ht ↦ (rel t ht).1) (k-1) (by omega)
  have hj' := (hx (k-1) (by omega)).1
  have h01 : j 0 = j 1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hi|hi
    · have := Nat.mul_le_mul_left (k-1) (show j 0 + 1 ≤ j 1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · have := Nat.mul_le_mul_left (k-1) (show j 1 + 1 ≤ j 0 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  obtain ⟨h02,hc⟩ := rel 0 (by omega)
  have h21 : j 2 = j 1 := by
    change j 0 + j 2 = j 1 + j 1 at h02
    omega
  rw [h01] at hl0 h0
  rw [h21] at hl2
  have hxy := sphere (hl0.trans hl1.symm) (hl2.trans hl1.symm) hc
  rw [hxy] at h0
  omega

end Layers
end Lengths
