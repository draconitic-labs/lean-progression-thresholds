module

public import Lengths.Basic

/-!
# Integer sets

The threshold is unchanged if progressions may start below zero.
-/

@[expose] public section

open Finset

namespace Lengths.Integers

def HasAP (k : ℕ) (A : Finset ℤ) : Prop :=
  ∃ a d : ℤ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

def starts (s : ℕ) (A : Finset ℤ) :=
  (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧
     ∀ i ∈ range s, p.1 + (i : ℤ) * (p.2 - p.1) ∈ A

def total (s : ℕ) (A : Finset ℤ) := if s = 1 then #A else #(starts s A)

def liftAt (c : ℤ) (a : ℕ) := c + a
def place (c : ℤ) (A : Finset ℕ) := A.image (liftAt c)

lemma inj (c : ℤ) : Function.Injective (liftAt c) := by
  intro x y h
  unfold liftAt at h
  omega

lemma mem (A : Finset ℕ) (c : ℤ) (x : ℕ) :
    liftAt c x ∈ place c A ↔ x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    exact (inj c he) ▸ hy
  exact mem_image_of_mem (liftAt c)

lemma card (A : Finset ℕ) (c : ℤ) : #(place c A) = #A :=
  card_image_of_injective A (inj c)

lemma all_sets (S : Finset ℤ) : ∃ (c : ℤ) (A : Finset ℕ), place c A = S := by
  let t := S.sup Int.natAbs
  let c : ℤ := -(t : ℤ)
  refine ⟨c,S.image fun x ↦ (x-c).toNat,?_⟩
  have back (x : ℤ) (h : x ∈ S) : liftAt c (x-c).toNat = x := by
    have ht : x.natAbs ≤ t := le_sup (f := Int.natAbs) h
    unfold liftAt
    dsimp [c]
    omega
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    rwa [back y hy]
  intro h
  exact mem_image.mpr ⟨_,mem_image_of_mem (fun y ↦ (y-c).toNat) h,back x h⟩

lemma contains_place (A : Finset ℕ) (c : ℤ) {k : ℕ} (hk : 0 < k) :
    HasAP k (place c A) ↔ Contains k A := by
  constructor
  · rintro ⟨x,d,hd,hr⟩
    have hx := hr 0 hk
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    refine ⟨a,d.toNat,by omega,fun i hi ↦ ?_⟩
    apply (mem A c _).mp
    have he : liftAt c (a + i*d.toNat) = liftAt c a + i*d := by
      simp only [liftAt,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hd.le]
      ring
    rw [he]
    exact hr i hi
  rintro ⟨x,d,hd,hr⟩
  refine ⟨liftAt c x,d,by omega,fun i hi ↦ ?_⟩
  have he : liftAt c x + (i : ℤ)*d = liftAt c (x+i*d) := by
    simp only [liftAt,Nat.cast_add,Nat.cast_mul]
    ring
  rw [he,mem]
  exact hr i hi

private def both (c : ℤ) (p : ℕ × ℕ) := (liftAt c p.1,liftAt c p.2)

private lemma equiv (A : Finset ℕ) (c : ℤ) (s : ℕ) (x y : ℕ) :
    both c (x,y) ∈ starts s (place c A) ↔ (x,y) ∈ pairs s A := by
  have hl : liftAt c x < liftAt c y ↔ x < y := by unfold liftAt; omega
  simp only [both,starts,pairs,mem_filter,mem_product,mem,hl]
  by_cases h : x < y
  · have he (i : ℕ) : liftAt c x + i*(liftAt c y - liftAt c x) =
        liftAt c (x+i*(y-x)) := by
      simp only [liftAt,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h.le]
      ring
    simp only [he,mem]
  · simp [h]

lemma total_place (A : Finset ℕ) (c : ℤ) (s : ℕ) :
    total s (place c A) = count s A := by
  have he : starts s (place c A) = (pairs s A).image (both c) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h).1
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(a,b),(equiv A c s a b).mp h,rfl⟩
    intro h
    obtain ⟨⟨a,b⟩,ha,hb⟩ := mem_image.mp h
    rw [← hb]
    exact (equiv A c s a b).mpr ha
  have hi : Function.Injective (both c) := by
    intro a b h
    exact Prod.ext (inj c (congrArg Prod.fst h)) (inj c (congrArg Prod.snd h))
  rw [total,count,card,he,card_image_of_injective _ hi]

def Suffices (s k n t : ℕ) : Prop :=
  ∀ A : Finset ℤ, #A = n → t ≤ total s A → HasAP k A

lemma same (s n t : ℕ) {k : ℕ} (hk : 0 < k) : Suffices s k n t ↔ Forces s k n t := by
  constructor
  · intro h A ha ht
    apply (contains_place A 0 hk).mp
    apply h
    · rwa [card]
    rwa [total_place]
  intro h S hS ht
  obtain ⟨c,A,rfl⟩ := all_sets S
  rw [total_place] at ht
  rw [card] at hS
  exact (contains_place A c hk).mpr (h A hS ht)

/-- F is the least threshold for all finite subsets of the integers. -/
theorem least (s n : ℕ) {k : ℕ} (hk : 0 < k) :
    IsLeast {t | Suffices s k n t} (F s k n) :=
  ⟨(same s n _ hk).mpr (forces_F s k n),
   fun t ht ↦ F_le_of_forces ((same s n t hk).mp ht)⟩

end Lengths.Integers
