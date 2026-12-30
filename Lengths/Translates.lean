module

public import Lengths.Stack
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting by translates

Fix s layers of a k-free set in an interval of length M, with s < k.
For M² choices of a line and any point from each layer, there is a
vector of translations that places the points on the line.
-/

@[expose] public section

open Finset

namespace Lengths
namespace Shifts

abbrev Input (s : ℕ) := (ℕ × ℕ) × (Fin s → ℕ)
variable {k M n s : ℕ} {S : Finset ℕ}

def domain (M s : ℕ) (S : Finset ℕ) : Finset (Input s) :=
  (range M ×ˢ range M) ×ˢ Fintype.piFinset (fun _ : Fin s ↦ S)

def move (M : ℕ) (p : Input s) (j : Fin s) :=
  M + p.1.1 + j.val * p.1.2 - p.2 j

def key (M : ℕ) (p : Input s) : ℕ × ℕ :=
  (2*s*(M+p.1.1), 2*s*(M+p.1.1) + (1 + 2*s*p.1.2))

def translate (S : Finset ℕ) (u : Fin s → ℕ) (j : ℕ) :=
  S.image fun z ↦ (if h : j < s then u ⟨j,h⟩ else 0) + z

lemma info (p : Input s) (hp : p ∈ domain M s S) :
    p.1.1 < M ∧ p.1.2 < M ∧ ∀ j, p.2 j ∈ S := by
  simpa only [domain,mem_product,mem_range,Fintype.mem_piFinset,and_assoc] using hp

lemma permitted (p : Input s) (hp : p ∈ domain M s S) :
    move M p ∈ Layers.box s ((s+1)*M) := by
  obtain ⟨hx,hy,_⟩ := info p hp
  apply Layers.box_mem.mpr
  intro j
  have h := Nat.mul_le_mul_right M j.isLt
  have h2 := Nat.mul_le_mul_left j.val hy.le
  rw [Nat.succ_mul] at h
  unfold move
  rw [Nat.succ_mul]
  omega

lemma inj {u : Fin s → ℕ} (hs : 2 ≤ s) (hS : S ⊆ range M) :
    Set.InjOn (key (s := s) M) ↑((domain M s S).filter fun p ↦ move M p = u) := by
  rintro ⟨⟨x,y⟩,z⟩ hp ⟨⟨x',y'⟩,z'⟩ hq he
  obtain ⟨hp,ep⟩ := mem_filter.mp hp
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  simp only [key,Prod.mk.injEq] at he
  have hpos : 0 < 2*s := by omega
  have e1 : x = x' := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hpos he.1)
  subst x'
  have e2 : y = y' := Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel
    (Nat.add_left_cancel he.2))
  subst y'
  have hz : z = z' := by
    funext j
    have h1 : z j < M := mem_range.mp (hS ((info _ hp).2.2 j))
    have h2 : z' j < M := mem_range.mp (hS ((info _ hq).2.2 j))
    have h := congrFun (ep.trans eq.symm) j
    dsimp [move] at h
    omega
  rw [hz]

lemma hits (hs : 2 ≤ s) (hS : S ⊆ range M) (p : Input s) (hp : p ∈ domain M s S) :
    key M p ∈ pairs s (stack (range s) s (translate S (move M p))) := by
  have hr : ∀ j, j < s → 2*s*(M+p.1.1) + j*(1 + 2*s*p.1.2) ∈
      stack (range s) s (translate S (move M p)) := by
    intro j hj
    let i : Fin s := ⟨j,hj⟩
    have hz := (info p hp).2.2 i
    refine mem_stack.mpr ⟨j,mem_range.mpr hj,M+p.1.1+j*p.1.2,?_,by ring⟩
    refine mem_image.mpr ⟨p.2 i,hz,?_⟩
    rw [dite_eq_left hj]
    exact Nat.sub_add_cancel (by have := mem_range.mp (hS hz); omega :
      p.2 i ≤ M+p.1.1+j*p.1.2)
  unfold key
  apply mem_pairs.mpr
  refine ⟨by simpa using hr 0 (by omega),by simpa using hr 1 (by omega),by omega,?_⟩
  intro j hj
  rw [Nat.add_sub_cancel_left]
  exact hr j hj

lemma fiber (hs : 2 ≤ s) (hk : s < k) (hS : S ⊆ range M) (hf : ¬ Contains k S)
    (hn : s * #S ≤ n) (u : Fin s → ℕ) :
    #{p ∈ domain M s S | move M p = u} < F s k n := by
  have hk3 : 3 ≤ k := by omega
  let A := stack (range s) s (translate S u)
  have ha : ¬ Contains k A := stack_free hk3 Subset.rfl (range_free hk)
    (fun _ _ ↦ shift_free (by omega) hf _)
  have hc : #A ≤ n := by
    apply le_trans _ hn
    rw [← card_range s]
    exact card_biUnion_le_card_mul _ _ _ (fun _ _ ↦ card_image_le.trans card_image_le)
  apply lt_of_le_of_lt _ (count_lt_F s hk3 ha hc)
  rw [count,ite_eq_right (show s ≠ 1 by omega)]
  refine card_le_card_of_injOn (key M) ?_ (inj hs hS)
  intro p hp
  obtain ⟨h,he⟩ := mem_filter.mp hp
  unfold A
  rw [← he]
  exact hits hs hS p h

end Shifts
open Shifts

theorem translates {s k M n : ℕ} (hs : 2 ≤ s) (hk : s < k) (hM : 0 < M)
    {S : Finset ℕ} (hS : S ⊆ range M) (hf : ¬ Contains k S) (hn : s * #S ≤ n) :
    #S^s < (s+1)^s * M^(s-2) * F s k n := by
  by_contra! h
  have hl : (Layers.box s ((s+1)*M)).Nonempty := by
    rw [← card_pos,Layers.card_box]
    positivity
  have hb : #(Layers.box s ((s+1)*M)) * F s k n ≤ #(domain M s S) := by
    rw [Layers.card_box,domain,card_product,card_product,card_range,
      Fintype.card_piFinset_const,mul_pow]
    have hpow : M^s = M^(s-2)*M^2 := by rw [← pow_add,Nat.sub_add_cancel hs]
    rw [hpow]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (M*M) h)
  obtain ⟨u,_,hu⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to permitted hl hb
  exact (fiber hs hk hS hf hn u).not_ge hu

end Lengths
