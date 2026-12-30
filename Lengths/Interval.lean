module

public import Lengths.Paths
public import Lengths.Projection

/-!
# Transfer to one interval of the original size

Starting from n arbitrary integers, we transfer a positive fraction into
[0,n) without creating a long progression. The explicit inverse density
loss is of order H^21 when the input has at least n²/H short progressions.
-/

@[expose] public section

open Finset
open scoped Pointwise NNRat

namespace Lengths
open Projection Popular

def loss (H : ℕ) := 4 * (2048 * H^5)^4 * (4 * H) + 4 * H

lemma sub_free {k : ℕ} {A B : Finset ℕ} (h : A ⊆ B)
    (hf : ¬Contains k B) : ¬Contains k A := by
  rintro ⟨a,d,hd,hr⟩
  exact hf ⟨a,d,hd, fun i hi ↦ h (hr i hi)⟩

private lemma block {k n R S M : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {B : Finset ℕ} (hB : B ⊆ range M) (hfree : ¬Contains k B)
    (hr : n ≤ R * #B) (hs : M ≤ S * #B) :
    ∃ Y ⊆ range n, ¬Contains k Y ∧ n ≤ (S+R) * #Y := by
  let W := range (M/n + 1)
  let part := fun j ↦ B.filter fun x ↦ x/n = j
  have hw : W.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j,_,hj⟩ := exists_max_image W (fun j ↦ #(part j)) hw
  have hs1 : #B ≤ #W * #(part j) := by
    have hu : B.filter (fun x ↦ x/n ∈ W) = B := by
      refine filter_true_of_mem ?_
      intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hB hx)).le))
    calc
      #B = ∑ i ∈ W, #(part i) := by
        exact (sum_card_fiberwise_eq_card_filter B W (fun x ↦ x/n)).trans
          (congrArg Finset.card hu) |>.symm
      _ ≤ ∑ _i ∈ W, #(part j) := sum_le_sum hj
      _ = _ := by simp
  let g := fun x ↦ x % n
  have hg : ∀ x ∈ part j, g x + n*j = x := by
    intro x hx
    have h : x/n = j := (mem_filter.mp hx).2
    rw [← h]
    exact Nat.mod_add_div x n
  have hgi : Set.InjOn g ↑(part j) := by
    intro x hx y hy he
    have h1 := hg x hx
    have h2 := hg y hy
    omega
  refine ⟨(part j).image g, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt x hn)
  · intro h
    apply sub_free (show part j ⊆ B from filter_subset _ _) hfree
    refine pull_back hk g ?_ h
    intro x hx y hy v hv w hw ha
    have := hg x hx
    have := hg y hy
    have := hg v hv
    have := hg w hw
    omega
  · rw [card_image_iff.mpr hgi]
    have hb : 0 < #B := Nat.pos_of_mul_pos_left (hn.trans_le hr)
    have h2 : n * #W ≤ (S+R) * #B := by
      rw [show #W = M/n + 1 from card_range _, mul_add, mul_one, add_mul]
      exact Nat.add_le_add ((Nat.mul_div_le M n).trans hs) hr
    apply Nat.le_of_mul_le_mul_right _ hb
    calc
      _ ≤ n * (#W * #(part j)) := Nat.mul_le_mul_left _ hs1
      _ = _ := (mul_assoc _ _ _).symm
      _ ≤ (S+R) * #B * #(part j) := Nat.mul_le_mul_right _ h2
      _ = _ := by ring

section
variable {p : ℕ} [Fact p.Prime]

private lemma small_span {C Y : Finset (ZMod p)} {K : ℕ} (hy : Y.Nonempty)
    (h : #(Y+C) ≤ K * #Y) : #(span4 C) ≤ K^4 * #Y := by
  have hd : (#(Y+C) : ℚ≥0) / #Y ≤ K := by
    rw [div_le_iff₀ (by exact_mod_cast hy.card_pos)]
    exact_mod_cast h
  have hpr := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hy C 2 2
  have h' : (#(span4 C) : ℚ≥0) ≤ (K : ℚ≥0)^4 * #Y := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 4)
      (by positivity : 0 ≤ (#Y : ℚ≥0)))
    simpa only [span4, two_smul] using hpr
  exact_mod_cast h'

def liftSet (p : ℕ) (A : Finset ℕ) := A.image (fun a : ℕ ↦ (a : ZMod p))

lemma small_lift {A : Finset ℕ} (ha : 2 * A.sup id < p) {x : ℕ} (hx : x ∈ A) :
    (x : ZMod p).val = x := by
  have ht : x ≤ A.sup id := le_sup (f := id) hx
  exact ZMod.val_natCast_of_lt (by omega)

lemma eq_lift {A : Finset ℕ} (ha : 2 * A.sup id < p) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (he : (x : ZMod p) = y) : x = y := by
  rw [← small_lift ha hx, ← small_lift ha hy, he]

lemma lift_card {A : Finset ℕ} (ha : 2 * A.sup id < p) : #(liftSet p A) = #A :=
  card_image_iff.mpr fun _ hx _ hy he ↦ eq_lift ha hx hy he

lemma lift_edges {s : ℕ} (hs : 3 ≤ s) {A : Finset ℕ} (ha : 2 * A.sup id < p) :
    count s A ≤ #(edges (liftSet p A) ((liftSet p A).image (fun x ↦ x+x))) := by
  rw [count, ite_eq_right (show s ≠ 1 by omega)]
  let endpoint := fun q : ℕ × ℕ ↦ q.1 + 2 * (q.2-q.1)
  have info : ∀ q ∈ pairs s A, q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 < q.2 ∧ endpoint q ∈ A := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hl,hr⟩ := mem_pairs.mp h
    exact ⟨ha,hb,hl,hr 2 hs⟩
  have lift : ∀ x ∈ A, (x : ZMod p) ∈ liftSet p A :=
    fun _ hx ↦ mem_image_of_mem _ hx
  apply card_le_card_of_injOn (fun q : ℕ × ℕ ↦ ((q.1 : ZMod p), (endpoint q : ZMod p)))
  · intro q hq
    obtain ⟨hx,hy,hl,hz⟩ := info q hq
    refine mem_filter.mpr ⟨mem_product.mpr ⟨lift _ hx,lift _ hz⟩,?_⟩
    refine mem_image.mpr ⟨_,lift _ hy,?_⟩
    have he : q.2 + q.2 = q.1 + endpoint q := by unfold endpoint; omega
    change (q.2 : ZMod p) + q.2 = (q.1 : ZMod p) + (endpoint q : ZMod p)
    rw [← Nat.cast_add, ← Nat.cast_add, he]
  · intro q hq r hr he
    obtain ⟨hx,_,hl,hz⟩ := info q hq
    obtain ⟨hx',_,hl',hz'⟩ := info r hr
    have e0 := eq_lift ha hx hx' (congrArg Prod.fst he)
    have e1 := eq_lift ha hz hz' (congrArg Prod.snd he)
    unfold endpoint at e1
    exact Prod.ext e0 (by omega)

private lemma transport {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ} (ha : 2 * A.sup id < p)
    (hf : ¬Contains k A) {C : Finset (ZMod p)} (hC : C ⊆ liftSet p A)
    (hc : C.Nonempty) (hp : 4 * #(span4 C) < p) :
    ∃ B ⊆ range (4 * #(span4 C)), #B = #C ∧ ¬Contains k B := by
  obtain ⟨f,hf1,hf2⟩ := project hc hp
  let S := C.image ZMod.val
  let g := fun n : ℕ ↦ f n
  have hSC : ∀ x ∈ S, (x : ZMod p) ∈ C := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [ZMod.natCast_zmod_val]
  have hSA : S ⊆ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hC hy)
    rwa [small_lift ha hz]
  have reflect : ∀ x ∈ S, ∀ y ∈ S, ∀ v ∈ S, ∀ w ∈ S, g x + g y = g v + g w →
      x+y = v+w := by
    intro x hx y hy v hv w hw he
    have ht := hf2 _ (hSC x hx) _ (hSC y hy) _ (hSC v hv) _ (hSC w hw) he
    have hl : ∀ i ∈ S, i ≤ A.sup id := fun _ hi ↦ le_sup (f := id) (hSA hi)
    have h0 := hl _ hx
    have h1 := hl _ hy
    have h2 := hl _ hv
    have h3 := hl _ hw
    rw [← Nat.cast_add, ← Nat.cast_add] at ht
    have hu := congrArg ZMod.val ht
    rwa [ZMod.val_natCast_of_lt (show x+y < p by omega),
      ZMod.val_natCast_of_lt (show v+w < p by omega)] at hu
  refine ⟨S.image g, ?_, ?_, fun h ↦ sub_free hSA hf (pull_back hk g reflect h)⟩
  · intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (hf1 _)
  · have hgi : Set.InjOn g ↑S := by
      intro x hx y hy he
      exact Nat.add_right_cancel (reflect x hx x hx y hy x hx (by rw [he]))
    rw [card_image_iff.mpr hgi]
    exact card_image_iff.mpr fun _ _ _ _ h ↦ ZMod.val_injective p h
end

/-- The explicit density transfer. There is no restriction on the diameter
of A. This includes the case s=3 for every k≥4. -/
theorem transfer {H s k : ℕ} (hs : 3 ≤ s) (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : A.Nonempty) (hf : ¬Contains k A) (he : #A^2 ≤ H * count s A) :
    ∃ Y ⊆ range #A, ¬Contains k Y ∧ #A ≤ loss H * #Y := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2 * A.sup id + 4 * #A^4 + 1)
  let _ : Fact p.Prime := ⟨hprime⟩
  have ha : 2 * A.sup id < p := by omega
  have hA' : (liftSet p A).Nonempty := hA.image (fun x : ℕ ↦ (x : ZMod p))
  have hep : #(liftSet p A)^2 ≤ H * #(edges (liftSet p A) ((liftSet p A).image (fun x ↦ x+x))) := by
    rw [lift_card ha]
    exact he.trans (Nat.mul_le_mul_left _ (lift_edges hs ha))
  obtain ⟨C,hC,hc,hsize,Y,hY,hy,hsmall⟩ := paths (H := H) (T := (liftSet p A).image (fun x ↦ x+x)) hA' card_image_le hep
  have hcard := lift_card ha
  change #(liftSet p A) ≤ 4 * H * #C at hsize
  rw [hcard] at hsize
  have hcA := (card_le_card hC).trans_eq hcard
  have hpc : 4 * #(span4 C) < p := by
    have hbound := (span_bound C).trans (Nat.pow_le_pow_left hcA 4)
    omega
  obtain ⟨B,hB,hBC,hf'⟩ := transport hk ha hf hC hc hpc
  have hyA := (card_le_card hY).trans_eq hcard
  apply block (R := 4*H) (S := 4*(2048*H^5)^4*(4*H)) hk hA.card_pos hB hf'
  · rwa [hBC]
  · rw [hBC]
    calc
      _ ≤ 4 * ((2048 * H^5)^4 * #Y) := Nat.mul_le_mul_left _ (small_span hy hsmall)
      _ ≤ 4 * ((2048 * H^5)^4 * (4*H*#C)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hyA.trans hsize))
      _ = _ := by ring

end Lengths
