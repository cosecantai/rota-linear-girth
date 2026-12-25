module
public import RotaHighGirth.LossFan

/-! With k+1 different witness rows, charge unavailable targets to the paths and all other failures to the common intersection of the witness closures. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

variable {D G : Finset E} {i s : Fin n} {W : Finset (Fin n)} {t' : ℕ}

theorem Arrivals.missed (h : Arena M U k A C F row) (q : Scale n k b L)
    (small : W.card ≤ b) (r : Arrivals M U A C F (land M U C F row s W t') row b)
    (len : t' ≤ L+3) (xf : x ∈ F j)
    (rich : k < (witnesses M C F (land M U C F row s W t') row j x).card) :
    (mates F row x \ destinations (land M U C F row s W (t'+1)) x).card ≤ 2*b := by
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq rich
  have hit (y) (hy : y ∈ T) := r.extend h
    (mem_filter.mp (sub hy)).1 (mem_filter.mp (sub hy)).2
  choose! S₀ D₀ G₀ p bd xg rem span using hit
  let H := W ∪ T.biUnion S₀
  have cap : H.card ≤ b + (k+1)*(t'+1) := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add small
    apply card_biUnion_le.trans
    have sum := sum_le_sum bd
    rw [sum_const,smul_eq_mul,size] at sum
    exact sum
  let J := mates F row x \ destinations (land M U C F row s W (t'+1)) x
  let I := J \ H
  have tgt (i) (hi : i ∈ I) := memMates.mp (mem_sdiff.mp (mem_sdiff.mp hi).1).1
  let : Nonempty E := ⟨x⟩
  choose! g gf same using tgt
  have inj : Set.InjOn g ↑I := by
    intro i hi d hd eq
    by_contra ne
    exact disjoint_left.mp (h.sepFree i d ne) (gf i hi) (eq.symm ▸ gf d hd)
  have dis : Disjoint (C j) (I.image g) := by
    apply disjoint_left.mpr
    intro z zc zg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp zg
    have ne : j ≠ i := by
      intro eq
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
      exact (mem_sdiff.mp hi).2 (mem_union_right _ (mem_biUnion.mpr
        ⟨y,hy,eq ▸ (p y hy).here⟩))
    exact disjoint_left.mp (h.sep j i ne) zc (h.free i (gf i hi))
  have ts : T ⊆ C j := fun _ hy => h.free _ (mem_filter.mp (sub hy)).1
  have essential (y) (hy : y ∈ T) : y ∉ M.closure ((C j).erase y) := by
    obtain ⟨yf,op⟩ := mem_filter.mp (sub hy)
    obtain ⟨_,_,z,inc,_⟩ := mem_filter.mp op
    exact (r.drop j y yf z inc).essential (ts hy)
  have inside : I.image g ⊆ U := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact h.sub _ (h.free _ (gf i hi))
  have common (y) (hy : y ∈ T) : (↑(I.image g) : Set E) ⊆ M.closure ((C j).erase y) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨miss,avail⟩ := mem_sdiff.mp hi
    rw [← span y hy]
    by_contra escape
    have fr : i ∉ S₀ y := fun a => avail (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,a⟩))
    have ok : i ∉ W := fun a => avail (mem_union_left _ a)
    exact (mem_sdiff.mp miss).2 (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨h.sub _ (h.free _ xf),g i,j,S₀ y,D₀ y,G₀ y,p y hy,bd y hy,xg y hy,rem y hy,
        fr,ok,gf i hi,same i hi,escape⟩⟩)
  have few := h.law.intersection (h.sub j) (h.size j) ts (by omega) essential inside dis common
  rw [card_image_of_injOn inj] at few
  have tot := card_sdiff_add_card_inter J H
  have ub := card_le_card (show J ∩ H ⊆ H from inter_subset_right)
  have sc := q.slack
  have l := Nat.mul_le_mul_left (k+1) (show t'+1 ≤ L+4 by omega)
  have e : (k+1)*(L+4) + k ≤ b := by
    nlinarith [q.pos,Nat.mul_le_mul_right (L+4) q.pos]
  change J.card ≤ _
  unfold I at few
  omega

end RotaHighGirth.Growing.Loss
