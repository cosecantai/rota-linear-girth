module

public import RotaHighGirth.GrowingOmission
public import RotaHighGirth.GrowingIntermediate

/-! A temporary schedule for heavily requested labels. -/
@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset
variable {E : Type*} [DecidableEq E] {n k h : ℕ}
variable {B C R : Fin n → Finset E} {L : Fin n → Finset (Fin n)} {O : Fin n → Fin n → E}

private theorem validMarks (p : PartialRows B R C O L) : Marked B univ L O := by
  constructor
  · intro j _ i hi
    rw [p.row]
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_taken.mpr hi,rfl⟩)
  · exact fun j _ => p.inj j
  intro j _ l _ i hj hl eq
  have one : Set.InjOn (fun u => O u i) (taken L i) := by
    apply card_image_iff.mp
    have sz := p.sizes i
    have bd := p.bases i
    rw [p.row] at bd
    have a := card_union_le ((taken L i).image (fun u => O u i)) (R i)
    have b : ((taken L i).image (fun u => O u i)).card ≤ (taken L i).card := card_image_le
    omega
  exact one (mem_taken.mpr hj) (mem_taken.mpr hl) eq

/-- The temporary schedule has only the original marks on every label
with at most 10h requests, and all occurrences of every other label. -/
structure Schedule (B C : Fin n → Finset E) (k h : ℕ)
    (L : Fin n → Finset (Fin n)) (O : Fin n → Fin n → E) : Prop where
  marks : Marked B univ L O
  col : ∀ j, (L j).card ≤ 2*h
  row : ∀ i, (taken L i).card ≤ 2*h
  size : ∀ j, (C j).card ≤ k
  keep : ∀ j, C j ⊆ (L j).image (O j)
  low : ∀ x, freq C x ≤ 10*h → ∀ j, x ∈ (L j).image (O j) → x ∈ C j
  lowRow : ∀ i, (univ.filter fun j => i ∈ L j ∧ freq C (O j i) ≤ 10*h).card ≤ k
  bound : ∀ x, (requests univ L O x).card ≤ 10*h ∨
    freq B x ≤ (requests univ L O x).card

theorem schedule (p : PartialRows B R C O L)
    (arr : ∀ i, univ.image (fun j => O j i) = B i) (hk : k ≤ h) (pos : 0 < h)
    (scale : k*n ≤ h*h) (hn : 0 < n)
    (col : ∀ j, (L j).card ≤ k) (row : ∀ i, (taken L i).card ≤ k) :
    ∃ J P, Schedule B C k h J P := by
  let T := (univ.biUnion C).filter fun x => 10*h < freq C x
  have small : T.card ≤ h := by
    have low := sum_le_sum (s := T) fun x hx =>
      (show h ≤ freq C x by have := (mem_filter.mp hx).2; omega)
    rw [sum_const, Nat.nsmul_eq_mul, ← sumFrequency] at low
    have high (j : Fin n) (_ : j ∈ univ) : (T ∩ C j).card ≤ k :=
      (card_le_card inter_subset_right).trans (by rw [p.col]; exact card_image_le.trans (col j))
    have total := sum_le_sum high
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_comm] at total
    exact Nat.le_of_mul_le_mul_right (low.trans (total.trans scale)) pos
  have low (x : E) (hx : x ∉ T) : freq C x ≤ 10*h := by
    by_contra! high
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt high)
    exact hx (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_filter.mp hj⟩,high⟩)
  let K (j : Fin n) := (L j).filter fun i => O j i ∉ T
  let A (j : Fin n) := (K j).image (O j)
  let Q := unplaced B O K
  have subset (j : Fin n) : K j ⊆ L j := filter_subset _ _
  have hold : PartialRows B Q A O K := rowsFromMask p.bases
    arr (fun j => (p.inj j).mono (coe_subset.mpr (subset j)))
  have colsK (j : Fin n) := (card_le_card (subset j)).trans (col j)
  have rowsK (i : Fin n) : (taken K i).card ≤ k :=
    (card_le_card fun j hj => mem_taken.mpr (subset j (mem_taken.mp hj))).trans (row i)
  have vac (x : E) (hx : x ∈ T) (j : Fin n) : x ∉ A j := by
    intro hit
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    exact (mem_filter.mp hi).2 hx
  have fq (x : E) (hx : x ∈ T) : freq Q x = freq B x := by
    rw [hold.frequencies]
    simp [freq,vac x hx]
  have need (x : E) (hx : x ∈ T) : freq C x ≤ freq Q x := by
    rw [fq x hx,p.frequencies]
    exact Nat.le_add_left ..
  have extend (x : E) : ∃ D : Finset (Fin n), x ∈ T →
      (univ.filter fun j => x ∈ C j) ⊆ D ∧ D.card = freq Q x := by
    by_cases hx : x ∈ T
    · have lim : freq Q x ≤ (univ : Finset (Fin n)).card := card_filter_le ..
      obtain ⟨D,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ _) (need x hx) lim
      exact ⟨D,fun _ => ⟨sub,sz⟩⟩
    exact ⟨∅,fun bad => (hx bad).elim⟩
  choose dest hd using extend
  have room (x : E) (hx : x ∈ T) : 2*(k+T.card) ≤ freq Q x := by
    have := need x hx
    have := (mem_filter.mp hx).2
    omega
  obtain ⟨J,P,m,inc,kept,bc,br⟩ := hold.labelBatch hn colsK rowsK vac dest
    (fun x hx => (hd x hx).2) room
  have no (x : E) (few : freq C x ≤ 10*h) : x ∉ T :=
    fun bad => few.not_gt (mem_filter.mp bad).2
  have old (x : E) (few : freq C x ≤ 10*h) (j : Fin n) (hit : x ∈ (J j).image (P j)) :
      x ∈ A j := by
    rw [← m.col] at hit
    exact (mem_union.mp hit).resolve_right (fun h => no x few (mem_filter.mp h).1)
  have stays (x : E) (few : freq C x ≤ 10*h) (j : Fin n) (hit : x ∈ (J j).image (P j)) :
      x ∈ C j := by
    rw [p.col]
    exact image_mono _ (subset j) (old x few j hit)
  refine ⟨J,P,validMarks m,fun j => (bc j).trans (by omega),fun i => (br i).trans (by omega),
    ?_,?_,stays,?_,?_⟩
  · intro j
    rw [p.col]
    exact card_image_le.trans (col j)
  · intro j x hx
    rw [← m.col]
    by_cases ht : x ∈ T
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,(hd x ht).1 (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩)
    rw [p.col] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ht⟩,rfl⟩)
  · intro i
    apply le_trans _ (row i)
    apply card_le_card
    intro j hj
    obtain ⟨hi,few⟩ := (mem_filter.mp hj).2
    obtain ⟨a,ha,eq⟩ := mem_image.mp (old _ few j (mem_image_of_mem _ hi))
    have same : a = i := m.inj j (inc j ha) hi ((kept j ha).trans eq)
    exact mem_taken.mpr (same ▸ subset j ha)
  intro x
  by_cases ht : x ∈ T
  · right
    have z : freq (fun i => Q i \ T) x = 0 := by simp [freq,ht]
    rw [m.frequencies,z,zero_add]
    exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,by
      rw [← m.col]; exact (mem_filter.mp hj).2⟩
  left
  exact (card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,
    stays x (low x ht) j (mem_filter.mp hj).2⟩).trans (low x ht)

end RotaHighGirth.Growing.Request
