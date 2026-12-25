module

public import RotaHighGirth.Grid

/-!
# A matching with prescribed and forbidden incidences under spread

The graph can have fewer columns than rows. At a step of the partial
colouring we must match every row and every label whose frequency is the
number of remaining columns. A set of fixed cells and some extra local
exclusions are permitted in the same step.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset
variable {E : Type*} [DecidableEq E] {n m h : ℕ} {B : Fin n → Finset E}

/-- No set of at most n labels accounts for all but h*n incidences. -/
def SpreadRows (B : Fin n → Finset E) (h : ℕ) :=
  ∀ U : Finset E, U.card ≤ n → h*n ≤ ∑ i, (B i \ U).card

/-- Add dummy rows that can take any label outside F. All labels in F
are thereby forced into the matching of the original rows. -/
theorem force (A : Fin n → Finset E) (F : Finset E)
    (hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion A).card)
    (plenty : ∀ x ∈ F, F.card ≤ freq A x) :
    ∃ f : Fin n → E, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ F ⊆ univ.image f := by
  classical
  let U := univ.biUnion A
  have inc (i : Fin n) : A i ⊆ U :=
    fun _ he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have wide : n ≤ U.card := by simpa [U] using hall univ
  let D := Fin (U.card - n)
  let G : Fin n ⊕ D → Finset E := Sum.elim A (fun _ => U \ F)
  have sub (i : Fin n ⊕ D) : G i ⊆ U := by
    cases i
    · exact inc _
    exact sdiff_subset
  have size : Fintype.card (Fin n ⊕ D) = U.card := by
    simp only [D,Fintype.card_sum,Fintype.card_fin]
    omega
  have casesHall (S : Finset (Fin n ⊕ D)) : S.card ≤ (S.biUnion G).card := by
    let I := univ.filter fun i => Sum.inl i ∈ S
    by_cases extra : ∃ j : D, Sum.inr j ∈ S
    · obtain ⟨j,hj⟩ := extra
      let T := U \ S.biUnion G
      have hit (e : E) (he : e ∈ T) : e ∈ F := by
        by_contra no
        exact (mem_sdiff.mp he).2 (mem_biUnion.mpr
          ⟨Sum.inr j,hj,mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,no⟩⟩)
      have miss : T.card ≤ Iᶜ.card := by
        rcases T.eq_empty_or_nonempty with eq|⟨e,he⟩
        · simp [eq]
        refine (card_le_card hit).trans ((plenty e (hit e he)).trans (card_le_card ?_))
        intro i hi
        refine mem_compl.mpr fun hi' => (mem_sdiff.mp he).2 ?_
        exact mem_biUnion.mpr ⟨Sum.inl i,(mem_filter.mp hi').2,(mem_filter.mp hi).2⟩
      have left : Iᶜ.card ≤ Sᶜ.card := by
        rw [← card_image_of_injective Iᶜ (Sum.inl_injective (β := D))]
        apply card_le_card
        intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        simpa [I] using hi
      have tally := card_sdiff_add_card_eq_card (show S.biUnion G ⊆ U by
        intro e he
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
        exact sub i hi)
      rw [card_compl S,size] at left
      have upper := card_le_univ S
      rw [size] at upper
      unfold T at miss
      omega
    have cover : S ⊆ I.image Sum.inl := by
      intro a ha
      cases a with
      | inl i => exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
      | inr j => exact (extra ⟨j,ha⟩).elim
    refine ((card_le_card cover).trans card_image_le).trans ((hall I).trans (card_le_card ?_))
    intro e he
    obtain ⟨i,hi,hie⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨Sum.inl i,(mem_filter.mp hi).2,hie⟩
  obtain ⟨g,inj,use⟩ := (all_card_le_biUnion_card_iff_existsInjective' G).mp casesHall
  have all : univ.image g = U := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact sub i (use i)
    rw [card_image_of_injective _ inj,card_univ,size]
  refine ⟨fun i => g (.inl i),inj.comp Sum.inl_injective,fun i => use _,?_⟩
  intro e he
  have pos := (card_pos.mpr ⟨e,he⟩).trans_le (plenty e he)
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have mem : e ∈ U := inc i (mem_filter.mp hi).2
  rw [← all] at mem
  obtain ⟨a,_,rfl⟩ := mem_image.mp mem
  cases a with
  | inl i => exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  | inr j => exact ((mem_sdiff.mp (use (.inr j))).2 he).elim

private theorem load {U : Finset E} (size : ∀ i, (B i).card = m) :
    (∑ x ∈ U, freq B x) + ∑ i, (B i \ U).card = n*m := by
  unfold freq
  rw [countEdges,← sum_add_distrib]
  have per (i : Fin n) : (U.filter fun e => e ∈ B i).card + (B i \ U).card = m := by
    rw [filter_mem_eq_inter,inter_comm]
    have := card_sdiff_add_card_eq_card (inter_subset_left : B i ∩ U ⊆ B i)
    rw [show B i \ (B i ∩ U) = B i \ U by ext; simp, size] at this
    omega
  rw [sum_const_nat (fun i _ => per i),card_univ,Fintype.card_fin]

/-- Saturation is rare, because a large collection of saturated labels
would account for too many incidences. -/
theorem fewSaturated (size : ∀ i, (B i).card = m) (spread : SpreadRows B (8*h))
    (pos : 0 < h) (hn : 0 < n) (width : m ≤ n) (F : Finset E) (sat : ∀ e ∈ F, m ≤ freq B e) :
    F.card + 3*h ≤ n := by
  have zero := spread ∅ (by simp)
  simp only [sdiff_empty,size,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at zero
  have low : 8*h ≤ m := Nat.le_of_mul_le_mul_right (by rwa [mul_comm n] at zero) (by omega)
  by_contra! bad
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq (show n-3*h ≤ F.card by omega)
  have le : (n-3*h)*m ≤ ∑ e ∈ U, freq B e := by
    rw [← card,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun e he => sat e (sub he)
  have eq := load (U := U) size
  have out := spread U (by omega)
  have ineq := Nat.mul_le_mul_left (3*h) width
  have extra : 0 < h*n := Nat.mul_pos pos (by omega)
  have split := Nat.mul_le_mul_right m (show n ≤ n-3*h+3*h by omega)
  rw [Nat.add_mul] at split
  nlinarith only [le,eq,out,ineq,extra,split]

private theorem rowHall (size : ∀ i, (B i).card = m) (spread : SpreadRows B (8*h))
    (pos : 0 < h) (hn : 0 < n) (width : m ≤ n) (A : Fin n → Finset E)
    (R : Finset (Fin n)) (small : R.card ≤ h)
    (fixed : ∀ S ⊆ R, S.card ≤ (S.biUnion A).card)
    (dense : ∀ i ∉ R, n ≤ (A i).card + 3*h ∧ (B i \ A i).card ≤ 2*h)
    (S : Finset (Fin n)) : S.card ≤ (S.biUnion A).card := by
  by_cases inside : S ⊆ R
  · exact fixed _ inside
  obtain ⟨i,hi,free⟩ := not_subset.mp inside
  by_contra! fail
  let T := S \ R
  let U := S.biUnion A
  have tall : n ≤ U.card + 3*h :=
    (dense i free).1.trans (Nat.add_le_add_right (card_le_card (subset_biUnion_of_mem A hi)) _)
  have count : S.card ≤ n := by simpa using card_le_univ S
  have near : Tᶜ.card ≤ 4*h := by
    have loss : S.card ≤ T.card + R.card := card_le_card_sdiff_add_card
    rw [card_compl,Fintype.card_fin]
    unfold U at tall
    omega
  have out := spread U (fail.le.trans count)
  have bound : (∑ i, (B i \ U).card) ≤ T.card*(2*h) + Tᶜ.card*n := by
    rw [← sum_add_sum_compl T]
    apply Nat.add_le_add
    · rw [← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro j hj
      obtain ⟨inS,nr⟩ := mem_sdiff.mp hj
      apply le_trans _ (dense j nr).2
      exact card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset_biUnion_of_mem A inS))
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => (card_le_card sdiff_subset).trans ((size j).trans_le width)
  have sb : T.card ≤ n := (card_le_card sdiff_subset).trans count
  have hi := Nat.mul_le_mul_right (2*h) sb
  have lo := Nat.mul_le_mul_right n near
  have hp := Nat.mul_pos pos hn
  nlinarith only [out,bound,hi,lo,hp]

/-- Complete one column of a nearly square graph. Extra exclusions
need a frequency bound only at labels of maximal current degree. -/
theorem round (hm : 0 < m) (width : m ≤ n) (near : n ≤ m+h)
    (pos : 0 < h) (size : ∀ i, (B i).card = m) (spread : SpreadRows B (8*h))
    (R : Finset (Fin n)) (O : Fin n → E) (A : Fin n → Finset E)
    (small : R.card ≤ h) (holds : ∀ i ∈ R, O i ∈ B i) (inj : Set.InjOn O R)
    (free : ∀ i ∈ R, O i ∉ A i)
    (few : ∀ i, (A i).card ≤ h)
    (rare : ∀ e, freq B e = m → freq A e ≤ h) :
    ∃ f : Fin n → E, Function.Injective f ∧ (∀ i, f i ∈ B i) ∧
      (∀ i ∈ R, f i = O i) ∧ (∀ i, f i ∉ A i) ∧
      ∀ e, freq B e = m → ∃ i, f i = e := by
  let L := R.image O
  let T (i : Fin n) := if i ∈ R then {O i} else B i \ (L ∪ A i)
  let F := (univ.biUnion B).filter fun e => freq B e = m ∧ e ∉ L
  have hn := hm.trans_le width
  have fixed (S : Finset (Fin n)) (sub : S ⊆ R) : S.card ≤ (S.biUnion T).card := by
    rw [← card_image_iff.mpr (inj.mono (coe_subset.mpr sub))]
    apply card_le_card
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨i,hi,by simp [T,sub hi]⟩
  have dense (i : Fin n) (hi : i ∉ R) :
      n ≤ (T i).card + 3*h ∧ (B i \ T i).card ≤ 2*h := by
    have cap := (card_union_le L (A i)).trans
      (Nat.add_le_add (card_image_le.trans small) (few i))
    unfold T
    rw [ite_eq_right hi]
    have loss : (B i).card ≤ (B i \ (L ∪ A i)).card + (L ∪ A i).card :=
      card_le_card_sdiff_add_card
    have sub : B i \ (B i \ (L ∪ A i)) ⊆ L ∪ A i := by
      intro e he
      simp only [mem_sdiff] at he
      exact of_not_not fun no => he.2 ⟨he.1,no⟩
    have := card_le_card sub
    have := size i
    omega
  have bound := fewSaturated size spread pos hn width F
    (fun e he => (mem_filter.mp he).2.1.ge)
  have plenty (e : E) (he : e ∈ F) : F.card ≤ freq T e := by
    obtain ⟨sat,out⟩ := (mem_filter.mp he).2
    have sub : (univ.filter fun i => e ∈ B i) ⊆
        (univ.filter fun i => e ∈ T i) ∪ (R ∪ (univ.filter fun i => e ∈ A i)) := by
      intro i hi
      by_cases lock : i ∈ R
      · exact mem_union_right _ (mem_union_left _ lock)
      by_cases blocked : e ∈ A i
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,blocked⟩))
      apply mem_union_left _
      exact mem_filter.mpr ⟨mem_univ _,by simpa [T,lock,out,blocked] using (mem_filter.mp hi).2⟩
    have low := (card_le_card sub).trans (card_union_le ..)
    have cnt := card_union_le R (univ.filter fun i => e ∈ A i)
    have bad := rare e sat
    unfold freq at bad sat ⊢
    omega
  obtain ⟨f,injF,inside,all⟩ :=
    force T F (rowHall size spread pos hn width T R small fixed dense) plenty
  have set (i : Fin n) (hi : i ∈ R) : f i = O i := by
    simpa [T,hi] using inside i
  refine ⟨f,injF,?_,set,?_,?_⟩
  · intro i
    by_cases lock : i ∈ R
    · rw [set i lock]
      exact holds i lock
    exact (mem_sdiff.mp (show f i ∈ B i \ (L ∪ A i) by simpa [T,lock] using inside i)).1
  · intro i
    by_cases lock : i ∈ R
    · rw [set i lock]
      exact free i lock
    have avoid := (mem_sdiff.mp (show f i ∈ B i \ (L ∪ A i) by simpa [T,lock] using inside i)).2
    exact fun hit => avoid (mem_union_right _ hit)
  intro e sat
  by_cases locked : e ∈ L
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp locked
    exact ⟨i,set i hi⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < freq B e by omega)
  have eF : e ∈ F := mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨i,mem_filter.mp hi⟩,sat,locked⟩
  obtain ⟨j,_,eq⟩ := mem_image.mp (all eF)
  exact ⟨j,eq⟩

end RotaHighGirth.Growing.Request
