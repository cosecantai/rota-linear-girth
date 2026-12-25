module
public import RotaHighGirth.FLocked

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n m t N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}

variable {Q : Fin n → Finset (Occ n E)}

/-- A row-specific set specifies exactly the labels that may change columns. -/
theorem flexibleRows (A : Fin n → Finset E) (pos : 0 < n) (sizes : ∀ i, (B i).card = n)
    (part : Partition (pool B) Q)
    (inj : ∀ j, Set.InjOn (label (n := n) (E := E)) ↑(Q j))
    (rainbow : ∀ j, Set.InjOn (fun a : Occ n E => a.1) ↑((Q j).filter fun a => label a ∉ A a.1)) :
    ∃ L O, PartialRows B (fun i => B i ∩ A i) (fun j => ((Q j).filter fun a => label a ∉ A a.1).image label) O L := by
  obtain ⟨e,_⟩ := card_pos.mp (show 0 < (B ⟨0,pos⟩).card by rw [sizes]; exact pos)
  let T (j : Fin n) := (Q j).filter fun a => label a ∉ A a.1
  let r (a : Occ n E) := a.1
  let L (j : Fin n) := (T j).image r
  have pick (j i : Fin n) : ∃ x, i ∈ L j → (⟨i,x⟩ : Occ n E) ∈ T j := by
    by_cases h : i ∈ L j
    · obtain ⟨⟨u,x⟩,mem,eq⟩ := mem_image.mp h
      change u = i at eq
      subst u
      exact ⟨x,fun _ => mem⟩
    exact ⟨e,fun hi => (h hi).elim⟩
  choose O chosen using pick
  have cell (j : Fin n) {i : Fin n} {x : E} (hx : (⟨i,x⟩ : Occ n E) ∈ T j) :
      i ∈ L j ∧ O j i = x := by
    have hi : i ∈ L j := mem_image_of_mem r hx
    have eq := rainbow j (chosen j i hi) hx rfl
    exact ⟨hi,congrArg label eq⟩
  have fixed (i : Fin n) : (taken L i).image (fun j => O j i) = B i \ A i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨mem,out⟩ := mem_filter.mp (chosen j i (mem_taken.mp hj))
      exact mem_sdiff.mpr ⟨(mem_sigma.mp (part.1 j mem)).2,out⟩
    intro hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,_⟩ := part.2 ⟨i,x⟩ (mem_sigma.mpr ⟨mem_univ _,mem⟩)
    obtain ⟨hi,eq⟩ := cell j (i := i) (x := x) (mem_filter.mpr ⟨hj,out⟩)
    exact mem_image.mpr ⟨j,mem_taken.mpr hi,eq⟩
  refine ⟨L,O,?_,?_,?_,?_,sizes⟩
  · intro j
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i,y⟩,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,eq⟩ := cell j (i := i) (x := y) hy
      exact mem_image.mpr ⟨i,hi,eq⟩
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem label (chosen j i hi)
  · intro j i hi l hl same
    exact congrArg r (inj j (mem_filter.mp (chosen j i hi)).1
      (mem_filter.mp (chosen j l hl)).1 same)
  · intro i
    rw [fixed,sdiff_union_inter]
  intro i
  have one : Set.InjOn (fun j => O j i) ↑(taken L i) := by
    intro j hj l hl same
    have a := (mem_filter.mp (chosen j i (mem_taken.mp hj))).1
    have b := (mem_filter.mp (chosen l i (mem_taken.mp hl))).1
    change O j i = O l i at same
    rw [← same] at b
    exact (part.2 _ (part.1 j a)).unique a b
  rw [← card_image_iff.mpr one,fixed,card_sdiff_add_card_inter,sizes]

/-- Refill only the flexible cells, preserving the set of labels of each
allocated column. A completely fixed row needs no degree lower bound. -/
theorem recoverFlexible (ext : TriangleThreshold N) (high : 2*N ≤ n) (pos : 0 < n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (A : Fin n → Finset E) (sub : ∀ i, A i ⊆ H)
    (upper : 100*H.card ≤ 101*n) (lower : 99*n ≤ 100*H.card)
    (active : 99*n ≤ 100*(univ.filter fun i => (B i ∩ A i).Nonempty).card)
    (wide : ∀ i, (B i ∩ A i).Nonempty → n-n/100 ≤ (B i ∩ A i).card)
    (hi : ∀ x ∈ H, n-n/100 ≤ freq (fun i => B i ∩ A i) x)
    (part : Partition (pool B) Q)
    (inj : ∀ j, Set.InjOn (label (n := n) (E := E)) ↑(Q j))
    (base : ∀ j, M.IsBase (↑((Q j).image label) : Set E))
    (sep : ∀ j, Set.InjOn (fun a : Occ n E => a.1)
      ↑((Q j).filter fun a => label a ∉ A a.1))
    (cap : ∀ j, ((Q j).filter fun a => label a ∉ A a.1).card ≤ n/100) :
    Full M B := by
  obtain ⟨L,O,h⟩ := flexibleRows A pos (fun i => baseSize rk (rows i)) part inj sep
  let R (i : Fin n) := B i ∩ A i
  let P (j : Fin n) := (Q j).filter fun a => label a ∈ A a.1
  let T (j : Fin n) := (Q j).filter fun a => label a ∉ A a.1
  let C (j) := (P j).image label
  let S (j) := (T j).image label
  have g : PartialRows B R S O L := h
  have psub (j) : P j ⊆ Q j := filter_subset _ _
  have rpart : Partition (pool R) P := by
    constructor
    · intro j a ha
      have mem := mem_filter.mp ha
      exact mem_sigma.mpr ⟨mem_univ _,mem_inter.mpr
        ⟨(mem_sigma.mp (part.1 j mem.1)).2,mem.2⟩⟩
    intro a ha
    have mem := mem_inter.mp (mem_sigma.mp ha).2
    obtain ⟨j,hj,un⟩ := part.2 a (mem_sigma.mpr ⟨mem_univ _,mem.1⟩)
    exact ⟨j,mem_filter.mpr ⟨hj,mem.2⟩,fun l hl => un l (psub l hl)⟩
  have same (x : E) : freq R x = freq C x :=
    (allocatedFrequency rpart (fun j => (inj j).mono (psub j)) x).symm
  have join (j) : C j ∪ S j = (Q j).image label := by
    unfold C S P T
    rw [← image_union,filter_union_filter_not_eq]
  have count (j) : (C j).card + (S j).card = n := by
    have eq : (Q j).card = n := by
      rw [← card_image_iff.mpr (inj j)]
      exact baseSize rk (base j)
    unfold C S
    rw [card_image_iff.mpr ((inj j).mono (psub j)),
      card_image_iff.mpr ((inj j).mono (show T j ⊆ Q j from filter_subset _ _))]
    exact (card_filter_add_card_filter_not (s := Q j) (fun a => label a ∈ A a.1)).trans eq
  have col (j) : (vacantCol L j).card = (C j).card := by
    have := g.colCount j
    have := count j
    omega
  have many (j) : n-n/100 ≤ (C j).card := by
    have lim : (S j).card ≤ n/100 := card_image_le.trans (cap j)
    have := count j
    omega
  let e := (Fintype.equivFinOfCardEq (α := ↥H) (Fintype.card_coe H)).symm
  have inside (i) : R i ⊆ H := inter_subset_right.trans (sub i)
  have inC (j) : C j ⊆ H := by
    rintro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact sub a.1 (mem_filter.mp ha).2
  have cover := decomposeRequests ext high e upper lower active inside inC
    g.rowCount col wide many hi same
  obtain ⟨G,keep,gr,gc⟩ := fillVacancies O e inside inC cover
  exact ⟨G,g.readGrid rk (fun j => by rw [join]; exact base j) keep gr gc⟩

/-- Part F, §7. All exceptional cells stay fixed, even on heavy labels. -/
theorem LockedPartition.recover (h : LockedPartition M B H m)
    (ext : TriangleThreshold N) (high : 2*N ≤ n) (large : 1000000 ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (dim : m+t=n) (few : 1000*t ≤ n)
    (highfreq : ∀ x ∈ H, n-n/1000 ≤ freq B x)
    (small : ∀ i : Fin n, i.val < m → (B i \ H).card ≤ n/100) :
    Full M B := by
  let A (i : Fin n) := if m ≤ i.val then (∅ : Finset E) else H
  let I := univ.filter (fun i : Fin n => i.val < m)
  have cnt : I.card = m := by
    let f (i : Fin m) : Fin n := ⟨i.val,by omega⟩
    have eq : I = univ.image f := by
      ext i
      simp only [I,mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun hi => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,fun ⟨j,hj⟩ => by subst i; exact j.isLt⟩
    have inj : Function.Injective f := fun a b h => Fin.ext (congrArg (@Fin.val n) h)
    rw [eq,card_image_of_injective _ inj,
      card_univ,Fintype.card_fin]
  have long (i : Fin n) (hi : i.val < m) : n-n/100 ≤ (B i ∩ A i).card := by
    have eq := card_sdiff_add_card_inter (B i) H
    rw [baseSize rk (rows i)] at eq
    have := small i hi
    simp only [A,ite_eq_right (not_le.mpr hi)]
    omega
  have lower : 99*n ≤ 100*H.card := by
    let i : Fin n := ⟨0,by omega⟩
    have li : i.val < m := by dsimp [i]; omega
    have hh := long i li
    have sub : B i ∩ A i ⊆ H := by simp [A,not_le.mpr li]
    have := card_le_card sub
    omega
  have upper : 100*H.card ≤ 101*n := by
    have a := sum_le_sum highfreq
    rw [sum_const,smul_eq_mul,← sumFrequency] at a
    have b := sum_le_sum (s:=univ) (fun i _ =>
      (card_le_card (show H ∩ B i ⊆ B i from inter_subset_right)).trans_eq (baseSize rk (rows i)))
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
    apply le_of_mul_le_mul_left _ (by omega : 0 < n)
    have c : 100*n ≤ 101*(n-n/1000) := by omega
    linarith [Nat.mul_le_mul_left H.card c]
  have active : 99*n ≤ 100*(univ.filter fun i => (B i ∩ A i).Nonempty).card := by
    have sub : I ⊆ univ.filter fun i => (B i ∩ A i).Nonempty := by
      intro i hi
      have := long i (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,card_pos.mp (by omega)⟩
    have := card_le_card sub
    omega
  have hi (x : E) (hx : x ∈ H) : n-n/100 ≤ freq (fun i => B i ∩ A i) x := by
    let W := univ.filter (fun i => x ∈ B i)
    have size : n-n/1000 ≤ W.card := highfreq x hx
    have sub : W ∩ I ⊆ univ.filter fun i => x ∈ B i ∩ A i := by
      intro i hi
      obtain ⟨hw,hr⟩ := mem_inter.mp hi
      have lt := (mem_filter.mp hr).2
      exact mem_filter.mpr ⟨mem_univ _,mem_inter.mpr
        ⟨(mem_filter.mp hw).2,by simpa [A,not_le.mpr lt] using hx⟩⟩
    have le := card_le_card sub
    have both := card_union_add_card_inter W I
    have cap : (W ∪ I).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact le_trans (by omega : n-n/100 ≤ (W ∩ I).card) le
  obtain ⟨Q,part,ok⟩ := h
  have eq (j) : (Q j).filter (fun a => label a ∉ A a.1) =
      (Q j).filter (fun a => m ≤ a.1.val ∨ label a ∉ H) := by
    apply filter_congr
    intro a _
    by_cases test : m ≤ a.1.val <;> simp [A,test]
  refine recoverFlexible ext high (by omega) rk rows A ?_ upper lower active ?_ hi
    part (fun j => (ok j).1) (fun j => (ok j).2.1) ?_ ?_
  · intro i
    unfold A
    split <;> simp
  · intro i ne
    by_cases hh : m ≤ i.val
    · simp [A,hh] at ne
    exact long i (lt_of_not_ge hh)
  · intro j
    rw [eq]
    exact (ok j).2.2.1
  · intro j
    rw [eq]
    exact (ok j).2.2.2

end RotaHighGirth.Growing
