module
public import RotaHighGirth.FSearchSolve
public import RotaHighGirth.FLocked
public import RotaHighGirth.FArrangeInterface

/-! Part F, the vacancy search for prescribed exceptional permutations.
The construction either partitions all occurrences into column bases while
separating the locked entries, or produces the obstruction for another round. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaRectangular.Capacity
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {m n t b K : ℕ}
  {B : Fin m → Finset E} {D : Fin t → Finset E} {H : Finset E}

theorem lockedProjection {A : Fin n → Finset E} {π : Fin n × Fin n → E}
    (rk : M.eRank = n) (law : RotaRectangular.RowRank n n (occRank M π))
    (rows : ∀ i, (row n i).image π = A i)
    {V : Board n n} (fit : Marked.Fit (Fixed.marked m π H) (occRank M π) V)
    (all : used V = univ) (cap : ∀ j, Marked.count (Fixed.marked m π H) (V j) ≤ n/100) :
    LockedPartition M A H m := by
  let a (p : Fin n × Fin n) : Occ n E := ⟨p.1,π p⟩
  have exactCard (S) (ind : occRank M π S = S.card) : (S.image π).card = S.card := by
    apply le_antisymm card_image_le
    have eq : rank M (S.image π) = occRank M π S := by rw [rank,coe_image];rfl
    exact ind.symm.trans_le (eq.symm.trans_le (rank_le M _))
  have inj : Function.Injective a := by
    intro p q eq
    have fst : p.1 = q.1 := congrArg Sigma.fst eq
    have labelEq : π p = π q := congrArg label eq
    have hi := exactCard (row n q.1) ((law.rows q.1).trans (row_card ..).symm)
    exact card_image_iff.mp hi (mem_row.mpr fst) (mem_row.mpr rfl) labelEq
  let Q := fun j => (V j).image a
  have part : Partition univ V := all ▸ fit.part
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · intro j z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr ⟨mem_univ _,by rw [← rows];exact mem_image_of_mem π (mem_row.mpr rfl)⟩
  · rintro ⟨i,x⟩ hx
    have mem : x ∈ (row n i).image π := by rw [rows];exact (mem_sigma.mp hx).2
    obtain ⟨p,hp,eq⟩ := mem_image.mp mem
    obtain ⟨j,hj,un⟩ := part.2 p (mem_univ _)
    have g : a p = ⟨i,x⟩ := by simp [a,eq,mem_row.mp hp]
    refine ⟨j,mem_image.mpr ⟨_,hj,g⟩,?_⟩
    intro u hu
    obtain ⟨v,hv,z⟩ := mem_image.mp hu
    exact un u (inj (z.trans g.symm) ▸ hv)
  intro j
  have filt : ((Q j).filter fun z => m ≤ z.1.val ∨ label z ∉ H) =
      (V j ∩ Fixed.marked m π H).image a := by
    ext z
    constructor
    · intro hz
      obtain ⟨h,out⟩ := mem_filter.mp hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨p,mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,out⟩⟩,rfl⟩
    intro hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hp).1,
      (mem_filter.mp (mem_inter.mp hp).2).2⟩
  have ex := exactCard (V j) (fit.ind j)
  rw [filt]
  refine ⟨?_,?_,?_,card_image_le.trans (cap j)⟩
  · intro x hx y hy same
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact congrArg a (card_image_iff.mp ex hz hw same)
  · unfold Q
    rw [image_image]
    change M.IsBase (↑((V j).image π) : Set E)
    have hr : rank M ((V j).image π) = (V j).card := by
      rw [rank,coe_image]
      exact fit.ind j
    exact (rank_indep.mp (hr.trans ex.symm)).isBase_of_eRk_ge (finite_toSet _)
      (by rw [← rankCast,hr,fit.full law all,rk])
  intro x hx y hy same
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact congrArg a (fit.separate j hz hw same)


theorem fixedEntrySearch [Fintype E]
    (dim : m+t=n) (pos : 0 < b) (wide : 1000*b ≤ n)
    (kp : 0 < K) (tk : t ≤ K) (few : t ≤ b) (smallK : K ≤ 2*b)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (ex : ∀ i, M.IsBase (D i))
    (girth : ∀ X : Finset E, X.card + K ≤ n → rank M X = X.card)
    (small : ∀ i, (B i \ H).card ≤ b) (rare : ∀ x ∉ H, freq B x + 30*b ≤ n) :
    FixedSearch (n:=n) (rank M) B D K
      (LockedPartition M (fun i => Fin.append B D (Fin.cast dim.symm i)) H m) := by
  subst n
  intro X perms _col ind
  let A := Fin.append B D
  let e (i) := (Fintype.equivFinOfCardEq (α := ↥(B i))
    ((Fintype.card_coe _).trans (baseSize rk (rows i)))).symm
  let Y (i : Fin m) (j : Fin (m+t)) := (e i j).val
  let π := fun p : Fin (m+t) × Fin (m+t) => Fin.append Y X p.1 p.2
  have fixed (i j) : π (Fin.natAdd m i,j) = X i j := by
    simp [π,Fin.append_right]
  have left (i : Fin m) : (row (m+t) (Fin.castAdd t i)).image π = B i := by
    rw [row,image_image]
    change (univ.image fun j => Fin.append Y X (Fin.castAdd t i) j) = B i
    rw [Fin.append_left]
    ext x
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (e i j).property
    intro hx
    exact mem_image.mpr ⟨(e i).symm ⟨x,hx⟩,mem_univ _,by simp [Y]⟩
  have rlabels (i) : (row (m+t) i).image π = A i := by
    induction i using Fin.addCases with
    | left i => rw [left];exact (Fin.append_left B D i).symm
    | right i =>
      rw [row,image_image]
      change (univ.image fun j => Fin.append Y X (Fin.natAdd m i) j) = Fin.append B D (Fin.natAdd m i)
      rw [Fin.append_right,Fin.append_right]
      exact (perms i).2
  have bases (i) : M.IsBase (Set.range fun k => π (i,k)) := by
    have h := congrArg (fun S : Finset E => (S : Set E)) (rlabels i)
    change (↑((row (m+t) i).image π) : Set E) = ↑(A i) at h
    rw [row,coe_image,coe_image,coe_univ,Set.image_image,Set.image_univ] at h
    rw [h]
    unfold A
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left];exact rows i
    | right i => rw [Fin.append_right];exact ex i
  have law := RotaRectangular.rankOfRows M π (by omega) rk bases
  have labels : RankLaw (rank M) := by
    have eq : rank M = occRank M id := by
      funext S
      simp [rank,occRank]
    rw [eq]
    exact occRank_law M id
  have pull (S) : occRank M π S = rank M (S.image π) := by rw [rank,coe_image];rfl
  rcases Fixed.solve (Fixed.naturalSplit m t) pos wide kp tk few smallK law labels pull left
      X (fun i => (perms i).1) fixed ind girth small rare with ⟨V,fit,all,cap⟩|fail
  · exact Or.inl (lockedProjection rk law rlabels fit all cap)
  exact Or.inr fail

end RotaHighGirth.Growing
