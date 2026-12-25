module

public import RotaHighGirth.Capacity

/-! Part B, exchange with exclusions. A minimal tight set for the two
permission sets supplies an element whose movement does not break Hall.
This proof does not need to choose a directed cycle. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular
namespace RotaHighGirth.Exclusions

variable {E : Type*} [DecidableEq E] [Fintype E] {μ : Finset E → ℕ}
  {A B F D L R U V : Finset E} {r : ℕ} {x : E}

def cost (μ : Finset E → ℕ) (L R U : Finset E) := μ (U ∩ L) + μ (U ∩ R)

omit [Fintype E] in
/-- Compare the modified permission on the smaller and larger sets. -/
theorem restrict (law : RankLaw μ) (V U L R : Finset E) (x : E) (hx : x ∈ U) :
    cost μ (L.erase x) R (V ∩ U) + cost μ L R (V ∪ U) ≤
      cost μ (L.erase x) R V + cost μ L R U := by
  have a := law.sub (V ∩ L.erase x) (U ∩ L)
  have b := law.sub (V ∩ R) (U ∩ R)
  have small := law.mono (show V ∩ U ∩ L.erase x ⊆ (V ∩ L.erase x) ∩ (U ∩ L) from by
    intro y hy
    simp only [mem_inter,mem_erase] at *
    tauto)
  have big : μ ((V ∪ U) ∩ L) ≤ μ ((V ∩ L.erase x) ∪ (U ∩ L)) := by
    apply law.mono
    intro y hy
    obtain ⟨h,hL⟩ := mem_inter.mp hy
    by_cases eq : y = x
    · exact mem_union_right _ (mem_inter.mpr ⟨eq.symm ▸ hx,hL⟩)
    rcases mem_union.mp h with hv|hu
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_erase.mpr ⟨eq,hL⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hu,hL⟩)
  have b₁ : V ∩ R ∩ (U ∩ R) = V ∩ U ∩ R := by ext; simp
  have b₂ : (V ∩ R) ∪ (U ∩ R) = (V ∪ U) ∩ R := by ext; simp; tauto
  rw [b₁,b₂] at b
  unfold cost
  omega

omit [Fintype E] in
theorem removeOne (law : RankLaw μ) (U L R : Finset E) (x : E) :
    cost μ L R U ≤ cost μ (L.erase x) R U + 1 := by
  have sub := law.sub {x} (U ∩ L.erase x)
  rw [singleton_union] at sub
  have up := law.mono (show U ∩ L ⊆ insert x (U ∩ L.erase x) from by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    by_cases eq : y = x
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert_of_mem (mem_inter.mpr ⟨a,mem_erase.mpr ⟨eq,b⟩⟩))
  have one := law.bound {x}
  rw [card_singleton] at one
  unfold cost
  omega

/-- Forcing x to leave L cannot produce a deficient set. Any deficiency
would restrict to the minimal tight set and persist on removing x. -/
theorem force (law : RankLaw μ) (hall : ∀ T ⊆ D, T.card ≤ cost μ L R T)
    (sub : U ⊆ D) (tight : U.card = cost μ L R U)
    (small : ∀ T ⊆ D, T.card = cost μ L R T → ¬ T ⊆ cl μ F → U.card ≤ T.card)
    (hx : x ∈ U) (out : x ∉ cl μ F) (other : ¬ U.erase x ⊆ cl μ F)
    (V : Finset E) (hv : V ⊆ D) : V.card ≤ cost μ (L.erase x) R V := by
  by_contra! bad
  have hxv : x ∈ V := by
    by_contra h
    have eq : V ∩ L.erase x = V ∩ L := by
      ext y
      by_cases hy : y = x
      · simp [hy,h]
      simp [hy]
    apply bad.not_ge
    unfold cost
    rw [eq]
    exact hall V hv
  have vsmall := hall (V ∪ U) (union_subset hv sub)
  have sv : V ∩ U ⊆ D := inter_subset_right.trans sub
  have restricted : cost μ (L.erase x) R (V ∩ U) < (V ∩ U).card := by
    have := restrict law V U L R x hx
    have := card_union_add_card_inter V U
    omega
  have vtight : (V ∩ U).card = cost μ L R (V ∩ U) := by
    have := hall _ sv
    have := removeOne law (V ∩ U) L R x
    omega
  have eq := eq_of_subset_of_card_le inter_subset_right
    (small _ sv vtight (fun h => out (h (mem_inter.mpr ⟨hxv,hx⟩))))
  rw [eq] at restricted
  have sub' := (erase_subset x U).trans sub
  have tight' : (U.erase x).card = cost μ L R (U.erase x) := by
    have le := hall _ sub'
    have left : (U.erase x) ∩ L = U ∩ L.erase x := by ext; simp; tauto
    have right := law.mono (show U.erase x ∩ R ⊆ U ∩ R from
      inter_subset_inter_right (erase_subset ..))
    have := card_erase_add_one hx
    unfold cost at *
    rw [left] at le ⊢
    omega
  exact (card_erase_lt_of_mem hx).not_ge (small _ sub' tight' other)

/-- Every tight set that escapes the forbidden flat has an escaping
element on either side. -/
theorem escapes (law : RankLaw μ) (ha : μ A = A.card)
    (inside : A ⊆ L) (allow : D \ F ⊆ L)
    (sub : U ⊆ D) (tight : μ (U ∩ L) = (U ∩ A).card)
    (out : ¬ U ⊆ cl μ F) : ∃ x ∈ U ∩ A, x ∉ cl μ F := by
  by_contra! bad
  apply out
  intro y hy
  by_cases mem : y ∈ F
  · exact cl_contains _ _ mem
  have held : y ∈ U ∩ L := mem_inter.mpr ⟨hy,allow (mem_sdiff.mpr ⟨sub hy,mem⟩)⟩
  have small : U ∩ A ⊆ U ∩ L := inter_subset_inter_left inside
  have span : y ∈ cl μ (U ∩ A) := by
    apply mem_cl.mpr
    refine le_antisymm ?_ (law.mono (subset_insert ..))
    rw [indepSubset law ha inter_subset_right,← tight]
    exact law.mono (insert_subset held small)
  have large := cl_mono law (show U ∩ A ⊆ cl μ F from fun e he => bad e he) span
  rwa [cl_idem law] at large

set_option maxHeartbeats 600000 in
/-- Two disjoint bases can trade nonempty equally sized subsets outside
any forbidden set of deficient rank. -/
theorem exchangeDisjoint (law : RankLaw μ) (top : ∀ T, μ T ≤ r)
    (ha : μ A = r) (hb : μ B = r) (ca : A.card = r) (cb : B.card = r)
    (dis : Disjoint A B) (defect : μ F < r) :
    ∃ X ⊆ A \ F, ∃ Y ⊆ B \ F, 0 < X.card ∧ X.card = Y.card ∧
      μ ((A \ X) ∪ Y) = r ∧ μ ((B \ Y) ∪ X) = r := by
  classical
  let D := A ∪ B
  let L := A ∪ (B \ F)
  let R := B ∪ (A \ F)
  have left : A ⊆ L := subset_union_left
  have right : B ⊆ R := subset_union_left
  have size : D.card = r+r := by unfold D; rw [card_union_of_disjoint dis,ca,cb]
  have counts (U : Finset E) (sub : U ⊆ D) :
      U.card = (U ∩ A).card + (U ∩ B).card := by
    rw [← card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.mpr sub]
  have l (T : Finset E) : (T ∩ A).card ≤ μ (T ∩ L) := by
    rw [← indepSubset law (ha.trans ca.symm) inter_subset_right]
    exact law.mono (inter_subset_inter_left left)
  have g (T : Finset E) : (T ∩ B).card ≤ μ (T ∩ R) := by
    rw [← indepSubset law (hb.trans cb.symm) inter_subset_right]
    exact law.mono (inter_subset_inter_left right)
  have hall (T) (sub : T ⊆ D) : T.card ≤ cost μ L R T := by
    rw [counts T sub]
    exact Nat.add_le_add (l T) (g T)
  let S := D.powerset.filter fun T => T.card = cost μ L R T ∧ ¬ T ⊆ cl μ F
  have mem : D ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,le_antisymm (hall _ Subset.rfl) ?_,?_⟩
    · rw [size]
      exact Nat.add_le_add (top _) (top _)
    · intro bad
      have h := law.mono (show A ⊆ cl μ F from subset_union_left.trans bad)
      rw [ha,cl_rank law] at h
      omega
  obtain ⟨U,mem,least⟩ := exists_min_image S card ⟨D,mem⟩
  obtain ⟨sub,tight,out⟩ := mem_filter.mp mem
  have inc := mem_powerset.mp sub
  have el : μ (U ∩ L) = (U ∩ A).card := by
    unfold cost at tight
    have := counts U inc
    have := l U
    have := g U
    omega
  have er : μ (U ∩ R) = (U ∩ B).card := by
    unfold cost at tight
    have := counts U inc
    omega
  have al : D \ F ⊆ L := by intro e; simp [D,L]; tauto
  have ar : D \ F ⊆ R := by intro e; simp [D,R]; tauto
  obtain ⟨x,hx,no⟩ := escapes law (ha.trans ca.symm) left al inc el out
  obtain ⟨y,hy,ny⟩ := escapes law (hb.trans cb.symm) right ar inc er out
  obtain ⟨xu,xa⟩ := mem_inter.mp hx
  obtain ⟨yu,yb⟩ := mem_inter.mp hy
  have ne : y ≠ x := by rintro rfl; exact disjoint_left.mp dis xa yb
  have fh := force law hall inc tight
    (fun T s e t => least T (mem_filter.mpr ⟨mem_powerset.mpr s,e,t⟩)) xu no
    (fun h => ny (h (mem_erase.mpr ⟨ne,yu⟩)))
  let perms (b : Bool) := if b then L.erase x else R
  have permsSub (b) : perms b ⊆ D := by
    cases b
    · exact union_subset subset_union_right (sdiff_subset.trans subset_union_left)
    · exact (erase_subset ..).trans (union_subset subset_union_left (sdiff_subset.trans subset_union_right))
  obtain ⟨Q,part,allowed,ind⟩ := select D perms (fun _ => μ) (fun _ => law) permsSub
    (fun T sub => by rw [Fintype.sum_bool]; exact fh T sub)
  have eq := part.sum_card
  rw [Fintype.sum_bool,size,← ind,← ind] at eq
  have a := top (Q true)
  have b := top (Q false)
  have unique (z) (h : z ∈ Q true) (h' : z ∈ Q false) : False := by
    obtain ⟨j,_,uniq⟩ := part.2 z (part.1 true h)
    exact Bool.noConfusion ((uniq true h).trans (uniq false h').symm)
  have fill (z) (h : z ∈ D) : z ∈ Q true ∨ z ∈ Q false := by
    obtain ⟨j,hj,_⟩ := part.2 z h
    cases j
    · exact Or.inr hj
    · exact Or.inl hj
  have stayA : A \ Q true ⊆ A \ F := by
    intro z hz
    obtain ⟨za,n⟩ := mem_sdiff.mp hz
    have h : z ∈ R := allowed false ((fill _ (mem_union_left _ za)).resolve_left n)
    exact (mem_union.mp h).resolve_left (disjoint_left.mp dis za)
  have stayB : B \ Q false ⊆ B \ F := by
    intro z hz
    obtain ⟨zb,n⟩ := mem_sdiff.mp hz
    have h : z ∈ L.erase x := allowed true ((fill _ (mem_union_right _ zb)).resolve_right n)
    exact (mem_union.mp (mem_erase.mp h).2).resolve_left (disjoint_left.mp dis.symm zb)
  have qt : (A \ (A \ Q true)) ∪ (B \ Q false) = Q true := by
    ext z
    have p : z ∈ Q true → z ∈ A ∪ B := fun e => part.1 true e
    have d : z ∈ A ∪ B → z ∈ Q true ∨ z ∈ Q false := fill z
    have q := unique z
    clear * - p q d
    simp only [mem_union, mem_sdiff] at *
    tauto
  have qf : (B \ (B \ Q false)) ∪ (A \ Q true) = Q false := by
    ext z
    have p : z ∈ Q false → z ∈ A ∪ B := fun e => part.1 false e
    have d : z ∈ A ∪ B → z ∈ Q true ∨ z ∈ Q false := fill z
    have q := unique z
    clear * - p q d
    simp only [mem_union, mem_sdiff] at *
    tauto
  refine ⟨_,stayA,_,stayB,card_pos.mpr ⟨x,mem_sdiff.mpr ⟨xa,?_⟩⟩,?_,?_,?_⟩
  · intro h
    exact (mem_erase.mp (show x ∈ L.erase x from allowed true h)).1 rfl
  · have ct := ind true
    have cc := congrArg Finset.card qt
    rw [card_union_of_disjoint (dis.mono sdiff_subset sdiff_subset)] at cc
    have e := card_sdiff_add_card_eq_card (show A \ Q true ⊆ A from sdiff_subset)
    omega
  · rw [qt]; omega
  · rw [qf]; omega

omit [Fintype E] in
theorem contractLaw (law : RankLaw μ) (I : Finset E) :
    RankLaw (fun T => μ (I ∪ T) - μ I) := by
  constructor
  · intro T
    have := law.sub I T
    have := law.bound T
    omega
  · intro S T sub
    exact Nat.sub_le_sub_right (law.mono (union_subset_union_right sub)) _
  · intro S T
    have h := law.sub (I ∪ S) (I ∪ T)
    rw [← union_inter_distrib_left,
      show (I ∪ S) ∪ (I ∪ T) = I ∪ (S ∪ T) by ext; simp; tauto] at h
    have := law.mono (show I ⊆ I ∪ (S ∩ T) from subset_union_left)
    have := law.mono (show I ⊆ I ∪ (S ∪ T) from subset_union_left)
    omega

omit [Fintype E] in
theorem restore {I X Y : Finset E} (sub : I ⊆ A)
    (hx : X ⊆ (A \ I) \ F) :
    I ∪ (((A \ I) \ X) ∪ Y) = (A \ X) ∪ Y := by
  ext e
  have a : e ∈ I → e ∈ A := fun he => sub he
  have x : e ∈ X → e ∉ I := fun he => (mem_sdiff.mp (mem_sdiff.mp (hx he)).1).2
  simp only [mem_union, mem_sdiff]
  tauto

/-- Part B, exchange with exclusions. Common elements must stay put.
The forbidden set F contains them and can include any other exclusions. -/
theorem exchange (law : RankLaw μ) (top : ∀ T, μ T ≤ r)
    (ha : μ A = r) (hb : μ B = r) (ca : A.card = r) (cb : B.card = r)
    (fix : A ∩ B ⊆ F) (defect : μ F < r) :
    ∃ X ⊆ A \ F, ∃ Y ⊆ B \ F, 0 < X.card ∧ X.card = Y.card ∧
      μ ((A \ X) ∪ Y) = r ∧ μ ((B \ Y) ∪ X) = r := by
  let I := A ∩ B
  let ν (T : Finset E) := μ (I ∪ T) - μ I
  have ia : I ⊆ A := inter_subset_left
  have ib : I ⊆ B := inter_subset_right
  have ci : μ I = I.card := indepSubset law (ha.trans ca.symm) ia
  have small : μ I < r := (law.mono fix).trans_lt defect
  have dis : Disjoint (A \ I) (B \ I) := disjoint_left.mpr fun e ea eb =>
    (mem_sdiff.mp ea).2 (mem_inter.mpr ⟨(mem_sdiff.mp ea).1,(mem_sdiff.mp eb).1⟩)
  obtain ⟨X,hx,Y,hy,pos,eq,ra,rb⟩ := exchangeDisjoint
    (μ := ν) (F := F) (r := r - μ I) (contractLaw law I)
    (fun T => Nat.sub_le_sub_right (top _) _)
    (by unfold ν; rw [union_sdiff_of_subset ia,ha])
    (by unfold ν; rw [union_sdiff_of_subset ib,hb])
    (by rw [card_sdiff_of_subset ia,ca,ci]) (by rw [card_sdiff_of_subset ib,cb,ci])
    dis (by unfold ν; rw [union_eq_right.mpr fix]; omega)
  refine ⟨X,?_,Y,?_,pos,eq,?_,?_⟩
  · exact fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (hx he)).1).1,
      (mem_sdiff.mp (hx he)).2⟩
  · exact fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (hy he)).1).1,
      (mem_sdiff.mp (hy he)).2⟩
  · unfold ν at ra
    rw [restore ia hx] at ra
    omega
  · unfold ν at rb
    rw [restore ib hy] at rb
    omega

omit [Fintype E] in
theorem baseFromRank (M : Matroid E) (rank : M.eRank = r)
    (hr : occRank M id A = r) (sz : A.card ≤ r) : M.IsBase (A : Set E) := by
  have h := occRank_cast M id A
  rw [Set.image_id,hr] at h
  have eq : M.eRk A = (A : Set E).encard := by
    refine le_antisymm (M.eRk_le_encard _) ?_
    rw [← h,Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast sz
  exact ((Matroid.indep_iff_eRk_eq_encard_of_finite A.finite_toSet).mpr eq).isBase_of_eRk_ge
    A.finite_toSet (by rw [rank,← h])

/-- The exchange lemma in terms of allowed subsets P and Q on a finite matroid. -/
theorem exchangeAllowed (M : Matroid E) (rank : M.eRank = r)
    (baseA : M.IsBase (A : Set E)) (baseB : M.IsBase (B : Set E))
    (P Q : Finset E) (fixed : A ∩ B ⊆ (A \ P) ∪ (B \ Q))
    (defect : M.eRk (↑((A \ P) ∪ (B \ Q)) : Set E) < r) :
    ∃ X ⊆ A ∩ P, ∃ Y ⊆ B ∩ Q, 0 < X.card ∧ X.card = Y.card ∧
      M.IsBase (↑((A \ X) ∪ Y) : Set E) ∧ M.IsBase (↑((B \ Y) ∪ X) : Set E) := by
  have ca : A.card = r := by
    have h := baseA.encard_eq_eRank
    rw [rank,Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have cb : B.card = r := by
    have h := baseB.encard_eq_eRank
    rw [rank,Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have top (T : Finset E) : occRank M id T ≤ r := by
    have h := M.eRk_le_eRank (id '' (T : Set E))
    rw [rank,← occRank_cast] at h
    exact_mod_cast h
  have ord (T : Finset E) (h : M.IsBase (T : Set E)) : occRank M id T = r := by
    have e := occRank_cast M id T
    rw [Set.image_id,h.eRk_eq_eRank,rank] at e
    exact_mod_cast e
  have low : occRank M id ((A \ P) ∪ (B \ Q)) < r := by
    have h := occRank_cast M id ((A \ P) ∪ (B \ Q))
    rw [Set.image_id] at h
    exact_mod_cast h.trans_lt defect
  obtain ⟨X,hx,Y,hy,pos,eq,left,right⟩ :=
    exchange (occRank_law M id) top (ord A baseA) (ord B baseB) ca cb fixed low
  refine ⟨X,?_,Y,?_,pos,eq,baseFromRank M rank left ?_,baseFromRank M rank right ?_⟩
  · intro e he
    obtain ⟨ha,hn⟩ := mem_sdiff.mp (hx he)
    exact mem_inter.mpr ⟨ha,by_contra fun bad => hn (mem_union_left _ (mem_sdiff.mpr ⟨ha,bad⟩))⟩
  · intro e he
    obtain ⟨hb,hn⟩ := mem_sdiff.mp (hy he)
    exact mem_inter.mpr ⟨hb,by_contra fun bad => hn (mem_union_right _ (mem_sdiff.mpr ⟨hb,bad⟩))⟩
  · apply (card_union_le ..).trans
    rw [← eq,card_sdiff_add_card_eq_card (hx.trans sdiff_subset),ca]
  · apply (card_union_le ..).trans
    rw [eq,card_sdiff_add_card_eq_card (hy.trans sdiff_subset),cb]

end RotaHighGirth.Exclusions
