module
public import RotaHighGirth.GrowingMarkedRegular
public import RotaHighGirth.GrowingConcentrated
public import RotaHighGirth.GrowingExact
public import RotaHighGirth.MarkedBases

/-! Part F with no exceptional rows. The placement bound holds for
a linear number of infrequent entries per row and requires no girth hypothesis. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess RotaRectangular.Capacity
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}

theorem regularRange (ext : TriangleThreshold N) (high : 2*N ≤ n) (large : 1000000 ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (highfreq : ∀ x ∈ H, n-n/101 ≤ freq B x)
    (small : ∀ i, 200*(B i \ H).card ≤ n) : Full M B := by
  have upper : 100*H.card ≤ 101*n := by
    have a := sum_le_sum highfreq
    rw [sum_const,smul_eq_mul,← sumFrequency] at a
    have b := sum_le_sum (s:=univ) (fun i _ =>
      (card_le_card (show H ∩ B i ⊆ B i from inter_subset_right)).trans_eq (baseSize rk (rows i)))
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
    apply le_of_mul_le_mul_left _ (by omega : 0 < n)
    have c : 100*n ≤ 101*(n-n/101) := by omega
    linarith [Nat.mul_le_mul_left H.card c]
  have lower : 99*n ≤ 100*H.card := by
    let i : Fin n := ⟨0,by omega⟩
    have eq := card_sdiff_add_card_inter (B i) H
    rw [baseSize rk (rows i)] at eq
    have := small i
    have := card_le_card (show B i ∩ H ⊆ H from inter_subset_right)
    omega
  exact regularGrid ext high large rk rows upper lower
    (fun x hx => by have := highfreq x hx; omega) small

theorem nearReference (ext : TriangleThreshold N) (high : 2*N ≤ n) (large : 1000000 ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (U : Finset E) (size : U.card = n)
    (limit : ∀ i, 20200*(B i \ U).card ≤ n) : Full M B := by
  let H := U.filter (fun x => n-n/100 ≤ freq B x)
  have sz : H.card + (U \ H).card = n := by
    rw [add_comm,card_sdiff_add_card_eq_card (filter_subset _ _),size]
  have gap : n*(U \ H).card ≤ 100*(∑ i, (B i \ U).card) :=
    missingCommon (fun i => baseSize rk (rows i)) U size
  have cost := sum_le_sum (s:=univ) (fun i _ => limit i)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at cost
  have few : 20200*(U \ H).card ≤ 100*n := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < n)
    linarith
  refine regularGrid ext high large rk rows (H:=H) (by omega) (by omega)
    (fun _ hx => (mem_filter.mp hx).2) ?_
  intro i
  have sub : B i \ H ⊆ (B i \ U) ∪ (U \ H) := by
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    by_cases u : x ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨u,out⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem,u⟩)
  have le := (card_le_card sub).trans (card_union_le ..)
  have := limit i
  omega

theorem everyRowGrid :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {E : Type*} [DecidableEq E] (M : Matroid E)
      (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    ((∃ H, (∀ x ∈ H, n-n/101 ≤ freq B x) ∧ ∀ i, 200*(B i \ H).card ≤ n) ∨
      (∃ U : Finset E, U.card = n ∧ ∀ i, 20200*(B i \ U).card ≤ n)) →
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨max (2*N) 1000000,?_⟩
  intro n hn E inst M B rk rows test
  have full : Full M B := by
    rcases test with ⟨H,highfreq,small⟩ | ⟨U,size,limit⟩
    · exact regularRange ext (by omega) (by omega) rk rows highfreq small
    exact nearReference ext (by omega) (by omega) rk rows U size limit
  obtain ⟨G,proper,bases⟩ := full
  refine ⟨G,fun i => ⟨?_,proper.rows i⟩,fun j => ⟨proper.injective j,bases j⟩⟩
  apply Set.injOn_univ.mp
  rw [← coe_univ]
  apply card_image_iff.mp
  rw [proper.rows,baseSize rk (rows i),card_univ,Fintype.card_fin]


theorem regularClasses (nn : 0 < n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (K : Finset (Set E)) :
    ∃ (N : Matroid E) (A : Fin n → Finset E) (H : Finset E), N.eRank = n ∧
      (∀ i, N.IsBase (A i)) ∧ H.card ≤ K.card ∧
      (∀ i, (A i \ H).card ≤ ((B i).image (fun x => M.closure {x}) \ K).card) ∧
      (∀ x ∈ H, M.closure {x} ∈ K ∧ freq A x =
        freq (fun i => (B i).image (fun x => M.closure {x})) (M.closure {x})) ∧
      (Full N A → Full M B) := by
  let U := univ.biUnion B
  let c (e : E) := M.closure {e}
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < (B ⟨0,by omega⟩).card by rw [baseSize rk (rows _)]; omega)
  let : Nonempty E := ⟨z⟩
  let r := Function.invFunOn c (U : Set E)
  let p (e : E) := r (c e)
  have rep (e : E) (he : e ∈ U) : p e ∈ U ∧ c (p e) = c e :=
    Function.invFunOn_pos (f := c) (s := (U : Set E)) ⟨e,he,rfl⟩
  have ground : (U : Set E) ⊆ M.E := by
    intro e he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    exact (rows i).subset_ground h
  have self (e : E) (he : e ∈ U) : e ∈ c e :=
    M.subset_closure _ (Set.singleton_subset_iff.mpr (ground he)) (Set.mem_singleton _)
  have parallel (e : E) (he : e ∈ U) : p e ∈ M.closure {e} ∧ e ∈ M.closure {p e} := by
    obtain ⟨mem,eq⟩ := rep e he
    change p e ∈ c e ∧ e ∈ c (p e)
    exact ⟨eq ▸ self _ mem,eq.symm ▸ self _ he⟩
  let A (i : Fin n) := (B i).image p
  let V := univ.biUnion A
  let N := M ↾ (↑V : Set E)
  obtain ⟨nr,nb,lift⟩ := liftRepresentatives rk rows p parallel
  have sub (i : Fin n) (e : E) (he : e ∈ B i) : e ∈ U :=
    mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have fixed (e : E) (he : e ∈ V) : e ∈ U ∧ r (c e) = e := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨mem,eq⟩ := rep x (sub i x hx)
    exact ⟨mem,congrArg r eq⟩
  have inj : Set.InjOn c (V : Set E) := by
    intro e he d hd eq
    exact (fixed _ he).2.symm.trans ((congrArg r eq).trans (fixed _ hd).2)
  let H := V.filter fun e => c e ∈ K
  have vh : H ⊆ V := filter_subset _ _
  have av (i : Fin n) : A i ⊆ V := subset_biUnion_of_mem _ (mem_univ i)
  have iff_mem (e : E) (he : e ∈ V) (i : Fin n) : e ∈ A i ↔ c e ∈ (B i).image c := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨x,hx,(rep x (sub i x hx)).2.symm⟩
    intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x,hx,(congrArg r eq).trans (fixed e he).2⟩
  have size : H.card ≤ K.card := by
    rw [← card_image_iff.mpr (inj.mono (coe_subset.mpr vh))]
    exact card_le_card fun _ hx => by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp he).2
  have comp (i : Fin n) : (A i \ H).card ≤ ((B i).image c \ K).card := by
    apply card_le_card_of_injOn c
    · intro e he
      obtain ⟨ha,nh⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨(iff_mem e (av i ha) i).mp ha,
        fun hm => nh (mem_filter.mpr ⟨av i ha,hm⟩)⟩
    exact inj.mono (coe_subset.mpr (sdiff_subset.trans (av i)))
  refine ⟨N,A,H,nr,nb,size,comp,?_,lift⟩
  intro x hx
  refine ⟨(mem_filter.mp hx).2,?_⟩
  unfold freq
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact iff_mem x (vh hx) i

/-- Every regular row may have a linear number of occurrences outside the
frequent classes, or outside a common reference of at most n classes. -/
theorem noExceptionalGrid :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {E : Type*} [DecidableEq E] (M : Matroid E)
      (B : Fin n → Finset E) (K : Finset (Set E)),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (((∀ X ∈ K, n-n/101 ≤ freq (fun i => (B i).image (fun x => M.closure {x})) X) ∧
        ∀ i, 200*((B i).image (fun x => M.closure {x}) \ K).card ≤ n) ∨
      (K.card ≤ n ∧ ∀ i, 20200*((B i).image (fun x => M.closure {x}) \ K).card ≤ n)) →
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨max (2*N) 1000000,?_⟩
  intro n hn E inst M B K rk rows test
  obtain ⟨P,A,H,nr,nb,size,comp,chosen,lift⟩ := regularClasses (by omega) rk rows K
  have full : Full P A := by
    rcases test with ⟨high,small⟩ | ⟨card,limit⟩
    · apply regularRange ext (by omega) (by omega) nr nb (H:=H)
      · intro x hx
        rw [(chosen x hx).2]
        exact high _ (chosen _ hx).1
      exact fun i => (Nat.mul_le_mul_left _ (comp i)).trans (small i)
    let j : Fin n := ⟨0,by omega⟩
    obtain ⟨U,sub,_,sz⟩ := exists_subsuperset_card_eq (show H ⊆ H ∪ A j from subset_union_left)
      (size.trans card) ((baseSize nr (nb j)).symm.trans_le (card_le_card subset_union_right))
    apply nearReference ext (by omega) (by omega) nr nb U sz
    exact fun i => (Nat.mul_le_mul_left _
      ((card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)).trans (comp i))).trans (limit i)
  obtain ⟨G,pg,base⟩ := lift full
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
