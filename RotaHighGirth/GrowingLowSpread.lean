module
public import RotaHighGirth.GrowingExceptional
public import RotaHighGirth.GrowingReference

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H T W G Y : Finset E} {X : Finset (Fin n)} {i₀ : Fin n} {b : ℕ}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

/-- Low mean distance, with no constraint on the worst row. -/
theorem lowSpread (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (floor : 1000000 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (U : Finset E) (size : U.card ≤ n)
    (pos : 1 ≤ b) (le : b ≤ n) (power : 4*n*n ≤ 2^(100*b))
    (scale : 10^12*(b:ℝ)*(k+1)*Real.log n ≤ n)
    (cost : (∑ i, (B i \ U).card) ≤ b*(b*(k+1))) : Full M B := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨D,sub,_,sz⟩ := exists_subsuperset_card_eq (show U ⊆ U ∪ B i from subset_union_left)
    size ((baseSize rk (rows i)).symm.trans_le (card_le_card subset_union_right))
  have total : (∑ j, (B j \ D).card) ≤ b*(b*(k+1)) :=
    (sum_le_sum fun j _ => card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)).trans cost
  by_cases far : ∃ j, 2*10^8*(b*(k+1)) ≤ (B j \ D).card
  · obtain ⟨j,hj⟩ := far
    obtain ⟨H,T,W,Y,X,h⟩ := exceptionalData rk rows hg sz j b pos power total hj
    exact h.full ext large rk rows hg
  push Not at far
  let d := 2*10^8*(b*(k+1))
  let a := b*(k+1)
  let m := 400*(d+100*a)
  have nn : 0 < n := by omega
  have hm : 0 < m := by unfold m d a; positivity
  have lim : 12*Real.log n/n ≤ 1/(m:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ln := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast nn)
    have aux : 0 ≤ (b:ℝ)*(k+1)*Real.log n := by positivity
    unfold m d a
    push_cast
    linarith
  have pay : 400*(n*d+100*(∑ j, (B j \ D).card)) ≤ n*m := by
    have t : (∑ j, (B j \ D).card) ≤ n*a := total.trans (Nat.mul_le_mul_right _ le)
    calc
      _ ≤ 400*(n*d+100*(n*a)) := by omega
      _ = _ := by unfold m; ring
  exact concentrated ext large floor hm lim rk rows D sz (fun j => (far j).le) pay

/-- Reduction to one representative per used parallel class, carrying a
bound on the number of departures from any given family of classes. -/
theorem representativeCost (nn : 0 < n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard)
    (K : Finset (Set E)) :
    ∃ (N : Matroid E) (A : Fin n → Finset E) (H : Finset E), N.eRank = n ∧
      (∀ i, N.IsBase (A i)) ∧ Girth N n k ∧ H.card ≤ K.card ∧
      (∀ i, (A i \ H).card ≤ ((B i).image (fun x => M.closure {x}) \ K).card) ∧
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
  have inc : (V : Set E) ⊆ (U : Set E) := fun e he => (fixed e he).1
  have inj : Set.InjOn c (V : Set E) := by
    intro e he d hd eq
    exact (fixed _ he).2.symm.trans ((congrArg r eq).trans (fixed _ hd).2)
  have hg : Girth N n k := by
    intro C hc
    obtain ⟨circ,cc⟩ := (restrict_isCircuit_iff (inc.trans ground)).mp hc
    exact girth C (cc.trans inc) (inj.mono cc) circ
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
  exact ⟨N,A,H,nr,nb,hg,size,comp,lift⟩

/-- Part I, with all numerical assumptions explicit except for the
uniform rank threshold from the tripartite decomposition theorem. -/
theorem lowSpreadGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ {E : Type*} [DecidableEq E]
    (M : Matroid E) (B : Fin n → Finset E) (K : Finset (Set E)) (k b : ℕ),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    K.card ≤ n → 1 ≤ b → b ≤ n → 4*n*n ≤ 2^(100*b) →
    10^12*(b:ℝ)*(k+1)*Real.log n ≤ n →
    (∑ i, ((B i).image (fun x => M.closure {x}) \ K).card) ≤ b*(b*(k+1)) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨max (2*N) 1000000,?_⟩
  intro n large E inst M B K k b rk rows hg sz pos le power scale cost
  obtain ⟨P,A,H,nr,nb,girth,size,comp,lift⟩ := representativeCost (by omega) rk rows hg K
  obtain ⟨G,pg,base⟩ := lift (lowSpread ext (by omega) (by omega) nr nb girth H
    (size.trans sz) pos le power scale ((sum_le_sum fun i _ => comp i).trans cost))
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
