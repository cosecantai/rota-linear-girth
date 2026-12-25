module

public import RotaHighGirth.GrowingSplit
public import RotaHighGirth.GrowingLift

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

/-- Apply the frequent-label argument after identifying parallel classes
on the union of the rows. All bounds on the exceptional entries are
in terms of these classes. -/
theorem denseClasses {a t : ℕ} (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard)
    (hk : 1 ≤ k) (tight : 100*a ≤ n) (room : 3*k+t ≤ 99*a) (limit : 100*(k+t) ≤ n)
    (K : Finset (Set E))
    (often : ∀ e ∈ K, n-n/100 ≤ freq (fun i => (B i).image fun x => M.closure {x}) e)
    (outside : ∀ e ∉ K, freq (fun i => (B i).image fun x => M.closure {x}) e ≤ n-n/100)
    (size : K.card = n+a)
    (few : ∀ i, ((B i).image (fun x => M.closure {x}) \ K).card ≤ n/100)
    (total : 5*(∑ i, ((B i).image (fun x => M.closure {x}) \ K).card) ≤ n*t) :
    Full M B := by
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
  have counts (e : E) (he : e ∈ V) : freq A e = freq (fun i => (B i).image c) (c e) := by
    simp only [freq,iff_mem e he]
  have cover : H.image c = K := by
    ext b
    constructor
    · intro hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp he).2
    intro hb
    have f : 0 < freq (fun i => (B i).image c) b :=
      lt_of_lt_of_le (by omega : 0 < n-n/100) (often b hb)
    obtain ⟨i,hi⟩ := card_pos.mp f
    obtain ⟨x,hx,eq⟩ := mem_image.mp (mem_filter.mp hi).2
    have cp : c (p x) = b := (rep x (sub i x hx)).2.trans eq
    exact mem_image.mpr ⟨p x,mem_filter.mpr
      ⟨av i (mem_image_of_mem _ hx),cp.symm ▸ hb⟩,cp⟩
  have sz : H.card = n+a := by
    rw [← card_image_iff.mpr (inj.mono (coe_subset.mpr vh)),cover,size]
  have common (e : E) (he : e ∈ H) : n-n/100 ≤ freq A e := by
    rw [counts e (vh he)]
    exact often _ (mem_filter.mp he).2
  have rest (e : E) (he : e ∉ H) : freq A e ≤ n-n/100 := by
    by_cases hv : e ∈ V
    · rw [counts e hv]
      exact outside _ (fun hm => he (mem_filter.mpr ⟨hv,hm⟩))
    simp [freq,show ∀ i, e ∉ A i from fun i hi => hv (av i hi)]
  have comp (i : Fin n) : (A i \ H).card ≤ ((B i).image c \ K).card := by
    apply card_le_card_of_injOn c
    · intro e he
      obtain ⟨ha,nh⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨(iff_mem e (av i ha) i).mp ha,
        fun hm => nh (mem_filter.mpr ⟨av i ha,hm⟩)⟩
    exact inj.mono (coe_subset.mpr (sdiff_subset.trans (av i)))
  exact lift (splitFrequency ext large nr nb hg hk (by omega) (coe_subset.mpr vh) sz
    tight room limit common rest (fun i => (comp i).trans (few i))
    ((Nat.mul_le_mul_left 5 (sum_le_sum fun i _ => comp i)).trans total))

end RotaHighGirth.Growing
