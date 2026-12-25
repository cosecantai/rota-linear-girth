module

public import RotaHighGirth.GrowingFifth
public import RotaHighGirth.GrowingLift

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

/-- The girth and frequency tests are on parallel classes among used elements.
Each such class is identified by its singleton closure. The output lists the
actual entries of the input rows, including their original representatives. -/
theorem simplifiedGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard)
    (hk : 1 ≤ k) (scale : 24*k*k ≤ n) (large : 10000*k ≤ n) (floor : 24000 ≤ n)
    (small : 100*(((univ.biUnion B).image (fun e => M.closure {e})).filter fun c =>
      9*n < 20*(univ.filter fun i => c ∈ (B i).image (fun e => M.closure {e})).card).card ≤ n) :
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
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
  let H := V.filter fun e => 9*n < 20*freq A e
  have card : 100*H.card ≤ n := by
    have cover : H.image c ⊆ (U.image c).filter (fun d =>
        9*n < 20*(univ.filter fun i => d ∈ (B i).image c).card) := by
      intro d hd
      obtain ⟨e,he,rfl⟩ := mem_image.mp hd
      obtain ⟨hv,hf⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_image_of_mem _ ((fixed e hv).1),hf.trans_le ?_⟩
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro i hi
      obtain ⟨ui,ai⟩ := mem_filter.mp hi
      obtain ⟨x,hx,hp⟩ := mem_image.mp ai
      exact mem_filter.mpr ⟨ui,mem_image.mpr
        ⟨x,hx,(rep x (sub i x hx)).2.symm.trans (congrArg c hp)⟩⟩
    have hi : Set.InjOn c (H : Set E) := inj.mono (coe_subset.mpr (filter_subset _ _))
    rw [← card_image_iff.mpr hi]
    exact (Nat.mul_le_mul_left 100 (card_le_card cover)).trans small
  obtain ⟨G,pg,base⟩ := lift (overlap nr nb hg hk scale large floor card)
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
