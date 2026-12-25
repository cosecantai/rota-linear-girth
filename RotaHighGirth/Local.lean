module

public import RotaHighGirth.Neighborhood

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n : ℕ} {M : Matroid E}
variable {B : Fin n → Finset E} {G : Fin n → Fin n → E} {u v w : Fin n}

theorem Proper.ground (pg : Proper B G) (rows : ∀ i, M.IsBase (B i)) (u : Fin n) :
    (↑(cols G u) : Set E) ⊆ M.E := by
  intro e he
  obtain ⟨i,-,rfl⟩ := mem_image.mp he
  apply (rows i).subset_ground
  change G u i ∈ B i
  rw [← pg.rows i]
  exact mem_image_of_mem _ (mem_univ u)

/-- All active pairs, indexed by their incoming label. -/
structure Targets (M : Matroid E) (A C : Fin n → E) where
  J : Finset E
  z : E → E
  Q : E → Finset (Fin n)
  inj : Set.InjOn z J
  path : ∀ c ∈ J, Path A C (Q c) (z c) c
  connected : ∀ c ∈ J, ∀ j, j ∈ Q c ↔ ∃ i, C i = c ∧
    Relation.ReflTransGen (fun u v => A u = C v) i j
  disj : (J : Set E).PairwiseDisjoint Q
  ind : ∀ c ∈ J, M.Indep ((labels A).erase (z c))
  out : ∀ c ∈ J, c ∉ M.closure (labels A)
  active : ((labels C).filter fun c => c ∉ M.closure (labels A)).card ≤ J.card+1

theorem targets (pg : Proper B G) (rows : ∀ i, M.IsBase (B i)) (hg : HighGirth M n)
    (dep : M.Dep (cols G u)) (near : Near M (cols G u)) (v : Fin n) :
    Nonempty (Targets M (G u) (G v)) := by
  obtain ⟨z,Q,path,inj,disj,reach⟩ := pathsFrom (pg.injective v) (pg.injective u)
  let W := (cols G v).filter fun c => c ∉ M.closure (cols G u)
  let T := W.filter fun c => Essential M (cols G u) (z c)
  have sub : W ⊆ cols G v \ cols G u := by
    intro c hc
    have h := mem_filter.mp hc
    exact mem_sdiff.mpr ⟨h.1,fun k => h.2 (M.subset_closure _ (pg.ground rows u) k)⟩
  have ex := essentialBound hg dep T z
    (inj.mono (coe_subset.mpr ((filter_subset _ _).trans sub))) (fun _ h => (mem_filter.mp h).2)
  have small : T.card ≤ 1 := by
    rw [pg.size] at ex
    omega
  have sub' : W \ T ⊆ cols G v \ cols G u := sdiff_subset.trans sub
  refine ⟨⟨W \ T,z,Q,inj.mono (coe_subset.mpr sub'), fun c h => (path c (sub' h)).symm,
    fun c _ => reach c,
    ?_,?_,fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2,?_⟩⟩
  · exact fun _ a _ b he => disj (sub' a) (sub' b) he
  · intro c h
    exact near.delete (mem_sdiff.mp (path c (sub' h)).symm.mem).1
      (fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩))
  · exact (card_le_card_sdiff_add_card (t := T) (s := W)).trans (Nat.add_le_add_left small _)

/-- A family represented by actual paths of a locally minimizing grid. -/
structure Fitted (F : Active M n) (B : Fin n → Finset E) (G : Fin n → Fin n → E)
    (u v : Fin n) (d : ℕ) : Prop where
  cheap : Local M B G d
  first : F.A = cols G u
  second : F.B = cols G v
  dep : M.Dep F.A
  path : ∀ i ∈ F.I, Path (G u) (G v) (F.P i) i (F.b i)

def Active.restrict (F : Active M n) (S : Finset E) (sub : S ⊆ F.I) : Active M n :=
  { F with
    I := S
    src := sub.trans F.src
    dst := fun i hi => F.dst i (sub hi),
    inj := F.inj.mono (coe_subset.mpr sub),
    disj := fun _ hx _ hy ne => F.disj (sub hx) (sub hy) ne,
    delete := fun i hi => F.delete i (sub hi),
    out := fun i hi => F.out i (sub hi),
    transfer := fun i hi => F.transfer i (sub hi) }

namespace Fitted
variable {F : Active M n} {d : ℕ} (fit : Fitted F B G u v d)
include fit

theorem restrict (S : Finset E) (sub : S ⊆ F.I) : Fitted (F.restrict S sub) B G u v d :=
  ⟨fit.cheap,fit.first,fit.second,fit.dep,fun i hi => fit.path i (sub hi)⟩

theorem step (rk : M.eRank = n) (hd : 2 ≤ d) {i : E} (hi : i ∈ F.I) :
    let H := move G u v (F.P i)
    Local M B H (d-2) ∧ cols H u = F.fixed i ∧ cols H v = F.moved i := by
  have p := fit.path i hi
  have base := F.base
  have ind := F.delete i hi
  have out := F.out i hi
  have dep := fit.dep
  rw [fit.first] at ind out dep
  rw [fit.second] at base
  refine ⟨((fit.cheap.transfer rk p dep ind out base.subset_ground (by omega)).2 base).2,?_,?_⟩
  · rw [fit.cheap.1.moveFirst p, Active.fixed, fit.first]
  · rw [fit.cheap.1.moveSecond p, Active.moved, fit.second]

theorem backPath (rk : M.eRank = n) (hd : 2 ≤ d) {i x : E} (hi : i ∈ F.I) (hx : x ∈ F.I)
    (ne : i ≠ x) :
    let H := move G u v (F.P i)
    Path (H v) (H u) (F.P x) (F.b x) x := by
  obtain ⟨_,hu,hv⟩ := fit.step rk (by omega) hi
  have d := F.disj hi hx ne
  refine (fit.path x hx).symm.survive (moveOff d v) (moveOff d u) ?_ ?_
  · have nb := (mem_sdiff.mp (F.dst x hx)).2
    have nbi : F.b x ≠ F.b i := fun h => ne (F.inj hi hx h.symm)
    change F.b x ∉ cols (move G u v (F.P i)) u
    rw [hu]
    simp [Active.fixed,nb,nbi]
  · have na := (mem_sdiff.mp (F.src hx)).2
    change x ∉ cols (move G u v (F.P i)) v
    rw [hv]
    simp [Active.moved,na,ne.symm]

theorem reverse (rk : M.eRank = n) (hd : 2 ≤ d) {i : E} (hi : i ∈ F.I)
    {F' : Active M n} (rev : F.ReverseAt i F') :
    Fitted F' B (move G u v (F.P i)) v u (d-2) := by
  obtain ⟨cheap,hu,hv⟩ := fit.step rk (by omega) hi
  refine ⟨cheap,rev.first.trans hv.symm,rev.second.trans hu.symm,
    rev.first.symm ▸ F.movedDep hi,?_⟩
  intro x hx
  rw [rev.paths] at hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rw [rev.endpts z hz, rev.rows z hz]
  exact fit.backPath rk (by omega) hi (mem_filter.mp hz).1 (mem_filter.mp hz).2.1

theorem block (rk : M.eRank = n) (hd : 4 ≤ d) {i x : E} (hi : i ∈ F.I) (hx : x ∈ F.I)
    (ne : i ≠ x) (out : x ∉ M.closure (F.B.erase (F.b i)))
    (free : ¬Essential M (F.moved i) (F.b x)) :
    F.b x ∈ F.K i x := by
  obtain ⟨cheap,hu,hv⟩ := fit.step rk (by omega) hi
  have p := fit.backPath rk (by omega) hi hx ne
  have dep := F.movedDep hi
  have base := F.repair rk hi hi
  have xout := out
  rw [← F.movedClosure hi,← hv] at xout
  have ind := F.movedDelete rk hi
    (show F.b x ∈ F.moved i from hv ▸ (mem_sdiff.mp p.mem).1) free
  change M.IsBase (F.fixed i) at base
  rw [← hu] at base
  rw [← hv] at dep ind
  have h := ((cheap.transfer rk p dep ind xout base.subset_ground (by omega)).2 base).1
  rw [hu, Active.fixed, erase_insert_of_ne (show F.b i ≠ x from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hx)).1)),
    erase_right_comm] at h
  rw [Active.K,erase_insert_of_ne (show F.b i ≠ i from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hi)).1))]
  exact h

theorem branches (rk : M.eRank = n) (hd : 6 ≤ d) (rows : ∀ i, M.IsBase (B i)) (hg : HighGirth M n)
    (wu : w ≠ u) (wv : w ≠ v) : Nonempty (Branches F (cols G w)) := by
  let H (i : E) := move G u v (F.P i)
  have sep (i : E) : H i w = G w := moveOther wu wv
  have same (i : E) : cols (H i) w = cols G w := by simp only [cols,sep]
  have get (i : E) (hi : i ∈ F.I) : Nonempty (Targets M (H i v) (H i w)) := by
    obtain ⟨cheap,_,hv⟩ := fit.step rk (by omega) hi
    apply targets cheap.1 rows hg _ _ w
    · rw [hv]; exact F.movedDep hi
    · rw [hv]
      refine ⟨i,mem_insert_self ..,?_⟩
      have no := (mem_sdiff.mp (F.src hi)).2
      rw [Active.moved,erase_insert (show i ∉ F.B.erase (F.b i) by simp [no])]
      exact F.base.indep.subset (coe_subset.mpr (erase_subset _ _))
  let T (i : E) (hi : i ∈ F.I) := Classical.choice (get i hi)
  let J (i : E) := if hi : i ∈ F.I then (T i hi).J else ∅
  let z (i : E) := if hi : i ∈ F.I then (T i hi).z else id
  let Q (i : E) := if hi : i ∈ F.I then (T i hi).Q else fun _ => ∅
  obtain ⟨y,R,rpath,rinj,rdisj⟩ := paths (fit.cheap.1.injective u) (fit.cheap.1.injective w)
  have sub : F.missing (cols G w) ⊆ labels (G u) \ labels (G w) := by
    intro x hx
    obtain ⟨hxI,hxw,-⟩ := mem_filter.mp hx
    have h := (mem_sdiff.mp (F.src hxI)).1
    rw [fit.first] at h
    exact mem_sdiff.mpr ⟨h,hxw⟩
  have step2 (i : E) (hi : i ∈ F.I) (c : E) (hc : c ∈ (T i hi).J) :
      (M.Dep (cols G w) → Essential M (cols G w) c) ∧
      (M.IsBase (cols G w) → (T i hi).z c ∈ M.closure ((cols G w).erase c) ∧
        Local M B (move (H i) v w ((T i hi).Q c)) (d-2-2)) := by
    obtain ⟨cheap,_,hv⟩ := fit.step rk (by omega) hi
    have hd : M.Dep (cols (H i) v) := by rw [hv]; exact F.movedDep hi
    rw [← same i]
    exact cheap.transfer rk ((T i hi).path _ hc) hd ((T i hi).ind c hc)
      ((T i hi).out _ hc) (cheap.1.ground rows _) (by omega)
  refine ⟨⟨J,R,Q,y,z,fit.cheap.1.ground rows w,fit.cheap.1.size w,?_,?_,?_,?_,
    rinj.mono (coe_subset.mpr sub),?_,?_,?_,?_,?_,fun _ hi _ hx => fit.block rk (by omega) hi hx,?_⟩⟩
  · exact fun _ hx _ hy h => rdisj (sub hx) (sub hy) h
  · intro i hi
    simp only [Q,J,dite_eq_left hi]
    exact (T i hi).disj
  · intro x hx
    exact Path.meet (fit.cheap.1.injective _) (fit.path x (mem_filter.mp hx).1) (rpath x (sub hx))
  · intro x hx
    rw [fit.first]
    exact (rpath x (sub hx)).symm.mem
  · intro i hi c hc
    simp only [J,dite_eq_left hi] at hc
    rw [← same i,← (fit.step rk (by omega) hi).2.2]
    exact ((T i hi).path _ hc).symm.mem
  · intro i hi
    simp only [z,J,dite_eq_left hi]
    rw [← same i,← (fit.step rk (by omega) hi).2.2]
    exact fun _ hc => ((T i hi).path _ hc).mem
  · intro i hi
    simp only [J,dite_eq_left hi]
    rw [← same i,← F.movedClosure hi,← (fit.step rk (by omega) hi).2.2]
    exact (T i hi).active
  · intro bad i hi
    simp only [J,dite_eq_left hi]
    exact fun _ hc => (step2 i hi _ hc).1 bad
  · intro base i hi
    simp only [z,J,dite_eq_left hi]
    exact fun _ hc => ((step2 i hi _ hc).2 base).1
  intro base i hi
  simp only [z,J,Q,dite_eq_left hi]
  intro c hc x hx dP dQ diff out free
  let U := move (H i) v w ((T i hi).Q c)
  obtain ⟨cheap,hu,hv⟩ := fit.step rk (by omega) hi
  have p := fit.path _ hi
  have q := (T i hi).path c hc
  have r := rpath _ (sub hx)
  have ne : i ≠ x := by
    rintro rfl
    exact Path.meet (fit.cheap.1.injective _) p r dP
  obtain ⟨inCl,cheap'⟩ := (step2 i hi c hc).2 base
  have neq : (T i hi).z c ∉ cols G w := by rw [← same i]; exact q.left
  have uw : cols U w = insert ((T i hi).z c) ((cols G w).erase c) := by
    rw [← same i]; exact cheap.1.moveSecond q
  have eu : U u = H i u := moveOther p.distinct wu.symm
  have uu : cols U u = F.fixed i := by rw [cols,eu]; exact hu
  have outY : y x ∉ cols U u := by
    rw [uu,Active.fixed]
    have yA : y x ∉ F.A := by rw [fit.first]; exact r.right
    simp [diff,yA]
  have outX : x ∉ cols U w := by
    have notV : x ∉ cols (H i) v := by
      rw [hv]
      simp [Active.moved,ne.symm,(mem_sdiff.mp (F.src (mem_filter.mp hx).1)).2]
    have nz : x ≠ (T i hi).z c := fun he => notV (he.symm ▸ (mem_sdiff.mp q.mem).1)
    rw [uw]
    simp [nz, (mem_filter.mp hx).2.1]
  have rp : Path (U w) (U u) (R x) (y x) x := by
    refine r.symm.survive ?_ ?_ outY outX
    · rw [← sep i]
      exact moveOff dQ w
    · rw [eu]
      exact moveOff dP u
  have good : M.IsBase (cols U u) := by rw [uu]; exact F.repair rk hi hi
  have dep : M.Dep (cols U w) := by
    rw [uw,coe_insert,(base.indep.subset (coe_subset.mpr (erase_subset c (cols G w)))).insert_dep_iff]
    exact ⟨inCl, fun h => neq (mem_erase.mp h).2⟩
  have near : Near M (cols U w) := by
    rw [uw]
    refine ⟨_,mem_insert_self ..,?_⟩
    rw [erase_insert (show (T i hi).z c ∉ (cols G w).erase c by simp [neq])]
    exact base.indep.subset (coe_subset.mpr (erase_subset _ _))
  have out' : x ∉ M.closure (cols U w) := by
    rw [uw,coe_insert,closure_insert_eq_of_mem_closure inCl]; exact out
  rw [← uw] at free
  have ind := near.delete (mem_sdiff.mp rp.mem).1 free
  have forced := ((cheap'.transfer rk rp dep ind out' good.subset_ground (by omega)).2 good).1
  have ax := (mem_filter.mp hx).1
  rw [uu,Active.fixed,erase_insert_of_ne (show F.b i ≠ x from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src ax)).1)),
    erase_right_comm] at forced
  rw [Active.K,erase_insert_of_ne (show F.b i ≠ i from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hi)).1))]
  exact forced

theorem scene (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : HighGirth M n) (hd : 8 ≤ d) :
    ∃ S : Scene M B, S.fan = F ∧ S.grid = G := by
  refine ⟨⟨G,fit.cheap.1,F,⟨u,v,fit.first.symm,fit.second.symm⟩,?_⟩,rfl,rfl⟩
  intro w nonempty
  obtain ⟨x,h⟩ := nonempty
  obtain ⟨hx,h1,h2⟩ := mem_filter.mp h
  have p := fit.path _ hx
  have wu : w ≠ u := by rintro rfl; exact h1 (mem_sdiff.mp p.mem).1
  have wv : w ≠ v := by rintro rfl; exact h2 (mem_sdiff.mp p.symm.mem).1
  refine ⟨fit.branches rk (by omega) rows hg wu wv,?_⟩
  intro i hi F' rev
  have br := (fit.reverse rk (by omega) hi rev).branches rk (by omega) rows hg wv wu
  simpa only [cols,moveOther wu wv] using br
end Fitted
end RotaHighGirth
