module

public import RotaHighGirth.GrowingCount
public import RotaHighGirth.GrowingOptimal

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)}

omit [DecidableEq E] in
/-- Each lost path uses at least one locked row. Disjoint paths cannot
charge the same row. -/
theorem unlockedCount {I : Finset E} {P : E → Finset (Fin n)}
    (disj : (I : Set E).PairwiseDisjoint P) (S : Finset (Fin n)) :
    I.card ≤ (I.filter fun x => Disjoint (P x) S).card + S.card := by
  let T := I.filter fun x => ¬Disjoint (P x) S
  let W := fun x => P x ∩ S
  have dj : (T : Set E).PairwiseDisjoint W := by
    intro x hx y hy ne
    exact (disj (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne).mono
      inter_subset_left inter_subset_left
  have le : T.card ≤ S.card := by
    calc
      T.card = ∑ _ ∈ T, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ T, (W x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i,hp,hs⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
        exact card_pos.mpr ⟨i,mem_inter.mpr ⟨hp,hs⟩⟩
      _ = (T.biUnion W).card := (card_biUnion dj).symm
      _ ≤ S.card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  exact (card_filter_add_card_filter_not (s := I)
    (fun x => Disjoint (P x) S)).symm.le.trans (Nat.add_le_add_left le _)

/-- Active paths indexed by the label entering the deficient column.
A complementary basis is unnecessary at this stage. -/
structure Targets (M : Matroid E) (A C : Fin n → E) (k : ℕ) (S : Finset (Fin n)) where
  J : Finset E
  z : E → E
  Q : E → Finset (Fin n)
  inj : Set.InjOn z J
  path : ∀ c ∈ J, Path A C (Q c) (z c) c
  connected : ∀ c ∈ J, ∀ j, j ∈ Q c ↔ ∃ i, C i = c ∧
    Relation.ReflTransGen (fun u v => A u = C v) i j
  disj : (J : Set E).PairwiseDisjoint Q
  free : ∀ c ∈ J, ¬Essential M (labels A) (z c)
  out : ∀ c ∈ J, c ∉ M.closure (labels A)
  ok : ∀ c ∈ J, Disjoint (Q c) S
  active : ((labels C).filter fun c => c ∉ M.closure (labels A)).card ≤ J.card+3*k

/-- Among potential incoming labels at most k fail the coloop test and
at most 2k more use locked cells. -/
theorem targets (pg : Proper B G) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k) (dep : M.Dep (cols G u)) (v : Fin n) :
    Nonempty (Targets M (G u) (G v) k (L u ∪ L v)) := by
  obtain ⟨z,Q,path,inj,disj,reach⟩ := pathsFrom (pg.injective v) (pg.injective u)
  let W := (cols G v).filter fun c => c ∉ M.closure (cols G u)
  let T := W.filter fun c => Essential M (cols G u) (z c)
  let J := (W \ T).filter fun c => Disjoint (Q c) (L u ∪ L v)
  have sub : W ⊆ cols G v \ cols G u := by
    intro c hc
    have h := mem_filter.mp hc
    exact mem_sdiff.mpr ⟨h.1,fun e => h.2 (M.subset_closure _ (pg.ground rows u) e)⟩
  have ex := Growing.essentialBound hg dep T z
    (inj.mono (coe_subset.mpr ((filter_subset _ _).trans sub))) (fun _ h => (mem_filter.mp h).2)
  rw [pg.size] at ex
  have sub' : J ⊆ cols G v \ cols G u :=
    (filter_subset _ _).trans (sdiff_subset.trans sub)
  refine ⟨⟨J,z,Q,inj.mono (coe_subset.mpr sub'), fun c h => (path c (sub' h)).symm,
    fun c _ => reach c,?_,?_,?_,fun _ h => (mem_filter.mp h).2,?_⟩⟩
  · exact fun _ a _ b he => disj (sub' a) (sub' b) he
  · intro c h he
    have mem := mem_sdiff.mp (mem_filter.mp h).1
    exact mem.2 (mem_filter.mpr ⟨mem.1,he⟩)
  · exact fun _ h => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2
  · have dj : (↑(W \ T) : Set E).PairwiseDisjoint Q :=
      fun _ a _ b he => disj (sub (mem_sdiff.mp a).1) (sub (mem_sdiff.mp b).1) he
    have count : (W \ T).card ≤ J.card + (L u ∪ L v).card := unlockedCount dj _
    have := card_le_card_sdiff_add_card (t := T) (s := W)
    have := card_union_le (L u) (L v)
    have := lock u
    have := lock v
    change W.card ≤ J.card + 3*k
    omega

/-- A family of actual active paths carrying the local optimality and
frozen-cell conditions along with the two column identities. -/
structure Fitted (F : Active M n) (B : Fin n → Finset E) (G : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) (O : Fin n → Fin n → E) (u v : Fin n) (r : ℕ := 0) : Prop where
  opt : Best M B L O G r
  first : F.A = cols G u
  second : F.B = cols G v
  dep : M.Dep F.A
  path : ∀ i ∈ F.I, Path (G u) (G v) (F.P i) i (F.b i)
  ok : ∀ i ∈ F.I, Disjoint (F.P i) (L u ∪ L v)

namespace Fitted
variable {F : Active M n} {r : ℕ} (fit : Fitted F B G L O u v r)
include fit

theorem restrict (S : Finset E) (sub : S ⊆ F.I) : Fitted (F.restrict S sub) B G L O u v r :=
  ⟨fit.opt,fit.first,fit.second,fit.dep,fun i hi => fit.path i (sub hi),
    fun i hi => fit.ok i (sub hi)⟩

theorem step (rk : M.eRank = n) {i : E} (hi : i ∈ F.I) (hr : r ≤ 10 := by decide) :
    let H := move G u v (F.P i)
    Best M B L O H (nextLevel r) ∧ cols H u = F.fixed i ∧ cols H v = F.moved i := by
  have p := fit.path i hi
  have base := F.base
  have ind := F.delete i hi
  have out := F.out i hi
  have dep := fit.dep
  rw [fit.first] at ind out dep
  rw [fit.second] at base
  have free : ¬Essential M (cols G u) i := by
    intro he
    have h := (ind.insert_indep_iff_of_notMem (show i ∉ (cols G u).erase i by simp)).mpr
      ⟨dep.subset_ground he.1,he.2⟩
    rw [← coe_insert,insert_erase he.1] at h
    exact dep.not_indep h
  have act := fit.opt.active hr rk p (fit.ok i hi) dep free out base.subset_ground
  refine ⟨(act.2 base).2.2,?_,?_⟩
  · rw [fit.opt.proper.moveFirst p, Active.fixed, fit.first]
  · rw [fit.opt.proper.moveSecond p, Active.moved, fit.second]

theorem backPath (rk : M.eRank = n) {i x : E} (hi : i ∈ F.I) (hx : x ∈ F.I)
    (ne : i ≠ x) (hr : r ≤ 10 := by decide) :
    let H := move G u v (F.P i)
    Path (H v) (H u) (F.P x) (F.b x) x := by
  obtain ⟨_,hu,hv⟩ := fit.step rk hi (by omega)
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

theorem reverse (rk : M.eRank = n) {i : E} (hi : i ∈ F.I)
    {F' : Active M n} (rev : F.ReverseAt i F') (hr : r ≤ 10 := by decide) :
    Fitted F' B (move G u v (F.P i)) L O v u (nextLevel r) := by
  obtain ⟨cheap,hu,hv⟩ := fit.step rk hi (by omega)
  refine ⟨cheap,rev.first.trans hv.symm,rev.second.trans hu.symm,
    rev.first.symm ▸ F.movedDep hi,?_,?_⟩
  · intro x hx
    rw [rev.paths] at hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [rev.endpts z hz, rev.rows z hz]
    exact fit.backPath rk hi (mem_filter.mp hz).1 (mem_filter.mp hz).2.1 hr
  · intro x hx
    rw [rev.paths] at hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [rev.rows z hz, union_comm]
    exact fit.ok z (mem_filter.mp hz).1

theorem block (rk : M.eRank = n) {i x : E} (hi : i ∈ F.I) (hx : x ∈ F.I)
    (ne : i ≠ x) (out : x ∉ M.closure (F.B.erase (F.b i)))
    (free : ¬Essential M (F.moved i) (F.b x)) (hr : r ≤ 9 := by decide) :
    F.b x ∈ F.K i x := by
  obtain ⟨cheap,hu,hv⟩ := fit.step rk hi (by omega)
  have p := fit.backPath rk hi hx ne (by omega)
  have dep := F.movedDep hi
  have base := F.repair rk hi hi
  have xout := out
  rw [← F.movedClosure hi,← hv] at xout
  have ok : Disjoint (F.P x) (L v ∪ L u) := by rw [union_comm]; exact fit.ok x hx
  change M.IsBase (F.fixed i) at base
  rw [← hu] at base
  rw [← hv] at dep free
  have h := ((cheap.active (by have := nextLevel_le r; omega) rk p ok dep free xout base.subset_ground).2 base).2.1
  rw [hu, Active.fixed, erase_insert_of_ne (show F.b i ≠ x from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hx)).1)),
    erase_right_comm] at h
  rw [Active.K,erase_insert_of_ne (show F.b i ≠ i from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hi)).1))]
  exact h

/-- Realize the second moves and both reverse tests of §II.5 in the grid.
The first family Q is built separately for each i after the first move.
The paths R are chosen once in the original grid. -/
theorem branches (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k)
    (wu : w ≠ u) (wv : w ≠ v) (hr : r ≤ 8 := by decide) : ∃ D : Growing.Branches F (cols G w) k,
      (F.missing (cols G w)).card ≤ D.X.card + 2*k := by
  let H (i : E) := move G u v (F.P i)
  have sep (i : E) : H i w = G w := moveOther wu wv
  have same (i : E) : cols (H i) w = cols G w := by simp only [cols,sep]
  have get (i : E) (hi : i ∈ F.I) : Nonempty (Growing.Targets M (H i v) (H i w) k (L v ∪ L w)) := by
    obtain ⟨cheap,_,hv⟩ := fit.step rk hi (by omega)
    apply Growing.targets cheap.proper rows hg lock _ w
    rw [hv]
    exact F.movedDep hi
  let T (i : E) (hi : i ∈ F.I) := Classical.choice (get i hi)
  let J (i : E) := if hi : i ∈ F.I then (T i hi).J else ∅
  let z (i : E) := if hi : i ∈ F.I then (T i hi).z else id
  let Q (i : E) := if hi : i ∈ F.I then (T i hi).Q else fun _ => ∅
  obtain ⟨y,R,rpath,rinj,rdisj⟩ := paths (fit.opt.proper.injective u) (fit.opt.proper.injective w)
  have sub : F.missing (cols G w) ⊆ labels (G u) \ labels (G w) := by
    intro x hx
    obtain ⟨hxI,hxw,-⟩ := mem_filter.mp hx
    have h := (mem_sdiff.mp (F.src hxI)).1
    rw [fit.first] at h
    exact mem_sdiff.mpr ⟨h,hxw⟩
  let X := (F.missing (cols G w)).filter fun x => Disjoint (R x) (L u ∪ L w)
  have subX : X ⊆ F.missing (cols G w) := filter_subset _ _
  have rr : (↑(F.missing (cols G w)) : Set E).PairwiseDisjoint R :=
    fun _ a _ b he => rdisj (sub a) (sub b) he
  have many : (F.missing (cols G w)).card ≤ X.card + 2*k := by
    have cnt : (F.missing (cols G w)).card ≤ X.card + (L u ∪ L w).card := unlockedCount rr _
    have := card_union_le (L u) (L w)
    have := lock u
    have := lock w
    omega
  have step2 (i : E) (hi : i ∈ F.I) (c : E) (hc : c ∈ (T i hi).J) :
      (M.Dep (cols G w) → Essential M (cols G w) c) ∧
      (M.IsBase (cols G w) → (T i hi).z c ∈ M.closure ((cols G w).erase c) ∧
        Best M B L O (move (H i) v w ((T i hi).Q c)) (nextLevel (nextLevel r))) := by
    obtain ⟨cheap,_,hv⟩ := fit.step rk hi (by omega)
    have hd : M.Dep (cols (H i) v) := by rw [hv]; exact F.movedDep hi
    rw [← same i]
    have act := cheap.active (by have := nextLevel_le r; omega) rk ((T i hi).path _ hc) ((T i hi).ok c hc) hd
      ((T i hi).free c hc) ((T i hi).out _ hc) (cheap.proper.ground rows _)
    exact ⟨act.1,fun base => (act.2 base).2⟩
  refine ⟨⟨X,subX,J,R,Q,y,z,fit.opt.proper.ground rows w,fit.opt.proper.size w,?_,?_,?_,?_,
    rinj.mono (coe_subset.mpr (subX.trans sub)),?_,?_,?_,?_,?_,fun _ hi _ hx h1 h2 h3 => fit.block rk hi hx h1 h2 h3 (by omega),
    ?_⟩,many⟩
  · exact fun _ hx _ hy h => rr (subX hx) (subX hy) h
  · intro i hi
    simp only [Q,J,dite_eq_left hi]
    exact (T i hi).disj
  · intro x hx
    exact Path.meet (fit.opt.proper.injective _) (fit.path x (mem_filter.mp (subX hx)).1) (rpath x (sub (subX hx)))
  · intro x hx
    rw [fit.first]
    exact (rpath x (sub (subX hx))).symm.mem
  · intro i hi c hc
    simp only [J,dite_eq_left hi] at hc
    rw [← same i,← (fit.step rk hi (by omega)).2.2]
    exact ((T i hi).path _ hc).symm.mem
  · intro i hi
    simp only [z,J,dite_eq_left hi]
    rw [← same i,← (fit.step rk hi (by omega)).2.2]
    exact fun _ hc => ((T i hi).path _ hc).mem
  · intro i hi
    simp only [J,dite_eq_left hi]
    rw [← same i,← F.movedClosure hi,← (fit.step rk hi (by omega)).2.2]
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
  obtain ⟨cheap,hu,hv⟩ := fit.step rk hi (by omega)
  have p := fit.path _ hi
  have q := (T i hi).path c hc
  have rp₀ := rpath _ (sub (subX hx))
  have ok : Disjoint (R x) (L w ∪ L u) := by
    rw [union_comm]
    exact (mem_filter.mp hx).2
  have mx := mem_filter.mp (subX hx)
  have ne : i ≠ x := by
    rintro rfl
    exact Path.meet (fit.opt.proper.injective _) p rp₀ dP
  obtain ⟨inCl,cheap'⟩ := (step2 i hi c hc).2 base
  have neq : (T i hi).z c ∉ cols G w := by rw [← same i]; exact q.left
  have uw : cols U w = insert ((T i hi).z c) ((cols G w).erase c) := by
    rw [← same i]; exact cheap.proper.moveSecond q
  have eu : U u = H i u := moveOther p.distinct wu.symm
  have uu : cols U u = F.fixed i := by rw [cols,eu]; exact hu
  have outY : y x ∉ cols U u := by
    rw [uu,Active.fixed]
    have yA : y x ∉ F.A := by rw [fit.first]; exact rp₀.right
    simp [diff,yA]
  have outX : x ∉ cols U w := by
    have notV : x ∉ cols (H i) v := by
      rw [hv]
      simp [Active.moved,ne.symm,(mem_sdiff.mp (F.src mx.1)).2]
    have nz : x ≠ (T i hi).z c := fun he => notV (he.symm ▸ (mem_sdiff.mp q.mem).1)
    rw [uw]
    simp [nz, mx.2.1]
  have rp : Path (U w) (U u) (R x) (y x) x := by
    refine rp₀.symm.survive ?_ ?_ outY outX
    · rw [← sep i]
      exact moveOff dQ w
    · rw [eu]
      exact moveOff dP u
  have good : M.IsBase (cols U u) := by rw [uu]; exact F.repair rk hi hi
  have dep : M.Dep (cols U w) := by
    rw [uw,coe_insert,(base.indep.subset (coe_subset.mpr (erase_subset c (cols G w)))).insert_dep_iff]
    exact ⟨inCl, fun h => neq (mem_erase.mp h).2⟩
  have out' : x ∉ M.closure (cols U w) := by
    rw [uw,coe_insert,closure_insert_eq_of_mem_closure inCl]; exact out
  rw [← uw] at free
  have forced := ((cheap'.active (by have := nextLevel_le r; have := nextLevel_le (nextLevel r); omega) rk rp ok dep free out' good.subset_ground).2 good).2.1
  have ax := mx.1
  rw [uu,Active.fixed,erase_insert_of_ne (show F.b i ≠ x from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src ax)).1)),
    erase_right_comm] at forced
  rw [Active.K,erase_insert_of_ne (show F.b i ≠ i from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hi)).1))]
  exact forced

end Fitted
end RotaHighGirth.Growing
