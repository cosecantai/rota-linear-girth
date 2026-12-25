module
public import RotaHighGirth.ESpreadFan

/-! Realise the three-column calculation with a bound on the actual changed cells. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

variable {F : Active M n}
/-- Realize the second moves and both reverse tests of §II.5 in the grid.
The first family Q is built separately for each i after the first move.
The paths R are chosen once in the original grid. -/
theorem ShortFit.branches (fit : ShortFit F B G L O u v Z t r) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k)
    (width : n ≤ k*t) (pos : 0 < t) (aw : w ∉ Z)
    (wu : w ≠ u) (wv : w ≠ v) (hr : r ≤ 8 := by decide) : ∃ D : Growing.Branches F (cols G w) (2*k),
      (F.missing (cols G w)).card ≤ D.X.card + 2*(2*k) := by
  let H (i : E) := move G u v (F.P i)
  have sep (i : E) : H i w = G w := moveOther wu wv
  have same (i : E) : cols (H i) w = cols G w := by simp only [cols,sep]
  have get (i : E) (hi : i ∈ F.I) : ∃ T : Growing.Targets M (H i v) (H i w) (2*k) (L v ∪ L w), ∀ c ∈ T.J, (T.Q c).card ≤ t := by
    obtain ⟨cheap,_,hv⟩ := fit.step rk hi (by omega)
    apply shortTargets cheap.proper rows hg lock width pos _ w
    rw [hv]
    exact F.movedDep hi
  let T (i : E) (hi : i ∈ F.I) := (get i hi).choose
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
  let X₀ := (F.missing (cols G w)).filter fun x => Disjoint (R x) (L u ∪ L w)
  let X := X₀.filter fun x => (R x).card ≤ t
  have subX : X ⊆ F.missing (cols G w) := (filter_subset _ _).trans (filter_subset _ _)
  have rr : (↑(F.missing (cols G w)) : Set E).PairwiseDisjoint R :=
    fun _ a _ b he => rdisj (sub a) (sub b) he
  have many : (F.missing (cols G w)).card ≤ X.card + 2*(2*k) := by
    have cut : X₀.card ≤ X.card+k := longCount (show (X₀ : Set E).PairwiseDisjoint R from
      fun _ ha _ hb => rr (mem_filter.mp ha).1 (mem_filter.mp hb).1) width pos
    have cnt : (F.missing (cols G w)).card ≤ X₀.card + (L u ∪ L w).card := unlockedCount rr _
    have := card_union_le (L u) (L w)
    have := lock u
    have := lock w
    omega
  have step2 (i : E) (hi : i ∈ F.I) (c : E) (hc : c ∈ (T i hi).J) :
      (M.Dep (cols G w) → Essential M (cols G w) c) ∧
      (M.IsBase (cols G w) → (T i hi).z c ∈ M.closure ((cols G w).erase c) ∧
        Fail M B L O (move (H i) v w ((T i hi).Q c)) Z w t (r+1+1)) := by
    obtain ⟨cheap,_,hv⟩ := fit.step rk hi (by omega)
    have hd : M.Dep (cols (H i) v) := by rw [hv]; exact F.movedDep hi
    rw [← same i]
    have act := cheap.active (by omega) rk ((T i hi).path _ hc) ((T i hi).ok c hc) aw ((get i hi).choose_spec _ hc) hd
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
    exact (mem_filter.mp (mem_filter.mp hx).1).2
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
  have forced := ((cheap'.active (by omega) rk rp ok fit.opt.free (mem_filter.mp hx).2 dep free out' good.subset_ground).2 good).2.1
  have ax := mx.1
  rw [uu,Active.fixed,erase_insert_of_ne (show F.b i ≠ x from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src ax)).1)),
    erase_right_comm] at forced
  rw [Active.K,erase_insert_of_ne (show F.b i ≠ i from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hi)).1))]
  exact forced

variable {w : ℕ}

theorem ShortFit.third (fit : ShortFit F B G L O u v Z t 3)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k) (width : n ≤ k*t) (pos : 0 < t) (hk : 1 ≤ 2*k) (big : 1000*(2*k+1) ≤ h)
    (wide : 1000*(2*k) ≤ w) (scale : 1000*n ≤ w*h)
    (many : 300*h ≤ F.I.card) (z : Fin n) (az : z ∉ Z) (missing : 2*w ≤ (F.missing (cols G z)).card) :
    False := by
  obtain ⟨zu,zv⟩ := thirdDistinct fit.first fit.second (by omega :
    0 < (F.missing (cols G z)).card)
  rcases thirdOrientation rk (widen hg) F (fit.opt.proper.size z) many missing big wide hk with ok | rev
  · obtain ⟨D,loss⟩ := fit.branches rk rows hg lock width pos az zu zv (by decide)
    exact ok.impossible rk (widen hg) hk big wide scale D loss
  obtain ⟨i,hi,all⟩ := rev
  obtain ⟨F',reverse⟩ := F.flip rk hi (fun x hx => by
    obtain ⟨hxI,ne,miss,ncol⟩ := mem_filter.mp hx
    exact fit.block rk hi hxI ne miss ncol (by decide))
  have fit' := fit.reverse rk hi reverse (by decide)
  obtain ⟨D,loss⟩ := fit'.branches rk rows hg lock width pos az zv zu (by decide)
  have same : cols (move G u v (F.P i)) z = cols G z := by rw [cols,moveOther zu zv]; rfl
  have margin := all F' reverse
  rw [← same] at margin
  exact margin.impossible rk (widen hg) hk big wide scale D loss

end RotaHighGirth.Growing.ESpread
