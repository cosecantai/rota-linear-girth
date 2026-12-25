module
public import RotaHighGirth.ESpreadPaths

/-! Families of bounded-length active paths and their reversal. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

/-- A family of actual active paths carrying the local optimality and
frozen-cell conditions along with the two column identities. -/
structure ShortFit (F : Active M n) (B : Fin n → Finset E) (G : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) (O : Fin n → Fin n → E) (u v : Fin n) (Z : Finset (Fin n)) (t r : ℕ) : Prop where
  opt : Fail M B L O G Z u t r
  allow : v ∉ Z
  len : ∀ i ∈ F.I, (F.P i).card ≤ t
  first : F.A = cols G u
  second : F.B = cols G v
  dep : M.Dep F.A
  path : ∀ i ∈ F.I, Path (G u) (G v) (F.P i) i (F.b i)
  ok : ∀ i ∈ F.I, Disjoint (F.P i) (L u ∪ L v)

namespace ShortFit
variable {F : Active M n} {r : ℕ} (fit : ShortFit F B G L O u v Z t r)
include fit

theorem restrict (S : Finset E) (sub : S ⊆ F.I) : ShortFit (F.restrict S sub) B G L O u v Z t r :=
  ⟨fit.opt,fit.allow,fun i hi => fit.len i (sub hi),fit.first,fit.second,fit.dep,fun i hi => fit.path i (sub hi),
    fun i hi => fit.ok i (sub hi)⟩

theorem step (rk : M.eRank = n) {i : E} (hi : i ∈ F.I) (hr : r ≤ 10 := by decide) :
    let H := move G u v (F.P i)
    Fail M B L O H Z v t (r+1) ∧ cols H u = F.fixed i ∧ cols H v = F.moved i := by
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
  have act := fit.opt.active hr rk p (fit.ok i hi) fit.allow (fit.len _ hi) dep free out base.subset_ground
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
    ShortFit F' B (move G u v (F.P i)) L O v u Z t (r+1) := by
  obtain ⟨cheap,hu,hv⟩ := fit.step rk hi (by omega)
  refine ⟨cheap,fit.opt.free,?_,rev.first.trans hv.symm,rev.second.trans hu.symm,
    rev.first.symm ▸ F.movedDep hi,?_,?_⟩
  · intro x hx
    rw [rev.paths] at hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [rev.rows z hz]
    exact fit.len z (mem_filter.mp hz).1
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
  have h := ((cheap.active (by omega) rk p ok fit.opt.free (fit.len x hx) dep free xout base.subset_ground).2 base).2.1
  rw [hu, Active.fixed, erase_insert_of_ne (show F.b i ≠ x from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hx)).1)),
    erase_right_comm] at h
  rw [Active.K,erase_insert_of_ne (show F.b i ≠ i from
    fun eq => (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hi)).1))]
  exact h

end ShortFit

/-- If enough labels lie outside the bad closure, their allowed paths force
the second column to be a basis. Index those paths by their outgoing labels
in the first column to obtain the family used in the three-column count. -/
theorem Fail.fan (opt : Fail M B L O G Z u t r) (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k) (lock : ∀ j, (L j).card ≤ k)
    (width : n ≤ k*t) (pos : 0 < t)
    (dep : M.Dep (cols G u)) (v : Fin n) (av : v ∉ Z) (big : 8*k < away (cols G v) (M.closure (cols G u)))
    (hr : r ≤ 10 := by decide) :
    ∃ F : Active M n, ShortFit F B G L O u v Z t r ∧
      away (cols G v) (M.closure (cols G u)) ≤ F.I.card + 3*(2*k) := by
  obtain ⟨T,len⟩ := shortTargets opt.proper rows hg lock width pos dep v
  have many : away (cols G v) (M.closure (cols G u)) ≤ T.J.card + 3*(2*k) := T.active
  have ground := opt.proper.ground rows v
  have act (c : E) (hc : c ∈ T.J) :=
    opt.active hr rk (T.path c hc) (T.ok c hc) av (len c hc) dep (T.free c hc) (T.out c hc) ground
  have base : M.IsBase (cols G v) := by
    apply baseOfSize rk (opt.proper.size v)
    by_contra bad
    have hd := (not_indep_iff ground).mp bad
    have bound := Growing.essentialBound hg hd T.J id (Set.injOn_id _)
      (fun c hc => (act c hc).1 hd)
    rw [opt.proper.size] at bound
    omega
  have : Nonempty E := ⟨G v v⟩
  let r := Function.invFunOn T.z (T.J : Set E)
  let J := T.J.image T.z
  have inv (x : E) (hx : x ∈ T.J) : r (T.z x) = x := T.inj.leftInvOn_invFunOn hx
  have map (b : E) (hb : b ∈ J) : r b ∈ T.J ∧ T.z (r b) = b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    rw [inv x hx]
    exact ⟨hx,rfl⟩
  have rinj : Set.InjOn r J := by
    intro a ha b hb h
    exact (map a ha).2.symm.trans ((congrArg T.z h).trans (map b hb).2)
  have path (b : E) (hb : b ∈ J) : Path (G u) (G v) (T.Q (r b)) b (r b) := by
    have p := T.path _ (map b hb).1
    rw [(map b hb).2] at p
    exact p
  have ind (b : E) (hb : b ∈ J) : M.Indep ((cols G u).erase b) := by
    have h := ((act _ (map b hb).1).2 base).1
    rw [(map b hb).2] at h
    exact h
  refine ⟨⟨cols G u,cols G v,J,r,T.Q ∘ r,opt.proper.size u,dep.subset_ground,base,
    fun _ h => (path _ h).mem,fun _ h => (path _ h).symm.mem,rinj,?_,ind,
    fun _ h => T.out _ (map _ h).1,?_⟩,
    ⟨opt,av,fun _ h => len _ (map _ h).1,rfl,rfl,dep,path,fun _ h => T.ok _ (map _ h).1⟩,?_⟩
  · exact fun _ a _ b ne => T.disj (map _ a).1 (map _ b).1 (fun e => ne (rinj a b e))
  · intro i hi
    have h := ((act _ (map i hi).1).2 base).2.1
    rw [(map i hi).2] at h
    exact h
  · change away (cols G v) (M.closure (cols G u)) ≤ (T.J.image T.z).card + 3*(2*k)
    rwa [card_image_iff.mpr T.inj]

end RotaHighGirth.Growing.ESpread
