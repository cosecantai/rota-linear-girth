module

public import RotaHighGirth.GrowingLocal
public import RotaHighGirth.Pencil

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v : Fin n}
variable {L : Fin n → Finset (Fin n)}

/-- If enough labels lie outside the bad closure, their allowed paths force
the second column to be a basis. Index those paths by their outgoing labels
in the first column to obtain the family used in the three-column count. -/
theorem Best.fan {r : ℕ} (opt : Best M B L O G r) (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k) (lock : ∀ j, (L j).card ≤ k)
    (dep : M.Dep (cols G u)) (v : Fin n) (big : 4*k < away (cols G v) (M.closure (cols G u)))
    (hr : r ≤ 10 := by decide) :
    ∃ F : Active M n, Fitted F B G L O u v r ∧
      away (cols G v) (M.closure (cols G u)) ≤ F.I.card + 3*k := by
  obtain ⟨T⟩ := Growing.targets opt.proper rows hg lock dep v
  have many : away (cols G v) (M.closure (cols G u)) ≤ T.J.card + 3*k := T.active
  have ground := opt.proper.ground rows v
  have act (c : E) (hc : c ∈ T.J) :=
    opt.active hr rk (T.path c hc) (T.ok c hc) dep (T.free c hc) (T.out c hc) ground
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
    ⟨opt,rfl,rfl,dep,path,fun _ h => T.ok _ (map _ h).1⟩,?_⟩
  · exact fun _ a _ b ne => T.disj (map _ a).1 (map _ b).1 (fun e => ne (rinj a b e))
  · intro i hi
    have h := ((act _ (map i hi).1).2 base).2.1
    rw [(map i hi).2] at h
    exact h
  · change away (cols G v) (M.closure (cols G u)) ≤ (T.J.image T.z).card + 3*k
    rwa [card_image_iff.mpr T.inj]

/-- Joint omissions inject into the labels of the good column absent from
the chosen third column. Equal sizes give the reverse distance as well. -/
theorem missingDistance (F : Active M n) (rk : M.eRank = n)
    {C : Finset E} (size : C.card = n) : (F.missing C).card ≤ (C \ F.B).card := by
  have sub : F.missing C ⊆ F.I := filter_subset _ _
  have inc : (F.missing C).image F.b ⊆ F.B \ C := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (F.dst x (sub hx))).1,(mem_filter.mp hx).2.2⟩
  have le := card_le_card inc
  rwa [card_image_iff.mpr (F.inj.mono (coe_subset.mpr sub)),
    card_sdiff_comm ((baseSize rk F.base).trans size.symm)] at le

/-- Under the 45 percent cap, each active pair is absent in at least a
tenth of all columns. Average over all pairs to choose the third column. -/
theorem Fitted.joint {F : Active M n} (fit : Fitted F B G L O u v)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (cap : ∀ e, 0 < freq B e → 20 * freq B e ≤ 9*n) :
    ∃ w, F.I.card ≤ 10*(F.missing (cols G w)).card ∧
      (F.missing (cols G w)).card ≤ (cols G w \ F.B).card := by
  let A (e : E) := univ.filter fun j => e ∈ cols G j
  have bound (e : E) : 20*(A e).card ≤ 9*n := by
    change 20 * freq (cols G) e ≤ 9*n
    rw [fit.opt.proper.frequency (fun i => baseSize rk (rows i))]
    by_cases h : 0 < freq B e
    · exact cap e h
    · omega
  have pair (x : E) : n ≤ 10*(univ.filter fun j =>
      x ∉ cols G j ∧ F.b x ∉ cols G j).card := by
    have eq : (A x ∪ A (F.b x))ᶜ =
        (univ.filter fun j => x ∉ cols G j ∧ F.b x ∉ cols G j) := by
      ext j
      simp [A]
    rw [← eq,card_compl,Fintype.card_fin]
    have := card_union_le (A x) (A (F.b x))
    have := bound x
    have := bound (F.b x)
    omega
  have choose : ∃ w ∈ (univ : Finset (Fin n)), F.I.card ≤ 10*(F.missing (cols G w)).card := by
    apply exists_le_of_sum_le ⟨u,mem_univ _⟩
    unfold Active.missing
    rw [← mul_sum,countEdges,mul_sum,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
      mul_comm n]
    simpa using sum_le_sum (s := F.I) (fun x _ => pair x)
  obtain ⟨w,_,hw⟩ := choose
  exact ⟨w,hw,missingDistance F rk (fit.opt.proper.size w)⟩

end RotaHighGirth.Growing
