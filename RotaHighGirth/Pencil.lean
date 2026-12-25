module

public import RotaHighGirth.Local

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n : ℕ} {M : Matroid E}
variable {B : Fin n → Finset E} {G : Fin n → Fin n → E} {u v w : Fin n}

omit [DecidableEq E] in
theorem smallIndep (hg : HighGirth M n) (hn : 2 ≤ n) {A : Finset E}
    (g : (A : Set E) ⊆ M.E) (le : A.card ≤ n-2) : M.Indep A := by
  rw [indep_iff_forall_subset_not_isCircuit g]
  intro C sub circ
  have h := (hg _ circ).trans (Set.encard_mono sub)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  have := ENat.natCast_le_natCast.mp h
  omega

/-- Count occurrences outside H per column. -/
noncomputable def away (A : Finset E) (H : Set E) :=
  (A.filter fun e => e ∉ H).card

theorem awaySum (pg : Proper B G) (size : ∀ i, (B i).card = n) (H : Set E) :
    ∑ j, away (cols G j) H = ∑ i, away (B i) H := by
  unfold away
  simp only [card_filter,cols]
  rw [show (∑ j, ∑ x ∈ univ.image (G j), if x ∉ H then 1 else 0 : ℕ) =
      ∑ j, ∑ i, if G j i ∉ H then 1 else 0 from
      sum_congr rfl fun j _ => sum_image (pg.injective j).injOn, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← pg.rows i]
  exact (sum_image (f := fun x => if x ∉ H then (1:ℕ) else 0) (card_image_iff.mp (show (univ.image (fun j => G j i)).card =
    (univ : Finset (Fin n)).card by rw [pg.rows,size,card_univ,Fintype.card_fin]))).symm

omit [DecidableEq E] in
theorem misses (rk : M.eRank = n) {A T : Finset E} (dep : M.Dep A)
    (size : A.card = n) (base : M.IsBase T) : 1 ≤ away T (M.closure A) := by
  by_contra! h
  have sub : (T : Set E) ⊆ M.closure A := by
    intro x hx
    by_contra bad
    exact h.not_ge (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,bad⟩⟩)
  have le := M.eRk_mono sub
  rw [base.eRk_eq_eRank,M.eRk_closure_eq,rk] at le
  apply dep.not_indep
  apply (indep_iff_eRk_eq_encard_of_finite A.finite_toSet).mpr
  refine (M.eRk_le_encard _).antisymm ?_
  rwa [Set.encard_coe_eq_coe_finsetCard,size]

theorem twoOutside (pg : Proper B G) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (dep : M.Dep (cols G u)) : ∃ v, 2 ≤ away (cols G v) (M.closure (cols G u)) := by
  let H := M.closure (cols G u)
  have low : n ≤ ∑ j, away (cols G j) H := by
    rw [awaySum pg (fun i => baseSize rk (rows i))]
    simpa [H] using sum_le_sum (s := univ) (fun i _ => misses rk dep (pg.size u) (rows i))
  have zero : away (cols G u) H = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun _ he => (mem_filter.mp he).2
      (M.subset_closure _ dep.subset_ground (mem_filter.mp he).1))
  by_contra! bad
  have high := sum_lt_sum (s := univ) (f := fun j => away (cols G j) H) (g := fun _ => 1)
    (fun i _ => Nat.le_of_lt_succ (bad i)) ⟨u,mem_univ _,by simp [zero]⟩
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one] at high
  exact low.not_gt high

variable {d : ℕ} {V : Fin n → Fin n → E}

theorem Local.near (cheap : Local M B G d) (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : HighGirth M n) (hn : 2 ≤ n)
    (dep : M.Dep (cols G u)) (hd : 2 ≤ d) : Near M (cols G u) := by
  have pg := cheap.1
  obtain ⟨v,h⟩ := twoOutside pg rk rows dep
  let W := (cols G v).filter fun e => e ∉ M.closure (cols G u)
  have two : 2 ≤ W.card := h
  have gg := pg.ground rows v
  have choose : ∃ y ∈ W, M.IsBase (cols G v) ∨ ¬Essential M (cols G v) y := by
    by_cases base : M.IsBase (cols G v)
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < W.card by omega)
      exact ⟨y,hy,.inl base⟩
    have hd := (not_indep_iff gg).mp (fun k => base (baseOfSize rk (pg.size v) k))
    by_contra! bad
    have le := essentialBound hg hd W id (Set.injOn_id _) (fun y hy => (bad y hy).2)
    rw [pg.size] at le
    omega
  obtain ⟨y,hy,ok⟩ := choose
  obtain ⟨mem,out⟩ := mem_filter.mp hy
  have no : y ∉ cols G u := fun h => out (M.subset_closure _ dep.subset_ground h)
  obtain ⟨f,P,path,-,-⟩ := paths (pg.injective v) (pg.injective u)
  have p := (path y (mem_sdiff.mpr ⟨mem,no⟩)).symm
  have hx : f y ∈ cols G u := (mem_sdiff.mp p.mem).1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((cols G u).erase (f y)).card by
    rw [card_erase_of_mem hx,pg.size]; omega)
  have ind := smallIndep hg hn
    (show (↑(((cols G u).erase (f y)).erase z) : Set E) ⊆ M.E from
    (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _))).trans dep.subset_ground)
    (by rw [card_erase_of_mem hz,card_erase_of_mem hx,pg.size]; omega)
  have left : price M (insert y ((cols G u).erase (f y))) ≤ 2 := by
    have ne : y ≠ z := fun eq => no (eq.symm ▸ (mem_erase.mp hz).2)
    have near : Near M (insert y ((cols G u).erase (f y))) := by
      refine ⟨z,mem_insert_of_mem hz,?_⟩
      rw [erase_insert_of_ne ne,coe_insert,ind.insert_indep_iff_of_notMem
        (show y ∉ (↑(((cols G u).erase (f y)).erase z) : Set E)
          from fun h => no (mem_erase.mp (mem_erase.mp h).2).2)]
      exact ⟨gg mem,fun h => out (M.closure_subset_closure
        (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _))) h)⟩
    simp only [price,ite_eq_left near]; split <;> omega
  have right : price M (insert (f y) ((cols G v).erase y)) ≤ price M (cols G v) + 2 := by
    by_cases base : M.IsBase (cols G v)
    · exact (insertPrice (base.indep.subset (coe_subset.mpr (erase_subset _ _)))
        (show f y ∉ cols G v from p.left)).trans (by omega)
    have hd := (not_indep_iff gg).mp (fun k => base (baseOfSize rk (pg.size v) k))
    exact (noLoss hd mem (ok.resolve_left base) (show f y ∉ cols G v from p.left)).trans
      (by omega)
  by_contra fail
  have h5 : price M (cols G u) = 5 := by
    simp only [price,ite_eq_right (show ¬M.IsBase (cols G u) from
      fun base => dep.not_indep base.indep),ite_eq_right fail]
  have cmp := (cheap.compare p hd).1
  rw [h5,pg.moveFirst p,pg.moveSecond p] at cmp
  omega


/-- Convert incoming paths to outgoing indices. -/
theorem Local.fan (cheap : Local M B G d) (rk : M.eRank = n)
    (dep : M.Dep (cols G u)) (base : M.IsBase (cols G v))
    (T : Targets M (G u) (G v)) (hd : 2 ≤ d) :
    ∃ F : Active M n, Fitted F B G u v d ∧ F.I.card = T.J.card ∧
      F.I = T.J.image T.z ∧ ∀ x ∈ T.J, F.b (T.z x) = x := by
  have : Nonempty E := ⟨G v v⟩
  let r := Function.invFunOn T.z (T.J : Set E)
  let J := T.J.image T.z
  have inv (x : E) (hx : x ∈ T.J) : r (T.z x) = x :=
    T.inj.leftInvOn_invFunOn hx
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
    have h := T.ind _ (map b hb).1
    rw [(map b hb).2] at h; exact h
  refine ⟨⟨cols G u,cols G v,J,r,T.Q ∘ r,cheap.1.size u,dep.subset_ground,base,
    fun _ h => (path _ h).mem,fun _ h => (path _ h).symm.mem,rinj,?_,ind,
    fun _ h => T.out _ (map _ h).1,?_⟩,⟨cheap,rfl,rfl,dep,path⟩,card_image_iff.mpr T.inj,rfl,inv⟩
  · exact fun _ a _ b ne => T.disj (map _ a).1 (map _ b).1 (fun e => ne (rinj a b e))
  · intro i hi
    exact ((cheap.transfer rk (path _ hi) dep (ind _ hi)
      (T.out _ (map _ hi).1) base.subset_ground hd).2 base).1

/-- A transfer follows exactly one reachable component. The two columns
start dependent and basic respectively and finish in the opposite roles. -/
def Transfer (M : Matroid E) (G H : Fin n → Fin n → E) : Prop :=
  ∃ u v, ∃ T : Targets M (G u) (G v), ∃ c ∈ T.J,
    M.Dep (cols G u) ∧ M.IsBase (cols G v) ∧ H = move G u v (T.Q c) ∧
    M.IsBase (cols H u) ∧ M.Dep (cols H v)

def OneStep (M : Matroid E) (G H : Fin n → Fin n → E) : Prop :=
  G = H ∨ Transfer M G H

def TwoSteps (M : Matroid E) (G H : Fin n → Fin n → E) : Prop :=
  ∃ K, OneStep M G K ∧ OneStep M K H

def BadFlat (M : Matroid E) (B : Fin n → Finset E) (V : Fin n → Fin n → E) (H : Set E) : Prop :=
  ∃ G u, Local M B G 16 ∧ intrusion V G ≤ 4 ∧ TwoSteps M V G ∧ M.Dep (cols G u) ∧ M.closure (cols G u) = H

variable {H K L : Set E}

theorem BadFlat.closed (h : BadFlat M B V H) : M.closure H = H := by
  obtain ⟨G,u,_,_,_,_,rfl⟩ := h
  exact M.closure_closure _

theorem BadFlat.lower (h : BadFlat M B V H) : H ⊆ M.E := by
  obtain ⟨G,u,_,_,_,_,rfl⟩ := h
  exact M.closure_subset_ground _

theorem BadFlat.noBase (h : BadFlat M B V H) (rk : M.eRank = n)
    {A : Finset E} (base : M.IsBase A) (sub : (A : Set E) ⊆ H) : False := by
  obtain ⟨G,u,ch,_,_,dep,rfl⟩ := h
  have h1 := misses rk dep (ch.1.size _) base
  have zero : away A (M.closure (cols G u)) = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ he =>
      (mem_filter.mp he).2 (sub (mem_filter.mp he).1))
  omega

theorem BadFlat.few (h : BadFlat M B V H) (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : HighGirth M n) (hn : 242 ≤ n)
    (cap : ∀ e, 0 < freq B e → 2*freq B e + 240 ≤ n) :
    6 * ∑ i, away (B i) H ≤ n*(n+24) := by
  obtain ⟨G,u,ch,_,_,dep,rfl⟩ := h
  rw [← awaySum ch.1 (fun i => baseSize rk (rows i))]
  have near := ch.near rk rows hg (by omega) dep (by decide)
  have bound (v : Fin n) : 6 * away (cols G v) (M.closure (cols G u)) ≤ n+24 := by
    obtain ⟨T⟩ := targets ch.1 rows hg dep near v
    have hact : away (cols G v) (M.closure (cols G u)) ≤ T.J.card + 1 := T.active
    by_contra! big
    have g := ch.1.ground rows v
    have base : M.IsBase (cols G v) := by
      apply baseOfSize rk (ch.1.size v)
      by_contra bad
      have hd := (not_indep_iff g).mp bad
      have sm := essentialBound hg hd T.J id (Set.injOn_id _) (fun c hc =>
        (ch.transfer rk (T.path _ hc) dep (T.ind _ hc) (T.out _ hc) g (by decide)).1 hd)
      rw [ch.1.size] at sm
      omega
    obtain ⟨F,fit,sz,_,_⟩ := ch.fan rk dep base T (by decide)
    obtain ⟨S,eq,_⟩ := fit.scene rk rows hg (by decide)
    exact S.noCap rk rows hg hn cap (by rw [eq,sz]; omega)
  have hsum := sum_le_sum (s := univ) (fun v _ => bound v)
  rwa [← mul_sum,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hsum

/-- A common independent set of size n-2 for any triple of bad flats. -/
def Triple (M : Matroid E) (B : Fin n → Finset E) (V : Fin n → Fin n → E) : Prop :=
  ∀ H K L, BadFlat M B V H → BadFlat M B V K → BadFlat M B V L →
    ∃ X : Finset E, X.card = n-2 ∧ M.Indep X ∧ (X : Set E) ⊆ H ∩ K ∩ L

theorem tripleOfCap (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : HighGirth M n)
    (hn : 242 ≤ n) (cap : ∀ e, 0 < freq B e → 2*freq B e + 240 ≤ n) : Triple M B V := by
  intro H K L h k l
  let U := univ.biUnion B
  let T := U.filter fun e => e ∈ H ∩ K ∩ L
  have sub : (T : Set E) ⊆ H ∩ K ∩ L := fun _ a => (mem_filter.mp a).2
  suffices n-2 ≤ T.card by
    obtain ⟨X,sx,hx⟩ := exists_subset_card_eq this
    have ss := (coe_subset.mpr sx).trans sub
    exact ⟨X,hx,smallIndep hg (by omega) (fun _ a => h.lower (ss a).1.1) hx.le,ss⟩
  by_contra! bad
  have row (i : Fin n) :
      n ≤ away (B i) H + away (B i) K + away (B i) L + (T.filter fun e => e ∈ B i).card := by
    rw [filter_mem_eq_inter, inter_comm,← filter_mem_eq_inter]
    conv_lhs => rw [← baseSize rk (rows i),card_eq_sum_ones]
    simp only [away,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have ue : e ∈ U := mem_biUnion.mpr ⟨_,mem_univ i,he⟩
    by_cases eh : e ∈ H
    · by_cases ek : e ∈ K
      · by_cases el : e ∈ L
        · have et : e ∈ T := mem_filter.mpr ⟨ue,⟨eh,ek⟩,el⟩
          rw [ite_eq_left et]; omega
        · rw [ite_eq_left el]; omega
      · rw [ite_eq_left ek]; omega
    · rw [ite_eq_left eh]; omega
  have sum := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    sum_add_distrib,sum_add_distrib,sum_add_distrib] at sum
  have both := countEdges univ T (fun i e => e ∈ B i)
  rw [both] at sum
  have m (e : E) (he : e ∈ T) : 2*freq B e + 240 ≤ n := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp he).1
    exact cap e (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have upper := sum_le_sum m
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at upper
  unfold freq at upper
  have bound := Nat.mul_le_mul_right (n-240) (show T.card ≤ n by omega)
  have eq := Nat.sub_add_cancel (show 240 ≤ n by omega)
  nlinarith only [sum,upper,bound,congrArg (fun z => z*T.card) eq,
    congrArg (fun z => z*n) eq,h.few rk rows hg hn cap,k.few rk rows hg hn cap,
    l.few rk rows hg hn cap,hn]

private theorem adjoin {X : Finset E} {x : E} (h : M.closure H = H)
    (ind : M.Indep X) (sub : (X : Set E) ⊆ H) (g : x ∈ M.E) (no : x ∉ H) :
    M.Indep (insert x X : Finset E) := by
  rw [coe_insert,ind.insert_indep_iff_of_notMem (fun hx => no (sub hx))]
  exact ⟨g,fun he => no (h ▸ M.closure_subset_closure sub he)⟩

/-- A rank n-2 set closed inside a proper intersection spans that intersection.
Consequently any two intersecting bad hyperplanes with one separating element
meet entirely inside every third bad hyperplane. -/
theorem Triple.cross (tr : Triple M B V) (rk : M.eRank = n) (hn : 2 ≤ n)
    (h : BadFlat M B V H) (k : BadFlat M B V K) (l : BadFlat M B V L)
    {b : E} (hb : b ∈ H) (nb : b ∉ K) : H ∩ K ⊆ L := by
  obtain ⟨X,hx,ind,s⟩ := tr _ _ _ h k l
  intro y hy
  by_contra ny
  have plus := adjoin l.closed ind (fun _ hz => (s hz).2) (h.lower hy.1) ny
  have sx : (↑(insert y X) : Set E) ⊆ K := by
    rw [coe_insert]
    exact Set.insert_subset hy.2 (fun _ hz => (s hz).1.2)
  have both := adjoin k.closed plus sx (h.lower hb) nb
  have size : (insert b (insert y X)).card = n := by
    rw [card_insert_of_notMem (fun e => nb (sx e)),card_insert_of_notMem
      (show y ∉ X from fun e => ny (s e).2)]
    omega
  refine h.noBase rk (baseOfSize rk size both) ?_
  rw [coe_insert,coe_insert]
  exact Set.insert_subset hb (Set.insert_subset hy.1 (fun _ hz => (s hz).1.1))

/-- Intersection size via double-counting on every row. -/
theorem crossRows (tr : Triple M B V) (rk : M.eRank = n) (hn : 2 ≤ n)
    (rows : ∀ i, M.IsBase (B i)) (h : BadFlat M B V H) (k : BadFlat M B V K)
    {b : E} (hb : b ∈ H) (nb : b ∉ K) (i : Fin n) : 2 ≤ away (B i) (H ∩ K) := by
  obtain ⟨X,hx,ind,s⟩ := tr _ _ _ h k h
  let W := (B i).filter fun e => e ∈ H ∩ K
  have small : W.card ≤ n-2 := by
    have geom : (W : Set E) ⊆ M.closure X := by
      intro y hy
      by_contra ny
      have mem := (mem_filter.mp hy).2
      have neq : y ∉ X := fun a => ny (M.subset_closure _ ind.subset_ground a)
      have plus : M.Indep (insert y X : Finset E) := by
        rw [coe_insert,ind.insert_indep_iff_of_notMem neq]
        exact ⟨h.lower mem.1,ny⟩
      have sx : (↑(insert y X) : Set E) ⊆ K := by
        rw [coe_insert]
        exact Set.insert_subset mem.2 (fun _ hz => (s hz).1.2)
      have both := adjoin k.closed plus sx (h.lower hb) nb
      have size : (insert b (insert y X)).card = n := by
        rw [card_insert_of_notMem (fun e => nb (sx e)),card_insert_of_notMem neq]
        omega
      refine h.noBase rk (baseOfSize rk size both) ?_
      rw [coe_insert,coe_insert]
      exact Set.insert_subset hb (Set.insert_subset mem.1 (fun _ hz => (s hz).1.1))
    have iw := (rows i).indep.subset (coe_subset.mpr (show W ⊆ B i from filter_subset _ _))
    have le := M.eRk_mono geom
    rw [iw.eRk_eq_encard,M.eRk_closure_eq,ind.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard,hx] at le
    exact ENat.natCast_le_natCast.mp le
  have eq := card_filter_add_card_filter_not (s := B i) (fun e => e ∈ H ∩ K)
  rw [baseSize rk (rows i)] at eq
  have eq2 : W.card + away (B i) (H ∩ K) = n := by
    unfold away W
    convert eq using 4
  omega

noncomputable def omitted (T : Finset E) (H : Set E) :=
  T.filter fun e => e ∉ H

omit [DecidableEq E] in
theorem omits {A : Finset E} {x : E} : x ∈ omitted A H ↔ x ∈ A ∧ x ∉ H := mem_filter

theorem otherLabel {A : Finset E} (h : 2 ≤ away A H) (b : E) :
    ∃ c ∈ A, c ∉ H ∧ c ≠ b := by
  by_contra! bad
  have one : (omitted A H).card ≤ 1 := card_le_one.mpr (by
    intro i hi j hj
    have ha := omits.mp hi
    have hb := omits.mp hj
    exact (bad _ ha.1 ha.2).trans (bad _ hb.1 hb.2).symm)
  exact (show 2 ≤ 1 from h.trans one).not_gt (by decide)

/-- A partner with two labels outside the bad flat must be good. If it
were dependent, all but the one essential endpoint would form a circuit.
That circuit cannot have a unique member outside the flat. -/
theorem partner (rk : M.eRank = n) (hg : HighGirth M n) (hn : 2 ≤ n)
    (rows : ∀ i, M.IsBase (B i)) (cheap : Local M B G d) (dep : M.Dep (cols G u))
    (far : 2 ≤ away (cols G v) (M.closure (cols G u))) (T : Targets M (G u) (G v)) (hd : 2 ≤ d) :
    M.IsBase (cols G v) := by
  let H := M.closure (cols G u)
  let A := cols G v
  have ground := cheap.1.ground rows v
  apply baseOfSize rk (cheap.1.size v)
  by_contra bad
  have hd := (not_indep_iff ground).mp bad
  have ess (c : E) (hc : c ∈ T.J) : Essential M A c :=
    (cheap.transfer rk (T.path _ hc) dep (T.ind _ hc) (T.out _ hc) ground (by omega)).1 hd
  have atMost := essentialBound hg hd T.J id (Set.injOn_id _) ess
  rw [cheap.1.size] at atMost
  have active : away A H ≤ T.J.card+1 := T.active
  change 2 ≤ away A H at far
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < T.J.card by omega)
  obtain ⟨c,hc,hout,ne⟩ := otherLabel far b
  have bA := (ess b hb).1
  have bH : b ∉ H := T.out _ hb
  have small : omitted A H ⊆ {b,c} := by
    have sub : ({b,c} : Finset E) ⊆ omitted A H :=
      insert_subset (omits.mpr ⟨bA,bH⟩) (singleton_subset_iff.mpr (omits.mpr ⟨hc,hout⟩))
    have sz : (omitted A H).card ≤ ({b,c} : Finset E).card := by
      rw [card_pair ne.symm]
      change away A H ≤ 2
      omega
    exact (eq_of_subset_of_card_le sub sz).symm.subset
  let X := (A.erase b).erase c
  have size : A.card = n := cheap.1.size _
  have cm : c ∈ A.erase b := mem_erase.mpr ⟨ne,hc⟩
  have gX : (X : Set E) ⊆ M.E :=
    (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _))).trans ground
  have ind := smallIndep hg hn gX (by
    dsimp [X]; rw [card_erase_of_mem cm,card_erase_of_mem bA,size]; omega)
  have sub : (X : Set E) ⊆ H := by
    intro x hx
    obtain ⟨xc,xb⟩ := mem_erase.mp hx
    obtain ⟨xb',xa⟩ := mem_erase.mp xb
    by_contra badx
    have := small (omits.mpr ⟨xa,badx⟩)
    simp [xc,xb'] at this
  have ic := adjoin (M.closure_closure _) ind sub (ground hc) hout
  dsimp [X] at ic
  rw [insert_erase cm] at ic
  have ib : M.Indep (insert b (A.erase b) : Finset E) := by
    rw [coe_insert,ic.insert_indep_iff_of_notMem (notMem_erase _ _)]
    exact ⟨ground bA,(ess b hb).2⟩
  rw [insert_erase bA] at ib
  exact bad ib

theorem newFlat (rk : M.eRank = n)
    (cheap : Local M B G d) (dep : M.Dep (cols G u))
    (base : M.IsBase (cols G v)) (T : Targets M (G u) (G v)) {b : E} (hb : b ∈ T.J) (hd : 18 ≤ d) (dist : intrusion V G ≤ 2) (reach : OneStep M V G) :
    BadFlat M B V (M.closure ((cols G v).erase b)) ∧
    Local M B (move G u v (T.Q b)) (d-2) ∧
    M.Dep (cols (move G u v (T.Q b)) v) ∧
    M.closure (cols (move G u v (T.Q b)) v) = M.closure ((cols G v).erase b) ∧
    T.z b ∈ M.closure ((cols G v).erase b) := by
  have p := T.path b hb
  obtain ⟨incl,cheap'⟩ := (cheap.transfer rk p dep (T.ind _ hb) (T.out _ hb)
    base.subset_ground (by omega)).2 base
  have dep2 : M.Dep (cols (move G u v (T.Q b)) v) := by
    rw [cheap.1.moveSecond p,coe_insert,
      (base.indep.subset (coe_subset.mpr (erase_subset _ _))).insert_dep_iff]
    exact ⟨incl, fun h => p.left (mem_erase.mp h).2⟩
  have eq : M.closure (cols (move G u v (T.Q b)) v) = M.closure ((cols G v).erase b) := by
    rw [cheap.1.moveSecond p,coe_insert,closure_insert_eq_of_mem_closure incl]
  have within := (intrusion_triangle V G _).trans (Nat.add_le_add dist (intrusion_move cheap.1 p))
  have good := transferGeometry cheap.1 rk p (T.ind _ hb) (T.out _ hb)
    (base.subset_ground (mem_sdiff.mp p.symm.mem).1)
  have step : Transfer M G (move G u v (T.Q b)) :=
    ⟨u,v,T,b,hb,dep,base,rfl,good,dep2⟩
  exact ⟨⟨_,_,cheap'.weaken (by omega),within,⟨G,reach,.inr step⟩,dep2,eq⟩,cheap',dep2,eq,incl⟩

omit [DecidableEq E] in
theorem erasedFlat {A : Finset E} (base : M.IsBase A) {x b : E} [DecidableEq E]
    (h : x ∈ A) (ne : x ≠ b) : x ∈ M.closure (A.erase b) :=
  M.mem_closure_of_mem' (show x ∈ A.erase b from mem_erase.mpr ⟨ne,h⟩) (base.subset_ground h)

theorem beyond (tr : Triple M B V) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (hn : 2 ≤ n) (cheap : Local M B G d) (dep : M.Dep (cols G u))
    (far : 2 ≤ away (cols G v) (M.closure (cols G u))) (l : BadFlat M B V L)
    (hd : 18 ≤ d) (dist : intrusion V G ≤ 2) (reach : OneStep M V G) :
    away (cols G v) (M.closure (cols G u) ∩ L) ≤ 2 := by
  let H := M.closure (cols G u)
  let A := cols G v
  have h : BadFlat M B V H := ⟨_,_,cheap.weaken (by omega), by omega,⟨_,reach,.inl rfl⟩,dep,rfl⟩
  obtain ⟨T⟩ := targets cheap.1 rows hg dep (cheap.near rk rows hg hn dep (by omega)) v
  have base := partner rk hg hn rows cheap dep far T (by omega)
  have active : away A H ≤ T.J.card+1 := T.active
  change 2 ≤ away A H at far
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < T.J.card by omega)
  have bA := (mem_sdiff.mp (T.path b hb).symm.mem).1
  have k := (newFlat rk cheap dep base T hb hd dist reach).1
  let K := M.closure (A.erase b)
  have bK : b ∉ K := by
    dsimp [K]; rw [coe_erase]; exact base.indep.notMem_closure_sdiff_of_mem bA
  have small : away A H ≤ 2 := by
    by_contra! big
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (T.J.erase b).card by
      rw [card_erase_of_mem hb]; omega)
    obtain ⟨ne,hc'⟩ := mem_erase.mp hc
    have l' := (newFlat rk cheap dep base T hc' hd dist reach).1
    have inter := tr.cross rk hn l' k h (erasedFlat base bA ne.symm) bK
    have sub : omitted A H ⊆ {b,c} := by
      intro x hx
      obtain ⟨xa,xh⟩ := omits.mp hx
      by_contra nope
      simp only [mem_insert,mem_singleton,not_or] at nope
      exact xh (inter ⟨erasedFlat base xa nope.2,erasedFlat base xa nope.1⟩)
    have le := card_le_card sub
    rw [card_pair ne.symm] at le
    exact big.not_ge le
  obtain ⟨c,hc,ch,ne⟩ := otherLabel far b
  have all := tr.cross rk hn k h l (erasedFlat base hc ne) ch
  apply le_trans _ small
  apply card_le_card
  intro x hx
  obtain ⟨xa,xout⟩ := omits.mp hx
  refine omits.mpr ⟨xa,fun xh => xout ⟨xh,all ⟨?_,xh⟩⟩⟩
  exact erasedFlat base xa (fun eq => T.out b hb (eq ▸ xh))

omit [DecidableEq E] in
theorem awayMono {A : Finset E} (h : H ⊆ L) : away A L ≤ away A H :=
  card_le_card (fun _ he => omits.mpr ⟨(omits.mp he).1,
    fun hx => (omits.mp he).2 (h hx)⟩)

theorem awayUnion {A : Finset E} (H K : Set E) :
    away A (H ∩ K) ≤ away A H + away A K := by
  apply le_trans _ (card_union_le (omitted A H) (omitted A K))
  apply card_le_card
  intro x hx
  obtain ⟨xa,ne⟩ := omits.mp hx
  by_cases h : x ∈ H
  · exact mem_union_right _ (omits.mpr ⟨xa,fun k => ne ⟨h,k⟩⟩)
  · exact mem_union_left _ (omits.mpr ⟨xa,h⟩)

/-- Pencil contradiction. Work inside the local neighborhood. The first transfer
gives two flat witnesses. A third column is unchanged, and can be tested
against the two witnesses in the respective grids. -/
theorem noPencil (tr : Triple M B G) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (hn : 2 ≤ n) (cheap : Local M B G 20) (dep : M.Dep (cols G u)) :
    False := by
  have hd : 18 ≤ 20 := by decide
  have reach : OneStep M G G := .inl rfl
  have dist : intrusion G G ≤ 2 := by simp [intrusion_self]
  let H := M.closure (cols G u)
  have h : BadFlat M B G H := ⟨_,_,cheap.weaken (by omega), by omega,⟨_,reach,.inl rfl⟩,dep,rfl⟩
  obtain ⟨v,hv⟩ := twoOutside cheap.1 rk rows dep
  obtain ⟨T⟩ := targets cheap.1 rows hg dep (cheap.near rk rows hg hn dep (by omega)) v
  have base := partner rk hg hn rows cheap dep hv T (by omega)
  have active : away (cols G v) H ≤ T.J.card+1 := T.active
  change 2 ≤ away (cols G v) H at hv
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < T.J.card by omega)
  let K := M.closure ((cols G v).erase b)
  let G' := move G u v (T.Q b)
  obtain ⟨k,cheap',dep',cl',incl⟩ := newFlat rk cheap dep base T hb hd dist reach
  have p := T.path b hb
  have step : OneStep M G G' := .inr ⟨u,v,T,b,hb,dep,base,rfl,
    transferGeometry cheap.1 rk p (T.ind _ hb) (T.out _ hb)
      (base.subset_ground (mem_sdiff.mp p.symm.mem).1),dep'⟩
  have bK : b ∉ K := by
    dsimp [K]; rw [coe_erase]
    exact base.indep.notMem_closure_sdiff_of_mem (mem_sdiff.mp p.symm.mem).1
  obtain ⟨c,hc,ch,ne⟩ := otherLabel hv b
  have cK : c ∈ K := erasedFlat base hc ne
  have low : 2*n ≤ ∑ j, away (cols G j) (H ∩ K) := by
    rw [awaySum cheap.1 (fun i => baseSize rk (rows i)),Set.inter_comm]
    have bound := sum_le_sum (s := univ) (fun i _ => crossRows tr rk hn rows k h cK ch i)
    simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_comm] using bound
  have capK (j : Fin n) (hj : 2 ≤ away (cols G' j) K) :
      away (cols G' j) (H ∩ K) ≤ 2 := by
    change M.closure (cols G' v) = K at cl'
    rw [Set.inter_comm,← cl']
    rw [← cl'] at hj
    exact beyond tr rk rows hg hn cheap' dep' hj h (by decide) (intrusion_move cheap.1 p) step
  have first : away (cols G u) (H ∩ K) < 2 := by
    by_contra! many
    have notH : b ∉ H := T.out _ hb
    have sub : insert b (omitted (cols G u) (H ∩ K)) ⊆ omitted (cols G' u) K := by
      intro x hx
      have eq : cols G' u = insert b ((cols G u).erase (T.z b)) := cheap.1.moveFirst p
      rw [eq]
      rcases mem_insert.mp hx with rfl|hx
      · exact omits.mpr ⟨mem_insert_self ..,bK⟩
      obtain ⟨xa,no⟩ := omits.mp hx
      have xH : x ∈ H := M.subset_closure _ dep.subset_ground xa
      have xK : x ∉ K := fun e => no ⟨xH,e⟩
      exact omits.mpr ⟨mem_insert_of_mem (mem_erase.mpr
        ⟨fun eq => xK (eq.symm ▸ incl),xa⟩),xK⟩
    have size := card_le_card sub
    rw [card_insert_of_notMem (show b ∉ omitted (cols G u) (H ∩ K)
      from fun e => p.right (omits.mp e).1)] at size
    change away (cols G u) (H ∩ K) + 1 ≤ away (cols G' u) K at size
    have := (awayMono (A := cols G' u) (Set.inter_subset_right (s := H) (t := K))).trans
      (capK u (by omega))
    omega
  have bounds (j : Fin n) : away (cols G j) (H ∩ K) ≤ 2 := by
    by_cases twice : 2 ≤ away (cols G j) H
    · exact beyond tr rk rows hg hn cheap dep twice k hd dist reach
    by_cases ju : j = u
    · subst j; exact first.le
    have jv : j ≠ v := by rintro rfl; exact twice hv
    have same : cols G' j = cols G j := by simp only [G',cols,moveOther ju jv]
    by_cases twice' : 2 ≤ away (cols G j) K
    · rw [← same] at twice' ⊢
      exact capK j twice'
    exact (awayUnion H K).trans (by omega)
  have high := sum_lt_sum (s := univ) (f := fun j => away (cols G j) (H ∩ K))
    (g := fun _ => 2) (fun j _ => bounds j) ⟨u,mem_univ _,first⟩
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at high
  omega

/-- Theorem 1.1. All entries in each prescribed row are used exactly once.
Girth is imposed on circuits in the original matroid. -/
theorem boundedMultiplicity (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (cap : ∀ e, 0 < freq B e → 2*freq B e + 240 ≤ n) :
    Full M B := by
  obtain ⟨G,cheap⟩ := existsCheapest rk rows
  refine ⟨G,cheap.1,?_⟩
  intro j
  apply baseOfSize rk (cheap.1.size j)
  by_contra bad
  have dep := (not_indep_iff (cheap.1.ground rows j)).mp bad
  obtain ⟨e,he⟩ := card_pos.mp ((baseSize rk (rows j)).symm ▸ Fin.pos j)
  have hpos : 0 < freq B e := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have := cap e hpos
  exact noPencil (tripleOfCap rk rows hg (by omega) cap) rk rows hg (by omega) ⟨cheap.1,fun H ph _ => cheap.2 H ph⟩ dep

/-- Expanded statement for inspection, including injectivity in both dimensions.
G is column-first. No project-local definitions occur in the statement. -/
theorem boundedGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, M.IsCircuit C → (n-1 : ℕ) ≤ C.encard)
    (cap : ∀ e, 0 < (univ.filter fun i => e ∈ B i).card →
      2 * (univ.filter fun i => e ∈ B i).card + 240 ≤ n) :
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨G,pg,base⟩ := boundedMultiplicity rk rows girth cap
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth
