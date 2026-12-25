module
public import RotaHighGirth.ERepairLoss

/-! One repair call. A larger-width call either resolves a stalled
receiver or resolves the original target after all receivers have been
processed. At terminal width we use only local repairs. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {T W J : Finset (Fin n)} {U H : Fin n → Grid n E}
  {m s a u f w : ℕ} {q : Fin n → ℕ}

/-- A recursive call is allowed to change the target, forbidden set,
requirements and reference grid. -/
def Rule (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E) (k C h a s f w : ℕ) : Prop :=
  ∀ q X Z I W U V, Family M B O L G₀ q X Z I W U V k h a s C →
    Z.card ≤ f → W.card ≤ w → Solvable M B O L q Z I U s

structure Run (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E) (D b A C : ℕ)
    (q : Fin n → ℕ) (V : Grid n E) (X Y : Fin n)
    (I Z W : Finset (Fin n)) (U : Fin n → Grid n E) (m a s : ℕ) where
  pre : Proposals M B O L G₀ A C V X Y I Z W U
  op : Operations M B O L D b V X Y I Z U
  many : 9*m ≤ op.J.card
  near : ∀ i ∈ I, cells G₀ (U i) + s ≤ C
  close : ∀ i ∈ I, cells V (U i) ≤ a
  deficit : ∀ i ∈ I, rank M (cols (U i) X) + 1 = q X
  meets : ∀ i ∈ I, ∀ j ∉ insert X Z, q j ≤ rank M (cols (U i) j)

def Follow (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E)
    (k b A C : ℕ) (X : Fin n) (I Z W : Finset (Fin n)) (U : Fin n → Grid n E)
    (m a u : ℕ) :=
  (m = 2*k ∧ b ≤ u ∧ Z.card+8 ≤ A ∧ ∀ i ∈ I, ¬Essential M (cols (U i) X) (U i X i)) ∨
    Rule M B O L G₀ k C m (a+b+8*u) u (Z.card+8) (W.card+m*b)

theorem block_free {R F : Finset (Fin n)} {j}
    (away : X ∉ R) (clean : Disjoint R Z) (hj : j ∈ R) :
    j ∉ block X Z R F j := by
  have ne : j ≠ X := fun h => away (h ▸ hj)
  have h := disjoint_left.mp clean hj
  simp [block,ne,h]

theorem block_size {R F : Finset (Fin n)} {j} (hj : j ∈ R) :
    (block X Z R F j).card ≤ Z.card + R.card := by
  have a : R \ insert j F ⊆ R.erase j := by
    intro i hi
    simp at hi ⊢;tauto
  have := card_le_card a
  have := card_erase_add_one hj
  have := card_union_le Z (R \ insert j F)
  exact (card_insert_le ..).trans (by omega)

theorem newVariation {J : Finset (Fin n)} (size : J.card = m)
    (bound : ∀ i ∈ J, cells (U i) (H i) ≤ b)
    (vary : ∀ i ∈ J, ∀ j ∈ J, ∀ l ∉ W, U i X l = U j X l) :
    ∃ W' : Finset (Fin n), W'.card ≤ W.card + m*b ∧
       ∀ i ∈ J, ∀ j ∈ J, ∀ l ∉ W', H i X l = H j X l := by
  let D := fun i => univ.filter fun l => U i X l ≠ H i X l
  have le : (J.biUnion D).card ≤ m*b := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (s:=J) (fun i hi => (rowCost _ _ X).trans (bound i hi))).trans_eq
      (by rw [sum_const,size,smul_eq_mul])
  refine ⟨W ∪ J.biUnion D,(card_union_le ..).trans (Nat.add_le_add_left le _),?_⟩
  intro i hi j hj l out
  have same (r) (hr : r ∈ J) : U r X l = H r X l := by
    by_contra ne
    exact out (mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,ne⟩⟩))
  rw [← same i hi,← same j hj]
  exact vary i hi j hj l (fun h => out (mem_union_left _ h))

theorem Run.receivers (p : Setting M B O L G₀ k c P D b A C)
    (d : Run M B O L G₀ D b A C q V X Y I Z W U m a s)
    (pos : 0 < m) (high : m ≤ 2*k) (budget : b+9*u ≤ s)
    (call : Follow M B O L G₀ k b A C X I Z W U m a u) :
    ∃ T ⊆ d.op.J, T.card = m ∧ ∃ H : Fin n → Grid n E,
      ∀ i ∈ T, BatchReady M B O L q X Z d.op.R d.op.R (U i) (d.op.U i) (H i) b u := by
  apply d.op.finish d.pre.allowX (fun i hi => d.meets i (d.op.sub hi)) d.many
  intro F fr j hj fresh T sub sz H ready bad
  have cap := d.op.cap
  have fcap := (card_le_card fr).trans cap
  have jt : j ≠ X := fun eq => d.op.target (eq ▸ hj)
  have jz := disjoint_left.mp d.op.clean hj
  have jj : j ∈ insert X d.op.R := mem_insert_of_mem hj
  have old (i) (hi : i ∈ T) : cols (U i) j = cols V j := by
    rw [cols,d.op.receiver i (sub hi) j hj];rfl
  have same (i) (hi : i ∈ T) : H i j = d.op.U i j :=
    (ready i hi).same j (mem_insert_of_mem (mem_sdiff.mpr ⟨hj,fresh⟩))
  have oldRank : q j ≤ rank M (cols V j) := by
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < T.card)
    rw [← old i hi]
    exact d.meets i (d.op.sub (sub hi)) j (by simp [jt,jz])
  let lost := fun i => d.op.lost i j
  let gain := fun i => d.op.gain i j
  have inj : Set.InjOn lost ↑T := (d.op.distinct j jj).mono (coe_subset.mpr sub)
  have mem (i) (hi : i ∈ T) : lost i ∈ cols V j := by
    rw [← old i hi];exact d.op.remove i (sub hi) j jj
  have eq (i) (hi : i ∈ T) : cols (H i) j = insert (gain i) ((cols V j).erase (lost i)) := by
    rw [← old i hi,show cols (H i) j = cols (d.op.U i) j by rw [cols,same i hi];rfl]
    exact d.op.replace i (sub hi) j jj
  have proper := fun i hi => (ready i hi).proper
  have g := fun i hi => (proper i hi).ground p.rows j
  have drop := fun i hi => (bad i hi).trans_le oldRank
  have loss := fun i hi => receiverLoss (mem i hi) (g i hi) (eq i hi) (drop i hi)
  have free : j ∉ block X Z d.op.R F j := block_free d.op.target d.op.clean hj
  have bounded : (block X Z d.op.R F j).card ≤ Z.card+8 :=
    (block_size hj).trans (Nat.add_le_add_left cap _)
  have near (i) (hi : i ∈ T) : cells G₀ (H i)+u ≤ C := by
    have := d.near i (d.op.sub (sub hi))
    have := (ready i hi).cost
    have := cells_triangle G₀ (U i) (H i)
    have := Nat.mul_le_mul_right u fcap
    omega
  have meet (i) (hi : i ∈ T) (l) (hl : l ∉ insert j (block X Z d.op.R F j)) :
      q l ≤ rank M (cols (H i) l) := by
    apply (ready i hi).meets
    simp only [block,mem_insert,mem_union,mem_sdiff] at hl ⊢
    tauto
  rcases call with ⟨terminal,cheap,allow,_⟩|rule
  · obtain ⟨i,hi,deficit,far⟩ := terminalReceiver p (sz.trans terminal) d.pre.ref proper
      lost gain inj mem eq drop
    obtain ⟨Q,pg,lock,fixed,rk,nondec,cost⟩ := p.repair (H i) j _ (proper i hi) (ready i hi).locks
      ((Nat.add_le_add_left cheap _).trans (near i hi)) free (bounded.trans allow) deficit far
    refine ⟨i,hi,Q,pg,lock,fixed,?_,cost.trans cheap⟩
    intro l hl
    by_cases e : l = j
    · rw [e,rk];exact oldRank.trans (rankCap p.rk _)
    exact (meet i hi l (by simp [e,hl])).trans (nondec l)
  have sep := lossFamily (U:=H) (X:=j) p.rk lost gain (fun _ => cols V j)
    inj (fun i hi _ _ => mem i hi) eq (fun _ _ => d.pre.ref.ground p.rows _) g
    (fun i hi => (loss i hi).2.2.1)
  obtain ⟨W',size,agree⟩ := newVariation (U:=U) (H:=d.op.U) (X:=j) (W:=W) sz
    (fun i hi => d.op.cost i (sub hi)) (fun i hi l hl _ _ =>
      congrFun ((d.op.receiver i (sub hi) j hj).trans (d.op.receiver l (sub hl) j hj).symm) _)
  apply rule q j _ T W' H V _ bounded size
  refine ⟨card_pos.mp (by omega),sz.le,pos,high,oldRank.trans (rankCap p.rk _),free,d.pre.ref,
    d.pre.locks,proper,fun i hi => (ready i hi).locks,near,?_,?_,?_,meet,?_,?_⟩
  · intro i hi
    have := d.close i (d.op.sub (sub hi))
    have := (ready i hi).cost
    have := cells_triangle V (U i) (H i)
    have := Nat.mul_le_mul_right u fcap
    omega
  · intro i hi l hl r hr
    rw [same i hi,same l hl]
    exact agree i hi l hl r hr
  · intro i hi
    have := (loss i hi).1
    have := bad i hi
    omega
  · rw [← sz]; exact sep T (Subset.refl _)
  exact fun h => ⟨sz.trans h,sep⟩

end RotaHighGirth.Growing.ESpread
