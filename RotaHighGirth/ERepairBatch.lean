module
public import RotaHighGirth.ERepairContract

/-! Process the receiver columns in any order. If m alternatives
get stuck at one receiver, call the local repair rule on that subset.
Otherwise at most m alternatives per receiver have to be discarded. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {U Gs : Fin n → Grid n E} {W J R : Finset (Fin n)}
  {q : Fin n → ℕ} {m a s : ℕ}

omit [DecidableEq E] in
theorem process {α : Type*} [Nonempty α] (P : Finset (Fin n) → Fin n → α → Prop)
    (start : ∀ i ∈ J, ∃ g, P ∅ i g)
    (step : ∀ F ⊆ R, ∀ j ∈ R, j ∉ F → ∀ T ⊆ J, (T : Finset (Fin n)).card = m →
      ∀ V : Fin n → α, (∀ i ∈ T, P F i (V i)) → ∃ i ∈ T, ∃ g, P (insert j F) i g)
    (large : R.card*m + m ≤ J.card) :
    ∃ T ⊆ J, T.card = m ∧ ∃ V : Fin n → α, ∀ i ∈ T, P R i (V i) := by
  classical
  let good := fun F => J.filter fun i => ∃ g, P F i g
  have progress (F : Finset (Fin n)) (sub : F ⊆ R) : J.card ≤ (good F).card + F.card*m := by
    induction F using Finset.induction_on with
    | empty =>
      have eq : good ∅ = J := filter_true_of_mem start
      simp [eq]
    | @insert j F fresh ih =>
      have prev : F ⊆ R := (subset_insert ..).trans sub
      have le := ih prev
      have drop : (good F \ good (insert j F)).card ≤ m := by
        by_contra! bad
        obtain ⟨T,inside,size⟩ := exists_subset_card_eq bad.le
        have tj : T ⊆ J := inside.trans (sdiff_subset.trans (filter_subset ..))
        have existsV (i) (hi : i ∈ T) : ∃ g, P F i g :=
          (mem_filter.mp (mem_sdiff.mp (inside hi)).1).2
        choose! V hv using existsV
        obtain ⟨i,hi,g,hg⟩ := step F prev j (sub (mem_insert_self ..)) fresh T tj size V hv
        exact (mem_sdiff.mp (inside hi)).2 (mem_filter.mpr ⟨tj hi,g,hg⟩)
      have h : (good F).card ≤ (good F \ good (insert j F)).card +
          (good (insert j F)).card := card_le_card_sdiff_add_card
      rw [card_insert_of_notMem fresh,add_mul,one_mul]
      omega
  have := progress R (Subset.refl _)
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (by omega : m ≤ (good R).card)
  have existsV (i) (hi : i ∈ T) : ∃ g, P R i g := (mem_filter.mp (sub hi)).2
  choose! V hv using existsV
  exact ⟨T,sub.trans (filter_subset ..),size,V,hv⟩

/-- All previous repairs have spared the target and each later receiver. -/
structure BatchReady (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (q : Fin n → ℕ) (X : Fin n)
    (Z R F : Finset (Fin n)) (G U V : Grid n E) (b a : ℕ) : Prop where
  proper : Proper B V
  locks : Keeps L O V
  fixed : ∀ j ∈ Z, V j = G j
  same : ∀ j ∈ insert X (R \ F), V j = U j
  meets : ∀ j ∉ insert X (Z ∪ (R \ F)), q j ≤ rank M (cols V j)
  cost : cells G V ≤ b + F.card*a

def block (X : Fin n) (Z R F : Finset (Fin n)) (j : Fin n) :=
  insert X (Z ∪ (R \ insert j F))

theorem BatchReady.next {F : Finset (Fin n)} {j : Fin n}
    (prev : BatchReady M B O L q X Z R F G V G₀ b a) (fresh : j ∉ F)
    {V' : Grid n E} (sol : Solves M B O L q (block X Z R F j) G₀ V' a) :
    BatchReady M B O L q X Z R (insert j F) G V V' b a := by
  refine ⟨sol.proper,sol.keeps,?_,?_,sol.meets,?_⟩
  · exact fun l hl => (sol.agrees l (mem_insert_of_mem (mem_union_left _ hl))).trans (prev.fixed l hl)
  · intro l hl
    have h1 : l ∈ block X Z R F j := by
      simp only [block,mem_insert,mem_union] at *
      tauto
    have h2 : l ∈ insert X (R \ F) := by
      simp only [mem_insert,mem_sdiff] at *
      tauto
    exact (sol.agrees l h1).trans (prev.same l h2)
  apply (cells_triangle G G₀ V').trans
  rw [card_insert_of_notMem fresh,add_mul,one_mul]
  have := prev.cost
  have := sol.cost
  omega

theorem BatchReady.skip {F : Finset (Fin n)} {j : Fin n}
    (prev : BatchReady M B O L q X Z R F G V G₀ b a) (fresh : j ∉ F)
    (enough : q j ≤ rank M (cols G₀ j)) :
    BatchReady M B O L q X Z R (insert j F) G V G₀ b a := by
  refine ⟨prev.proper,prev.locks,prev.fixed,?_,?_,?_⟩
  · intro l hl
    apply prev.same
    simp only [mem_insert,mem_sdiff] at *
    tauto
  · intro l hl
    by_cases e : l = j
    · exact e.symm ▸ enough
    apply prev.meets
    simp only [mem_insert,mem_union,mem_sdiff] at *
    tauto
  rw [card_insert_of_notMem fresh,add_mul,one_mul]
  have := prev.cost
  omega

theorem Operations.finish {G : Fin n → Grid n E}
    (op : Operations M B O L D b V X Y I Z G) (clean : X ∉ Z)
    (invariant : ∀ i ∈ op.J, ∀ j ∉ insert X Z, q j ≤ rank M (cols (G i) j))
    (many : 9*m ≤ op.J.card)
    (step : ∀ F ⊆ op.R, ∀ j ∈ op.R, j ∉ F → ∀ T ⊆ op.J, T.card = m →
      ∀ W : Fin n → Grid n E,
      (∀ i ∈ T, BatchReady M B O L q X Z op.R F (G i) (op.U i) (W i) b a) →
      (∀ i ∈ T, rank M (cols (W i) j) < q j) →
      Solvable M B O L q (block X Z op.R F j) T W a) :
    ∃ T ⊆ op.J, T.card = m ∧ ∃ W : Fin n → Grid n E,
      ∀ i ∈ T, BatchReady M B O L q X Z op.R op.R (G i) (op.U i) (W i) b a := by
  have : Nonempty (Grid n E) := ⟨V⟩
  apply process (fun F i W => BatchReady M B O L q X Z op.R F (G i) (op.U i) W b a)
  · intro i hi
    refine ⟨op.U i,op.proper i hi,op.keeps i hi,?_,fun _ _ => rfl,?_,by simpa using op.cost i hi⟩
    · intro j hj
      apply op.same i hi
      exact fun h => (mem_insert.mp h).elim (fun e => clean (e ▸ hj))
        (fun h' => disjoint_left.mp op.clean h' hj)
    intro j hj
    have h : j ∉ insert X op.R := by simp at hj ⊢;tauto
    have e : cols (op.U i) j = cols (G i) j := by rw [cols,op.same i hi j h];rfl
    rw [e]
    exact invariant i hi j (by simp at hj ⊢;tauto)
  · intro F sub j hj fresh T ts sz W ready
    by_cases bad : ∀ i ∈ T, rank M (cols (W i) j) < q j
    · obtain ⟨i,hi,Q,ans⟩ := step F sub j hj fresh T ts sz W ready bad
      exact ⟨i,hi,Q,(ready i hi).next fresh ans⟩
    push Not at bad
    obtain ⟨i,hi,h⟩ := bad
    exact ⟨i,hi,W i,(ready i hi).skip fresh h⟩
  have := Nat.mul_le_mul_right m op.cap
  omega

end RotaHighGirth.Growing.ESpread
