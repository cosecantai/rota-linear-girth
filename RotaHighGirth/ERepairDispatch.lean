module
public import RotaHighGirth.ERepairReturn

/-! Dispatch a surviving group of proposals. The map σ reindexes the
alternatives by their proposal rows. For a restart σ is constant. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}
variable {T W J : Finset (Fin n)} {U H : Fin n → Grid n E}
  {m s a u f w a' v t : ℕ} {q : Fin n → ℕ}

def Route (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E)
    (k b A C m a u f w : ℕ) (active : Prop) :=
  (m = 2*k ∧ b ≤ u ∧ f+8 ≤ A ∧ active) ∨
    Rule M B O L G₀ k C m (a+b+8*u) u (f+8) (w+m*b)

theorem Family.dispatch (p : Setting M B O L G₀ k c P D b A C)
    (d : Family M B O L G₀ q X Z I W U V k h a s C)
    {V' : Grid n E} {W' : Finset (Fin n)} {active : Prop} (σ : Fin n → Fin n)
    (pos : 0 < m) (high : m ≤ 2*k) (budget : b+9*u ≤ s)
    (route : Route M B O L G₀ k b A C m a' u f w active)
    (few : Z.card ≤ f) (bound : W'.card ≤ w) (legal : f ≤ A) (vary : w ≤ A) (localCap : a' ≤ A)
    (ref : Proper B V') (fixed : Keeps L O V') (away : Y ∉ insert X Z)
    (many : 9*m*D ≤ J.card) (sub : ∀ i ∈ J, σ i ∈ I)
    (near : ∀ i ∈ J, cells V' (U (σ i)) ≤ a')
    (agree : ∀ i ∈ J, ∀ j ∈ J, ∀ l ∉ W', U (σ i) X l = U (σ j) X l)
    (donor : ∀ i ∈ J, U (σ i) Y = V' Y)
    (common : ∀ i ∈ J, i ∉ W') (freeX : ∀ i ∈ J, i ∉ L X)
    (freeY : ∀ i ∈ J, i ∉ L Y)
    (outside : ∀ i ∈ J, V' Y i ∉ M.closure (cols (U (σ i)) X))
    (act : active → ∀ i ∈ J, ¬Essential M (cols (U (σ i)) X) (U (σ i) X i)) :
    Solvable M B O L q Z I U s := by
  let G := fun i => U (σ i)
  have pre : Proposals M B O L G₀ A C V' X Y J Z W' G := by
    refine ⟨ref,fixed,fun e => away (e ▸ mem_insert_self ..),
      card_pos.mp ((Nat.mul_pos (Nat.mul_pos (by decide) pos) p.ratio).trans_le many),
      d.free,fun e => away (mem_insert_of_mem e),few.trans legal,bound.trans vary,
      fun i hi => d.proper _ (sub i hi),fun i hi => d.keeps _ (sub i hi),
      fun i hi => (Nat.le_add_right ..).trans (d.near _ (sub i hi)),
      fun i hi => (changed_le_cells ..).trans ((near i hi).trans localCap),
      agree,donor,?_,common,freeX,freeY,outside⟩
    intro i hi
    have := d.deficit _ (sub i hi)
    have := d.cap
    unfold G;omega
  obtain ⟨op⟩ := p.move _ _ _ _ _ _ _ pre
  have enough : 9*m ≤ op.J.card := by
    apply Nat.le_of_mul_le_mul_right _ p.ratio
    exact many.trans (op.many.trans_eq (mul_comm ..))
  let run : Run M B O L G₀ D b A C q V' X Y J Z W' G m a' s :=
    ⟨pre,op,enough,fun i hi => d.near _ (sub i hi),near,
      fun i hi => d.deficit _ (sub i hi),fun i hi => d.meets _ (sub i hi)⟩
  have next : Follow M B O L G₀ k b A C X J Z W' G m a' u := by
    rcases route with ⟨e,l,z,h⟩|useNext
    · exact Or.inl ⟨e,l,by omega,act h⟩
    exact Or.inr fun q x z i w u v fam cap size => useNext q x z i w u v fam (by omega) (by omega)
  obtain ⟨i,hi,Q,sol⟩ := run.solve p pos high budget next
  exact ⟨σ i,sub i hi,Q,sol⟩

theorem Family.supply (p : Setting M B O L G₀ k c P D b A C)
    (d : Family M B O L G₀ q X Z I W U V k h a s C)
    {F : Finset E} (sup : ExteriorSupply M B O L k P c X F S) :
    P*n*h ≤ ∑ l, ((B l).filter fun x => ∃ i ∈ I,
      x ∈ S l ∧ x ∉ M.closure (cols (U i) X) ∧
      (h = 2*k → ¬ Essential M (cols (U i) X) (U i X l))).card := by
  have pos := d.pos
  have high := d.high
  have many := p.plenty
  by_cases terminal : h = 2*k
  · have defic (i) (hi : i ∈ I) : rank M (cols (U i) X) < n := by
      have := d.cap
      have := d.deficit i hi
      omega
    have hq := activeSupply sup p.hg p.rows p.rk (d.terminal terminal).2
      (d.terminal terminal).1 p.pos many d.proper defic
    rw [terminal]
    apply hq.trans
    apply sum_le_sum
    intro l _
    apply card_le_card
    intro x hx
    obtain ⟨a,i,hi,out,act⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp (sup.inside l a)).1,i,hi,a,out,fun _ => act⟩
  have lim : P*h ≤ c := (Nat.mul_le_mul_left _ high).trans (by omega)
  apply (ordinarySupply sup p.hg p.rows d.width pos lim d.proper d.keeps).trans
  apply sum_le_sum
  intro l _
  apply card_le_card
  intro x hx
  obtain ⟨a,i,hi,out⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_inter.mp (sup.inside l a)).1,i,hi,a,out,fun eq => (terminal eq).elim⟩

end RotaHighGirth.Growing.ESpread
