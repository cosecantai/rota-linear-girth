module
public import RotaHighGirth.ESpreadMenu

/-! Average over helper tuples, then read losses backwards to recover
the original proposal index in every receiver. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

variable {X Y i j : Fin n} {I W R : Finset (Fin n)} {p : Origin n E}

theorem Origin.unique (a : p.Traces G X i R W x) (b : p.Traces V X j R W x)
    (pg : Proper B G) (hi : i ∉ W) (hj : j ∉ W)
    (agree : ∀ r ∉ W, G X r = V X r) (same : ∀ l ∈ R, G l = V l) : i = j := by
  obtain ⟨src,dst,label,r,one,_,e⟩ := a
  obtain ⟨_,_,_,s,two,free₂,f⟩ := b
  have eq (l) (hl : l ∈ insert X R) (k) (hk : l = X → k ∉ W) : G l k = V l k := by
    rcases mem_insert.mp hl with h|h
    · subst l
      exact agree k (hk rfl)
    rw [same l h]
  have rs : r=s := by
    apply pg.injective p.label
    have gx : G p.label r = V p.label s := e.symm.trans f
    exact gx.trans (eq p.label label s free₂).symm
  apply pg.injective p.src
  have e₀ : V p.src i = V p.src j := by
    rw [← eq _ src i (fun _ => hi),one,same _ dst,rs,two]
  exact (eq _ src i (fun _ => hi)).trans (e₀.trans (eq _ src j (fun _ => hj)).symm)

variable {G' : Fin n → Grid n E}

theorem Menu.commonTuple (m : Menu M B O L D b V X Y I Z W G') :
    ∃ t : m.T, I.card ≤ D*(I.filter fun i => t ∈ m.good i).card := by
  let := m.finite
  let := m.live
  have total := sum_le_sum (s:=I) (fun i hi => m.density i hi)
  have cnt := countEdges I (univ : Finset m.T) (fun i t => t ∈ m.good i)
  simp only [filter_mem_eq_inter,univ_inter] at cnt
  rw [sum_const,smul_eq_mul,← mul_sum,cnt,mul_sum,mul_comm,← card_univ,← smul_eq_mul,
    ← sum_const] at total
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le (univ_nonempty : (univ : Finset m.T).Nonempty) total
  exact ⟨t,ht⟩

theorem Menu.operations (m : Menu M B O L D b V X Y I Z W G')
    (p : Proposals M B O L G₀ A C V X Y I Z W G') :
    Nonempty (Operations M B O L D b V X Y I Z G') := by
  obtain ⟨t,many⟩ := m.commonTuple
  let J := I.filter fun i => t ∈ m.good i
  have sub : J ⊆ I := filter_subset _ _
  have live : J.Nonempty := by
    apply card_pos.mp
    have z : 0 < D*J.card := lt_of_lt_of_le (card_pos.mpr p.nz) many
    exact Nat.pos_of_mul_pos_left z
  obtain ⟨a,ha⟩ := live
  let get (i) (hi : i ∈ J) := m.get i (sub hi) t (mem_filter.mp hi).2
  let U (i) := if hi : i ∈ J then (get i hi).U else G' i
  let lost (i) := if hi : i ∈ J then (get i hi).lost else G' i X
  let gain (i) := if hi : i ∈ J then (get i hi).gain else G' i X
  refine ⟨⟨J,m.R t,U,lost,gain,sub,many,(get a ha).cap,(get a ha).target,(get a ha).clean,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    simpa [U,hi] using (get i hi).proper
  · intro i hi
    simpa [U,hi] using (get i hi).keeps
  · intro i hi
    simpa [U,hi] using (get i hi).cost
  · intro i hi
    simpa [U,hi] using (get i hi).same
  · exact fun i hi => (get i hi).receiver
  · intro i hi
    simpa [lost,hi] using (get i hi).remove
  · intro l hl i hi j hj eq
    change i ∈ J at hi
    change j ∈ J at hj
    have w := (get i hi).trace l hl
    have z := (get j hj).trace l hl
    simp only [lost,hi,hj,↓reduceDIte] at eq
    rw [← eq] at z
    exact Origin.unique w z (p.proper _ (sub hi)) (p.common _ (sub hi))
      (p.common _ (sub hj)) (p.agree _ (sub hi) _ (sub hj))
      (fun x hx => ((get i hi).receiver x hx).trans ((get j hj).receiver x hx).symm)
  · intro i hi
    simpa [U,lost,gain,hi] using (get i hi).replace
  · intro i hi j hj
    obtain ⟨r,hr,e⟩ := (get i hi).common
    simp only [lost,hi,↓reduceDIte,e,p.agree _ (sub hi) _ (sub hj) r hr]
    exact mem_image_of_mem _ (mem_univ r)
  · intro i hi
    simpa [gain,hi] using (get i hi).incoming
  intro i hi
  simpa [lost,hi] using (get i hi).active


theorem groupMoves_of_menu
    (get : ∀ V X Y I Z W G, Proposals M B O L G₀ A C V X Y I Z W G →
      Nonempty (Menu M B O L D b V X Y I Z W G)) :
    GroupMoves M B O L G₀ D b A C := by
  intro V X Y I Z W G p
  obtain ⟨m⟩ := get V X Y I Z W G p
  exact m.operations p

end RotaHighGirth.Growing.ESpread
