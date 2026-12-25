module
public import RotaHighGirth.ESpreadWrapper
public import RotaHighGirth.ELightResult

/-! Convert individual balance certificates into a proper operation
and recover optional helper losses by inverting the endpoint map. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n b h l a H : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E} {L : Fin n → Finset (Fin n)}
  {X Y D F K U P Q S i j t r : Fin n} {Z W Z' W' : Finset (Fin n)}
  {c : Choices n}

variable {N : Grid n E} {R : Finset (Fin n)} {p : Fin n → Origin n E}
  {x y : E} {s : Scheme}

def Receipt (G N : Grid n E) (X i : Fin n) (R W : Finset (Fin n)) (q : Origin n E) (l : Fin n) :=
  ∃ x y, Balance (G l) (N l) x y ∧ x ∈ cols G l ∧ y ∉ cols G l ∧ q.Traces G X i R W x

theorem Ready.pack (d : Ready M B O L V G X Y i Z W Z' W')
    (edit : Edit L G N (12+6*a)) (budget : 12+6*a ≤ b)
    (cap : R.card ≤ 8) (nx : X ∉ R) (clean : Disjoint R Z)
    (off : ∀ l ∉ insert X R, N l = G l)
    (same : ∀ l ∈ R, G l = V l)
    (target : Balance (G X) (N X) (G X r) (G Y i)) (live : r=i ∨ r ∉ W')
    (trace : (p X).Traces G X i R W (G X r))
    (receipt : ∀ l ∈ R, Receipt G N X i R W (p l) l) :
    Nonempty (Ticket M B O L b V X Y Z W G i R p) := by
  let loss l := if hl : l ∈ R then (receipt l hl).choose else G X r
  let gain l := if hl : l ∈ R then (receipt l hl).choose_spec.choose else G Y i
  have entry (l) (hl : l ∈ insert X R) :
      Balance (G l) (N l) (loss l) (gain l) ∧ loss l ∈ cols G l ∧ gain l ∉ cols G l ∧
      (p l).Traces G X i R W (loss l) := by
    rcases mem_insert.mp hl with e|e
    · subst l
      simp only [loss,gain,nx,↓reduceDIte]
      exact ⟨target,mem_image_of_mem _ (mem_univ r),d.outside,trace⟩
    simp only [loss,gain,e,↓reduceDIte]
    exact (receipt _ e).choose_spec.choose_spec
  refine ⟨⟨N,loss,gain,cap,nx,clean,⟨?_,fun i => (edit.rows i).trans (d.proper.rows i)⟩,
    (fun j i hi => (edit.locked j hi).trans (d.keeps j hi)),edit.cost.trans budget,off,same,
    fun l hl => (entry l hl).2.1,fun l hl => (entry l hl).2.2.2,?_,?_,?_,?_⟩⟩
  · intro l
    by_cases hl : l ∈ insert X R
    · exact (entry l hl).1.injective (d.proper.injective l) (entry l hl).2.2.1
    rw [off l hl]; exact d.proper.injective l
  · intro l hl
    exact (entry l hl).1.replacement (d.proper.injective l) (entry l hl).2.1 (entry l hl).2.2.1
  · refine ⟨r,?_,dite_eq_right nx⟩
    exact live.elim (fun h => h.symm ▸ d.common) (fun h hr => h (d.skip hr))
  · simp [gain,nx,d.donor]
  simp only [loss,nx,↓reduceDIte]
  exact fun h => live.elim (fun e => e.symm ▸ h) (fun f => d.active _ f)

theorem Adjusted.receive {A T A' T' : Fin n → E}
    (adj : Adjusted A T A' T' x y) (inj : Function.Injective T) :
    ∃ z, Balance A A' x z ∧ z ∉ labels A := by
  by_cases hit : y ∈ labels A
  · obtain ⟨out,keep,_⟩ := adj.used hit
    exact ⟨_,keep,endpoint_fresh (mem_sdiff.mpr ⟨hit,out⟩)
      ((copies_le ..).mpr fun i j u v => inj (u.trans v.symm))⟩
  exact ⟨y,(adj.unused hit).1,hit⟩

theorem helperReceipt {C : Fin n} {src dst col : Fin n}
    (d : Ready M B O L V G X Y i Z W Z' W')
    (same : ∀ l ∈ R, G l = V l)
    (adj : Adjusted (G C) (G P) (N C) (N P) x (G col r))
    (hit : G col r ∈ cols G C)
    (cr : C ∈ R) (pr : P ∈ R) (sr : src ∈ insert X R) (dr : dst ∈ R)
    (lr : col ∈ R) (lx : col ≠ X) (eq : G src i = G dst r) :
    Receipt G N X i R W ⟨src,dst,col,Scheme.decode V C P⟩ P := by
  obtain ⟨out,_,balance⟩ := adj.used hit
  have mem : G col r ∈ labels (G C) \ labels (G P) := mem_sdiff.mpr ⟨hit,out⟩
  refine ⟨_,_,balance,endpoint_mem mem,out,sr,dr,mem_insert_of_mem lr,r,eq,
    (fun h => False.elim (lx h)),?_⟩
  change Scheme.decode V C P (endpoint (G C) (G P) (G col r)).1 = G col r
  unfold Scheme.decode cols
  rw [← same C cr,← same P pr]
  split
  · rename_i ex
    exact endpoint_inj (d.proper.injective P) ex.choose_spec.1 mem ex.choose_spec.2
  · rename_i no
    exact False.elim (no ⟨_,mem,rfl⟩)

end RotaHighGirth.Growing.ESpread
