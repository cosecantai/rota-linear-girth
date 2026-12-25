module
public import RotaHighGirth.ELightPatch

/-! The common first rotation. When X=Y this removes a duplicate
from the donor. When D=X it starts the three-copy heavy cycle. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {A C : Fin n → E} {y : E} {F K t r j U P Q S : Fin n} {a : ℕ}

theorem Balance.trans {R : Fin n → E} {z : E} (u : Balance A C x y) (v : Balance C R y z) :
    Balance A R x z := by
  intro w
  linarith only [u w,v w]

theorem Balance.join {R : Fin n → E} {z : E} (u : Balance A C x y) (v : Balance C R z x) :
    Balance A R z y := by
  intro w
  linarith only [u w,v w]

omit [DecidableEq E] in
theorem exchOff (ne : j ≠ X) (nd : j ≠ Y) : exch G X Y i j = G j := by
  funext r
  simp [exch,Equiv.swap_apply_of_ne_of_ne ne nd]

theorem exchLeft (G : Grid n E) (X Y i : Fin n) :
    Balance (G X) (exch G X Y i X) (G X i) (G Y i) := by
  intro z
  simpa [tally,copies,unit] using tallyExch G X Y i X {z}

theorem exchRight (G : Grid n E) (X Y i : Fin n) :
    Balance (G Y) (exch G X Y i Y) (G Y i) (G X i) := by
  intro z
  simpa [tally,copies,unit] using tallyExch G X Y i Y {z}

structure Starter (L : Fin n → Finset (Fin n)) (G V : Grid n E) (X Y D i : Fin n) : Prop where
  edit : Edit L G V 4
  off : ∀ j, j ≠ X → j ≠ Y → j ≠ D → V j = G j
  same : ∀ j r, r ≠ i → V j r = G j r
  atY : V Y i = G D i
  target : X ≠ Y → D ≠ X → Balance (G X) (V X) (G X i) (G Y i)
  donor : Balance (G Y) (V Y) (G Y i) (G D i)
  dest : Balance (G D) (V D) (G D i) (if D = X then G Y i else G X i)

theorem starter (fx : i ∉ L X) (fy : i ∉ L Y) (fd : i ∉ L D) (dy : D ≠ Y)
    (G : Grid n E) : ∃ V, Starter L G V X Y D i := by
  by_cases dx : D = X
  · subst D
    exact ⟨exch G X Y i,(Edit.exch G fx fy).weaken (by decide),
      fun _ u v _ => exchOff u v,fun _ _ m => by simp [exch,m],by simp [exch],
      fun _ m => (m rfl).elim,exchRight _ _ _ _,by simpa using exchLeft G X Y i⟩
  by_cases xy : X = Y
  · subst X
    exact ⟨exch G Y D i,(Edit.exch G fy fd).weaken (by decide),
      fun _ _ u v => exchOff u v,fun _ _ m => by simp [exch,m],by simp [exch],
      fun m => (m rfl).elim,exchLeft _ _ _ _,by simp [dy]; exact exchRight _ _ _ _⟩
  let A := exch G X Y i
  have d : A D = G D := exchOff dx dy
  have y : A Y i = G X i := by simp [A,exch]
  refine ⟨exch A Y D i,(Edit.exch G fx fy).trans (Edit.exch A fy fd),
    fun _ u v w => (exchOff v w).trans (exchOff u v),fun _ _ m => by simp [A,exch,m],
    by simp [exch,d],?_,?_,?_⟩
  · intro _ _
    rw [exchOff xy (Ne.symm dx)]
    exact exchLeft _ _ _ _
  · apply (exchRight G X Y i).trans
    simpa only [y,d] using exchLeft A Y D i
  rw [ite_eq_right dx]
  simpa only [y,d] using exchRight A Y D i

theorem directResult (freeX : i ∉ L X) (freeY : i ∉ L Y) (freeD : i ∉ L D)
    (dx : D ≠ X) (dy : D ≠ Y) (px : P ≠ X) (py : P ≠ Y) (pd : P ≠ D)
    (test : Test G L a Y P (G D i) {i}) :
    ∃ V, DirectResult L G V a X Y D P i := by
  obtain ⟨V,s⟩ := starter freeX freeY freeD dy G
  obtain ⟨W,e,out,off⟩ := patch test py.symm s.donor
    (fun r m => s.same Y r (by simpa using m)) (s.off P px py pd)
  refine ⟨W,(s.edit.trans e).weaken (by omega),?_,?_,out,?_⟩
  · intro j m
    simp only [mem_insert,mem_singleton,not_or] at m
    exact (off j m.2.1 m.2.2.2).trans (s.off j m.1 m.2.1 m.2.2.1)
  · intro xy
    rw [off _ xy px.symm]
    exact s.target xy dx
  rw [off _ dy pd.symm]
  simpa [dx] using s.dest

end RotaHighGirth.Growing.ESpread
