module
public import RotaHighGirth.EInstallMix
public import RotaHighGirth.ERepairContract

/-! Accounting for exchanges within a row. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {F K t r : Fin n}

def exch (G : Grid n E) (X Y i : Fin n) : Grid n E :=
  fun j r => if r = i then G ((Equiv.swap X Y) j) r else G j r

def tally (G : Grid n E) (j : Fin n) (Q : Finset E) :=
  (univ.filter fun r => G j r ∈ Q).card

theorem exchRows (G : Grid n E) (X Y i r : Fin n) :
    univ.image (fun j => exch G X Y i j r) = univ.image (fun j => G j r) := by
  by_cases m : r = i
  · have v : (univ.image (Equiv.swap X Y)).image (fun j => G j r) =
        univ.image (fun j => G ((Equiv.swap X Y) j) r) := image_image
    rw [image_univ_of_surjective (Equiv.swap X Y).surjective] at v
    simpa [exch,m] using v.symm
  simp [exch,m]

omit [DecidableEq E] in
theorem exchKeeps (pg : Keeps L O G) (f : i ∉ L X) (g : i ∉ L Y) :
    Keeps L O (exch G X Y i) := by
  intro j r m
  by_cases e : r = i
  · subst r
    have nx : j ≠ X := fun h => f (h ▸ m)
    have ny : j ≠ Y := fun h => g (h ▸ m)
    simpa [exch,Equiv.swap_apply_of_ne_of_ne nx ny] using pg j m
  simpa [exch,e] using pg j m

theorem exchCost (G : Grid n E) (X Y i : Fin n) : cells G (exch G X Y i) ≤ 2 := by
  unfold cells
  apply le_trans _ (show (∑ j : Fin n, if j ∈ ({X,Y} : Finset (Fin n)) then 1 else 0) ≤ 2 by
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
    exact (card_insert_le ..).trans (by simp))
  apply sum_le_sum
  intro j _
  split
  · apply card_le_one.mpr
    have eq r (d : G j r ≠ exch G X Y i j r) : r = i := by
      by_contra e
      exact d (by simp [exch,e])
    exact fun _ m _ w => (eq _ (mem_filter.mp m).2).trans (eq _ (mem_filter.mp w).2).symm
  next m =>
    simp only [mem_insert,mem_singleton,not_or] at m
    simp [exch,Equiv.swap_apply_of_ne_of_ne m.1 m.2]

theorem tallyExch (G : Grid n E) (X Y i j : Fin n) (Q : Finset E) :
    tally (exch G X Y i) j Q + (if G j i ∈ Q then 1 else 0) =
      tally G j Q + (if G ((Equiv.swap X Y) j) i ∈ Q then 1 else 0) := by
  unfold tally
  rw [card_filter,card_filter,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase (univ : Finset (Fin n)) (fun r => if G j r ∈ Q then 1 else 0) (mem_univ i)]
  have e : (∑ r ∈ univ.erase i, if exch G X Y i j r ∈ Q then 1 else 0 : ℕ) =
      ∑ r ∈ univ.erase i, if G j r ∈ Q then 1 else 0 := by
    apply sum_congr rfl
    intro r m
    simp only [exch,ite_eq_right (mem_erase.mp m).1]
  rw [e]
  simp only [exch,ite_true]
  omega

theorem heavyExch (G : Grid n E) (ne : X ≠ Y) (id : G X i = x)
    (lt : light B h (G Y i)) (j : Fin n) (Q : Finset E) (hot : ∀ z ∈ Q, ¬ light B h z) :
    tally (exch G X Y i) j Q + (if j = X ∧ x ∈ Q then 1 else 0) =
      tally G j Q + (if j = Y ∧ x ∈ Q then 1 else 0) := by
  have notin : G Y i ∉ Q := fun m => hot _ m lt
  have e := tallyExch G X Y i j Q
  by_cases a : j = X
  · subst j; simpa [ne,id,notin] using e
  by_cases c : j = Y
  · subst j; simpa [ne.symm,id,notin] using e
  simpa [a,c,Equiv.swap_apply_of_ne_of_ne a c] using e

def transfer (G : Grid n E) (X D F K i t r : Fin n) :=
  exch (exch (exch G X F i) F K t) K D r

theorem Relay.heavy (p : Relay B G L h x i X D F K t r) (id : G X i = x)
    (j : Fin n) (Q : Finset E) (hot : ∀ z ∈ Q, ¬ light B h z) :
    tally (transfer G X D F K i t r) j Q + (if j = X ∧ x ∈ Q then 1 else 0) =
      tally G j Q + (if j = D ∧ x ∈ Q then 1 else 0) := by
  have a := heavyExch G p.FX.symm id p.first.2 j Q hot
  have c := heavyExch (exch G X F i) p.FK
    (show exch G X F i F t = x by simpa [exch,p.ti] using p.labelF)
    (by simpa [exch,p.ti] using p.middle.2) j Q hot
  have d := heavyExch (exch (exch G X F i) F K t) p.KD
    (show exch (exch G X F i) F K t K r = x by simpa [exch,p.tr.symm,p.ri] using p.labelK)
    (by simpa [exch,p.tr.symm,p.ri] using p.last.2) j Q hot
  unfold transfer
  omega

theorem transferCost (G : Grid n E) (X D F K i t r : Fin n) :
    cells G (transfer G X D F K i t r) ≤ 6 := by
  let A := exch G X F i
  let C := exch A F K t
  exact (cells_triangle G C _).trans ((Nat.add_le_add
    ((cells_triangle G A C).trans (Nat.add_le_add (exchCost ..) (exchCost ..)))
    (exchCost ..)).trans (by decide))

end RotaHighGirth.Growing.ESpread
