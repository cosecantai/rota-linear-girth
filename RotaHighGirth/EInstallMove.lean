module
public import RotaHighGirth.EInstallSwap

/-! Move one repeated heavy label to a column omitting it. The set of
heavy labels at every column grows monotonically. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {F K t r : Fin n}

def HeavyProper (B : Fin n → Finset E) (G : Grid n E) (h : ℕ) :=
  ∀ j i r, ¬light B h (G j i) → G j i = G j r → i = r

def heavyAt (B : Fin n → Finset E) (G : Grid n E) (h : ℕ) (j : Fin n) :=
  (cols G j).filter fun y => ¬light B h y

theorem tally_pos (G : Grid n E) (j : Fin n) (x : E) :
    0 < tally G j {x} ↔ x ∈ cols G j := by
  simp only [tally,cols,card_pos,Finset.Nonempty,mem_filter,mem_singleton,mem_image]

theorem duplicateFree (keep : Keeps L O G) (pres : Prescriptions B O L b h)
    (eq : G X i = G X r) (ne : i ≠ r) :
    ∃ t, t ∉ L X ∧ G X t = G X i := by
  by_cases m : i ∈ L X
  · exact ⟨r,fun k => ne (pres.col X m k
      ((keep X m).symm.trans (eq.trans (keep X k)))),eq.symm⟩
  exact ⟨i,m,rfl⟩

theorem frequency_le (rows : ∀ i, univ.image (fun j => G j i) = B i)
    (bases : ∀ i, (B i).card = n) (x : E) :
    freq (cols G) x ≤ freq B x := by
  let S := univ.filter fun j => x ∈ cols G j
  by_cases e : 0 < n
  swap
  · exact (card_le_univ S).trans (by rw [Fintype.card_fin]; omega)
  have : Nonempty (Fin n) := ⟨⟨0,e⟩⟩
  choose! f _ val using fun j (m : j ∈ S) => mem_image.mp (mem_filter.mp m).2
  apply card_le_card_of_injOn f
  · intro j m
    exact mem_filter.mpr ⟨mem_univ _,by rw [← rows]; exact mem_image.mpr ⟨j,mem_univ _,val j m⟩⟩
  intro j m k w eq
  exact rowOne rows bases (f j) ((val j m).trans (by rw [eq]; exact (val k w).symm))

theorem omission (rows : ∀ i, univ.image (fun j => G j i) = B i)
    (bases : ∀ i, (B i).card = n) (eq : G X i = G X r) (ne : i ≠ r) :
    ∃ D, G X i ∉ cols G D := by
  by_contra! all
  let f j := if j = X then i else (mem_image.mp (all j)).choose
  have val j : G j (f j) = G X i := by
    by_cases e : j = X
    · simp [f,e]
    simpa [f,e] using (mem_image.mp (all j)).choose_spec.2
  have inj : Function.Injective f := by
    intro j k e
    exact rowOne rows bases (f j) ((val j).trans (by rw [e]; exact (val k).symm))
  obtain ⟨k,m⟩ := (Finite.surjective_of_injective inj) r
  have v : k = X := rowOne rows bases r (by have b := val k; rw [m] at b; exact b.trans eq)
  subst k
  exact ne (by simpa [f] using m)

theorem Relay.improve (p : Relay B G L h x i X D F K t r)
    (pg : Installed B G O L h) (free : i ∉ L X) (id : G X i = x)
    (hot : ¬light B h x) (dup : 2 ≤ tally G X {x}) (missing : x ∉ cols G D) :
    ∃ V, Installed B V O L h ∧ cells G V ≤ 6 ∧
      (∀ j, heavyAt B G h j ⊆ heavyAt B V h j) ∧ x ∈ heavyAt B V h D := by
  let V := transfer G X D F K i t r
  have xd : X ≠ D := by
    rintro rfl
    exact missing (mem_image.mpr ⟨i,mem_univ _,id⟩)
  have occurs y (m : ¬light B h y) j :
      tally V j {y} + (if j = X ∧ x = y then 1 else 0) =
        tally G j {y} + (if j = D ∧ x = y then 1 else 0) := by
    simpa [V] using p.heavy id j {y} (by simpa using m)
  have inc (y : E) (m : ¬light B h y) j (a : y ∈ cols G j) : y ∈ cols V j := by
    have e := occurs y m j
    rw [← tally_pos] at a ⊢
    by_cases w : j = X ∧ x = y
    · obtain ⟨rfl,rfl⟩ := w
      rw [ite_eq_left ⟨rfl,rfl⟩] at e
      omega
    rw [ite_eq_right w] at e
    omega
  refine ⟨V,⟨?_,?_,?_,?_⟩,transferCost ..,?_,mem_filter.mpr ⟨?_,hot⟩⟩
  · intro j
    unfold V transfer
    rw [exchRows,exchRows,exchRows,pg.rows]
  · exact exchKeeps (exchKeeps (exchKeeps pg.keeps free p.first.1)
      p.moveF p.middle.1) p.moveK p.last.1
  · intro j Q hi
    have e := p.heavy id j Q hi
    change tally V j Q ≤ Q.card + 2*h
    change tally V j Q + _ = _ at e
    by_cases a : j = D ∧ x ∈ Q
    · obtain ⟨rfl,u⟩ := a
      have prev : tally G j (Q.erase x) ≤ (Q.erase x).card + 2*h :=
        pg.excess j _ (fun _ m => hi _ (mem_erase.mp m).2)
      have same : tally G j Q ≤ tally G j (Q.erase x) := by
        apply card_le_card
        intro k m
        exact mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨fun eq =>
          missing (mem_image.mpr ⟨k,mem_univ _,eq⟩),(mem_filter.mp m).2⟩⟩
      have c := card_erase_add_one u
      rw [ite_eq_left (show j = j ∧ x ∈ Q from ⟨rfl,u⟩)] at e
      omega
    have prev : tally G j Q ≤ Q.card + 2*h := pg.excess j Q hi
    rw [ite_eq_right a] at e
    omega
  · intro y m
    apply (pg.freq y m).trans
    apply Nat.add_le_add_right
    exact card_le_card fun j u => mem_filter.mpr ⟨mem_univ _,inc y m j (mem_filter.mp u).2⟩
  · intro j y m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨inc y b j a,b⟩
  rw [← tally_pos]
  have e := occurs x hot D
  simp [xd.symm] at e
  omega

end RotaHighGirth.Growing.ESpread
