module
public import RotaHighGirth.ESpreadTicket

/-! Direct exchanges and their optional path helper. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n b h l a H : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E} {L : Fin n → Finset (Fin n)}
  {X Y D F K U P Q S i j t r : Fin n} {Z W Z' W' : Finset (Fin n)}
  {c : Choices n}

variable {N : Grid n E} {R : Finset (Fin n)}

theorem Ready.clear (d : Ready M B O L V G X Y i Z W Z' W')
    (allowed : ∀ l ∈ R, l=Y ∨ l ∉ Z') :
    X ∉ R ∧ Disjoint R Z ∧ ∀ l ∈ R, G l = V l := by
  refine ⟨fun hx => (allowed X hx).elim d.distinct (fun h => h d.zx),disjoint_left.mpr ?_,?_⟩
  · intro l hl hz
    exact (allowed l hl).elim (fun e => d.allowY (e ▸ hz)) (fun h => h (d.avoid hz))
  exact fun l hl => (allowed l hl).elim (fun e => e.symm ▸ d.donor) (d.same l)

theorem basicReceipt {src dst : Fin n} {y : E}
    (balance : Balance (G D) (N D) (G D r) y) (out : y ∉ cols G D)
    (sr : src ∈ insert X R) (dr : dst ∈ R) (lr : D ∈ R) (lx : D ≠ X)
    (eq : G src i = G dst r) :
    Receipt G N X i R W ⟨src,dst,D,id⟩ D :=
  ⟨_,_,balance,mem_image_of_mem _ (mem_univ r),out,sr,dr,mem_insert_of_mem lr,r,eq,
    (fun h => False.elim (lx h)),rfl⟩

theorem Ready.direct (d : Ready M B O L V G X Y i Z W Z' W')
    (nd : D ∉ Z') (np : P ∉ insert D Z') (out : G X i ∉ cols G D)
    (res : DirectResult L G N a X Y D P i) (budget : 12+6*a ≤ b) (F K U Q S : Fin n) :
    ∃ s : Scheme, Executes M B O L V G X Y i Z W b (D,F,K,U,P,Q,S) s := by
  let s : Scheme := (0,decide (G D i ∈ cols G Y),false,false)
  let c : Choices n := (D,F,K,U,P,Q,S)
  let R := s.receivers Y c
  let p := s.origin V X Y c
  have mem (l) : l ∈ R ↔ l=Y ∨ l=D ∨ l=P ∧ G D i ∈ cols G Y := by
    simp [R,c,s,Scheme.receivers,Scheme.opt]
    split <;> simp_all
  have dx : D ≠ X := fun h => nd (h.symm ▸ d.zx)
  have dy : D ≠ Y := fun h => nd (h.symm ▸ d.zy)
  obtain ⟨pd,pz⟩ := not_or.mp (mt mem_insert.mpr np)
  have px : P ≠ X := fun h => pz (h.symm ▸ d.zx)
  have py : P ≠ Y := fun h => pz (h.symm ▸ d.zy)
  have yr := (mem Y).mpr (.inl rfl)
  have dr := (mem D).mpr (.inr (.inl rfl))
  obtain ⟨nx,clean,same⟩ := d.clear (R:=R) (by
    intro l hl
    rcases (mem l).mp hl with rfl|rfl|⟨rfl,_⟩
    · exact .inl rfl
    · exact .inr nd
    exact .inr pz)
  refine ⟨s,d.pack (R:=R) (p:=p) res.edit budget ?_ nx clean ?_ same (res.target d.distinct)
    (.inl rfl) ?_ ?_⟩
  · have sub : R ⊆ {Y,D,P} := by intro l hl; simp [mem] at hl ⊢; tauto
    have z := card_le_card sub
    have := card_insert_le Y ({D,P} : Finset (Fin n))
    have := card_insert_le D ({P} : Finset (Fin n))
    simp only [card_singleton] at *
    omega
  · intro l hl
    by_cases e : l=P
    · subst l
      exact (res.donor.unused (fun h => hl (mem_insert_of_mem
        ((mem P).mpr (.inr (.inr ⟨rfl,h⟩)))))).2
    apply res.off
    simp [mem] at hl ⊢
    tauto
  · rw [show p X = ⟨Y,Y,X,id⟩ by simp [p,s,c,Scheme.origin]]
    exact ⟨mem_insert_of_mem yr,yr,mem_insert_self ..,i,rfl,fun _ => d.common,rfl⟩
  intro l hl
  rcases (mem l).mp hl with e|e|⟨e,hit⟩
  · subst l
    rw [show p Y = ⟨Y,Y,Y,id⟩ by simp [p,s,c,Scheme.origin,d.distinct.symm]]
    obtain ⟨_,bal,fresh⟩ := res.donor.receive (d.proper.injective P)
    exact basicReceipt bal fresh (mem_insert_of_mem yr) yr yr d.distinct.symm rfl
  · subst l
    rw [show p D = ⟨Y,Y,D,id⟩ by simp [p,s,c,Scheme.origin,dx,dy]]
    exact basicReceipt res.endCol out (mem_insert_of_mem yr) yr dr dx rfl
  subst l
  rw [show p P = ⟨Y,Y,D,Scheme.decode V Y P⟩ by simp [p,s,c,Scheme.origin,px,py,pd]]
  exact helperReceipt d same res.donor hit yr hl (mem_insert_of_mem yr) yr dr dx rfl

end RotaHighGirth.Growing.ESpread
