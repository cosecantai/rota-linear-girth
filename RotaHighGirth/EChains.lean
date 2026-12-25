module
public import RotaHighGirth.EPairs
public import RotaHighGirth.ETupleScale

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l a H : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
    {x : E} {X Y D F K U P Q S i j t r : Fin n} {Z W : Finset (Fin n)}
variable {m q : ℕ}

variable {R : Fin n}

theorem ways_mono {α : Type} [Fintype α] {A T : α → Prop} (sub : ∀ i, A i → T i) :
    ways A ≤ ways T := ways_last fun i hi => sub i (mem_filter.mp hi).2

theorem ready.many (good : ready G L a h Y x W) (few : Z.card ≤ h/4) :
    h/4 ≤ ways (fun P => P ∉ Z ∧ Test G L a Y P x W) := by
  unfold ready at good
  exact ways_shrink (B:=Z) (A:=passes G L a Y x W) (by omega)
    (fun _ hp u => ⟨u,(mem_filter.mp hp).2⟩)

def link (B : Fin n → Finset E) (G : Grid n E) (L : Fin n → Finset (Fin n))
    (a h : ℕ) (Z W : Finset (Fin n)) (x : E) (i j R Y D : Fin n) :
    Fin n × Fin n × Fin n × Fin n × Fin n × Fin n → Prop
  | (F,K,U,P,Q,S) => ∃ t r, Chain B G L a h Z W x i j R Y D F K U P Q S t r

theorem chains (pg : Installed B G O L h) (init : Initial B G₀ h l h l)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pres : Prescriptions B O L b h) (room : Room n b h l a m q)
    (near : cells G₀ G ≤ m*q) (few : Z.card ≤ m+1) (skip : W.card ≤ m)
    (hot : ¬light B h x) (free : j ∉ L R) (eq : G R j = x)
    (clean : (stained G₀ G m D).card ≤ m) (i Y : Fin n) :
    n*(l/4)*((l/4)*(h/4)*(h/4)*(h/4)) ≤ ways (link B G L a h Z W x i j R Y D) := by
  have mp := room.pos
  have sp := room.spare
  have hl := room.scale
  have bq := room.wid
  have qm := room.tiny
  let T := link B G L a h Z W x i j R Y D
  let A := pairOK B G₀ G L a h m Z W x i j R Y D
  have cnt := pairs pg init bases spread pres room near few skip hot free eq clean i Y
  have one (p : Fin n × Fin n) (hp : A p) :
      (l/4)*(h/4)*(h/4)*(h/4) ≤ ways (fun z => T (p.1,p.2,z)) := by
    rcases p with ⟨F,K⟩
    obtain ⟨t,r,relay,ti,safe,f,k,first,mid⟩ := hp
    have ri : r ≠ i := fun e => safe (by simp [avoidRows,e])
    have allow : r ∉ W := fun e => safe (by simp [avoidRows,e])
    have supply := extra init pres relay.last safe
    let V := insert F (insert K Z)
    have vc : V.card ≤ m+3 := by
      unfold V
      have := card_insert_le F (insert K Z)
      have := card_insert_le K Z
      omega
    let bad := univ.filter fun U => light B h (G U r) ∧ ¬ready G L a h K (G U r) {t,r}
    have fail : bad.card ≤ m := notReady pg bases pres room K _ ((card_insert_le ..).trans (by simp))
    have good : l/4 ≤ ways fun U => U ∉ V ∧ usable B G L h U r ∧
        G D r ∉ cols G U ∧ ready G L a h K (G U r) {t,r} := by
      refine ways_shrink (A:=univ.filter fun U => usable B G L h U r ∧ G D r ∉ cols G U)
        (B:=V ∪ bad) (by have := card_union_le V bad; omega) ?_
      intro U hu uv
      obtain ⟨_,us,ab⟩ := mem_filter.mp hu
      exact ⟨fun e => uv (mem_union_left _ e),us,ab,of_not_not fun e =>
        uv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,us.2,e⟩))⟩
    rw [mul_assoc,mul_assoc]
    apply ways_take good
    rintro U ⟨u,us,ab,last⟩
    have up := card_insert_le U V
    apply ways_take (first.many (Z:=insert U V) (by omega))
    rintro P ⟨p,ft⟩
    have pp := card_insert_le P (insert U V)
    apply ways_take (mid.many (Z:=insert P (insert U V)) (by omega))
    rintro Q ⟨q,mt⟩
    have qp := card_insert_le Q (insert P (insert U V))
    apply le_trans (last.many (Z:=insert Q (insert P (insert U V))) (by omega))
    apply ways_mono
    rintro S ⟨s,lt⟩
    exact ⟨t,r,relay,ti,ri,allow,f,k,u,p,q,s,us,ab,ft,mt,lt⟩
  let V : (Fin n × Fin n) × Fin n × Fin n × Fin n × Fin n → Prop := fun p => T (p.1.1,p.1.2,p.2)
  have many := (Nat.mul_le_mul_right _ cnt).trans (ways_more (T:=V)
    (fun p hp => one p (mem_filter.mp hp).2))
  have same : ways V = ways T := by
    simp only [ways,card_filter,Fintype.sum_prod_type,V]
  exact many.trans_eq same

end RotaHighGirth.Growing.ESpread
