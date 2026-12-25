module
public import RotaHighGirth.EExtra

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

def ways {α : Type} [Fintype α] (P : α → Prop) : ℕ := (univ.filter P).card

theorem ways_more {α β : Type} [Fintype α] [Fintype β] {T : α × β → Prop}
    {A : Finset α} {p : ℕ} (good : ∀ x ∈ A, p ≤ ways fun y => T (x,y)) :
    A.card*p ≤ ways T := by
  have e := (sum_le_sum good).trans (sum_le_sum_of_subset (subset_univ A))
  rw [sum_const,smul_eq_mul] at e
  simpa only [ways,card_filter,Fintype.sum_prod_type] using e

theorem ways_all {α : Type} [Fintype α] {T : α → Prop}
    (good : ∀ x, T x) : Fintype.card α ≤ ways T := by
  simp [ways,good]

theorem ways_last {α : Type} [Fintype α] {T : α → Prop}
    {A : Finset α} (good : ∀ x ∈ A, T x) : A.card ≤ ways T :=
  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,good x hx⟩

theorem ways_take {β : Type} [Fintype β] {T : Fin n × β → Prop}
    {f : Fin n → Prop} {p d : ℕ} (many : d ≤ ways f)
    (good : ∀ x, f x → p ≤ ways fun y => T (x,y)) :
    d*p ≤ ways T :=
  (Nat.mul_le_mul_right _ many).trans (ways_more fun x hx => good x (mem_filter.mp hx).2)

theorem ways_pad {β : Type} [Fintype β] {T : Fin n × β → Prop}
    {p : ℕ} (good : ∀ x, p ≤ ways fun y => T (x,y)) :
    n*p ≤ ways T := by
  simpa only [card_univ,Fintype.card_fin] using
    (ways_more (T:=T) (A:=univ) fun x _ => good x)

theorem ways_shrink {T : Fin n → Prop} {A B : Finset (Fin n)} {p : ℕ}
    (many : p+B.card ≤ A.card) (good : ∀ x ∈ A, x ∉ B → T x) :
    p ≤ ways T := by
  have := le_card_sdiff B A
  exact le_trans (show p ≤ (A \ B).card by omega)
    (ways_last fun x hx => good x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

def pairOK (B : Fin n → Finset E) (G₀ G : Grid n E) (L : Fin n → Finset (Fin n))
    (a h m : ℕ) (Z W : Finset (Fin n)) (x : E) (i j R Y D : Fin n) (p : Fin n × Fin n) :=
  ∃ t r, Relay B G L h x j R D p.1 p.2 t r ∧ t ≠ i ∧
    r ∉ avoidRows G₀ G m D i j W ∧ p.1 ∉ Z ∧ p.2 ∉ Z ∧
    ready G L a h Y (G p.1 j) {i,j} ∧ ready G L a h p.1 (G p.2 t) {j,t}

theorem pairs (pg : Installed B G O L h) (init : Initial B G₀ h l h l)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pres : Prescriptions B O L b h) (room : Room n b h l a m q)
    (near : cells G₀ G ≤ m*q) (few : Z.card ≤ m+1) (skip : W.card ≤ m)
    (hot : ¬light B h x) (free : j ∉ L R) (eq : G R j = x)
    (clean : (stained G₀ G m D).card ≤ m) (i Y : Fin n) :
    n*(l/4) ≤ ways (pairOK B G₀ G L a h m Z W x i j R Y D) := by
  have mp := room.pos
  have sp := room.spare
  have hl := room.scale
  have mn := room.cap
  have bq := room.wid
  have qm := room.tiny
  let V := avoidRows G₀ G m D i j W
  have vb : V.card ≤ 3*m+2 := skipBound near (by omega) qm clean skip
  have num := pg.mobileMany bases pres hot free eq
  obtain ⟨A,C,u,o⟩ := pg.options (i:=j) bases spread (by omega) pres (by omega) D
    (insert R (insert D Z)) V (by have := card_insert_le R (insert D Z)
                                  have := card_insert_le D Z
                                  omega) (by omega) num
  let T := pairOK B G₀ G L a h m Z W x i j R Y D
  let bad := A.filter fun F => u F = i
  have one : bad.card ≤ 1 := card_le_one.mpr fun F f K k =>
    o.unique (.inl (mem_filter.mp f).1) (.inl (mem_filter.mp k).1)
      ((mem_filter.mp f).2.trans (mem_filter.mp k).2.symm)
  let bad1 := bad ∪ (univ.filter fun F => light B h (G F j) ∧ ¬ready G L a h Y (G F j) {i,j})
  have first : bad1.card ≤ 1+m := (card_union_le ..).trans (Nat.add_le_add one
    (notReady pg bases pres room Y j ((card_insert_le ..).trans (by simp))))
  let cnt F := (C.filter fun K => usable B G L h K (u F)).card
  have line F (hf : F ∈ A) :
      cnt F ≤ ways (fun K => T (F,K)) + m + (if F ∈ bad1 then n else 0) := by
    by_cases f : F ∈ bad1
    · rw [ite_eq_left f]
      have e : cnt F ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
    rw [ite_eq_right f,add_zero]
    let bad2 := univ.filter fun K => light B h (G K (u F)) ∧
      ¬ready G L a h F (G K (u F)) {j,u F}
    have small : bad2.card ≤ m := notReady pg bases pres room F _ ((card_insert_le ..).trans (by simp))
    apply le_trans _ (Nat.add_le_add_left small _)
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro K hk
    obtain ⟨hc,mid⟩ := mem_filter.mp hk
    by_cases k : K ∈ bad2
    · exact mem_union_right _ k
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    obtain ⟨nf,lf,ef⟩ := o.copy F (mem_union_left _ hf)
    obtain ⟨nk,lk,ek⟩ := o.copy K (mem_union_right _ hc)
    simp only [mem_insert,not_or] at nf nk
    have ne : F ≠ K := by rintro rfl; exact hot (ef ▸ mid.2)
    have tj : u F ≠ j := by
      intro e
      rw [e] at ef
      exact hot (ef ▸ (o.atFirst F hf).2)
    have rj : u K ≠ j := fun e => (o.atLast K hc).2 (by simp [V,avoidRows,e])
    refine ⟨u F,u K,⟨nf.1,nf.2.1,nk.1,nk.2.1,ne,tj,rj,
      fun e => ne (o.unique (.inl hf) (.inr hc) e),o.atFirst F hf,mid,(o.atLast K hc).1,
      lf,lk,ef,ek⟩,fun e => f (mem_union_left _ (mem_filter.mpr ⟨hf,e⟩)),
      (o.atLast K hc).2,nf.2.2,nk.2.2,?_,?_⟩
    · exact of_not_not fun d => f (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(o.atFirst F hf).2,d⟩))
    exact of_not_not fun d => k (mem_filter.mpr ⟨mem_univ _,mid.2,d⟩)
  have e := (sum_le_sum line).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at e
  have val : (∑ F, ways (fun K => T (F,K))) = ways T := by
    simp only [ways,card_filter,Fintype.sum_prod_type]
  rw [val] at e
  have w : l*n ≤ (∑ F ∈ A, cnt F) + n*b + cells G₀ G := o.count init pres.width
  have z : cells G₀ G ≤ m*n := near.trans (Nat.mul_le_mul_left _ (by omega))
  have r := Nat.mul_le_mul_left n (show l/4 + m + (1+m) + b + m ≤ l by omega)
  have v := Nat.mul_le_mul_right n first
  change n*(l/4) ≤ ways T
  linarith only [r,v,w,z,e]

end RotaHighGirth.Growing.ESpread
