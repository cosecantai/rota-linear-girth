module
public import RotaHighGirth.EInstallMove

/-! Distance budget for repeated repairs. One pass counts only heavy
labels, the second counts all distinct labels. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}

def value (P : E → Prop) [DecidablePred P] (G : Grid n E) :=
  ∑ j, ((cols G j).filter P).card

theorem valueUpper (P : E → Prop) [DecidablePred P] (pg : Proper B G₀)
    (bases : ∀ i, (B i).card = n) (rows : ∀ i, univ.image (fun j => G j i) = B i) :
    value P G ≤ value P G₀ := by
  have eq (f : Fin n → E) :
      (univ.image f).filter P = (univ.filter fun i => P (f i)).image f := by
    ext x
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,v⟩
      exact ⟨i,v,rfl⟩
    rintro ⟨i,v,rfl⟩
    exact ⟨⟨i,rfl⟩,v⟩
  have rowEq (W : Grid n E) (cover : ∀ i, univ.image (fun j => W j i) = B i) :
      (∑ j, (univ.filter fun i => P (W j i)).card) = ∑ i, ((B i).filter P).card := by
    rw [← countEdges]
    apply sum_congr rfl
    intro i _
    rw [← cover,eq,card_image_of_injective _ (rowOne cover bases i)]
  refine le_trans ?_ (le_of_eq ((rowEq G rows).trans
    ((rowEq G₀ pg.rows).symm.trans ?_)))
  · exact sum_le_sum fun j _ => by rw [cols,eq]; exact card_image_le
  exact sum_congr rfl fun j _ => by rw [cols,eq,card_image_of_injective _ (pg.injective j)]

theorem valueGap (P : E → Prop) [DecidablePred P] (G V : Grid n E) :
    value P G ≤ value P V + cells G V := by
  unfold value cells
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  let s := univ.filter fun i => G j i ≠ V j i
  have sub : (cols G j).filter P ⊆ (cols V j).filter P ∪ s.image (G j) := by
    intro x m
    obtain ⟨q,p⟩ := mem_filter.mp m
    obtain ⟨i,_,rfl⟩ := mem_image.mp q
    by_cases e : G j i = V j i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,e.symm⟩,p⟩)
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem iterateRepair (P : E → Prop) [DecidablePred P] (pred done : Grid n E → Prop)
    (pg : Proper B G₀) (bases : ∀ i, (B i).card = n)
    (rows : ∀ V, pred V → ∀ i, univ.image (fun j => V j i) = B i)
    (start : pred G) (d cost : ℕ) (near : cells G₀ G ≤ d)
    (step : ∀ V, pred V → cells G₀ V ≤ d*(cost+1) → ¬ done V →
      ∃ U, pred U ∧ cells V U ≤ cost ∧ value P V < value P U) :
    ∃ V, pred V ∧ done V ∧ cells G₀ V ≤ d*(cost+1) := by
  let ok g := ∃ V, pred V ∧ g = value P V ∧
    cells G₀ V + cost*value P G ≤ d + cost*g
  let s := (range (value P G₀ + 1)).filter ok
  have member g (w : ok g) : g ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),w⟩
    obtain ⟨V,p,rfl,_⟩ := w
    exact valueUpper P pg bases (rows V p)
  have non : s.Nonempty := ⟨_,member _ ⟨G,start,rfl,Nat.add_le_add_right near _⟩⟩
  obtain ⟨v,m,mx⟩ := exists_max_image s id non
  obtain ⟨V,p,rfl,ineq⟩ := (mem_filter.mp m).2
  have cap : cells G₀ V ≤ d*(cost+1) := by
    have bound := Nat.mul_le_mul_left cost ((valueUpper P pg bases (rows V p)).trans
      ((valueGap P G₀ G).trans (Nat.add_le_add_left near _)))
    rw [mul_add,mul_comm cost d] at bound
    rw [mul_add,mul_one]
    omega
  refine ⟨V,p,?_,cap⟩
  by_contra fail
  obtain ⟨U,q,dist,more⟩ := step V p cap fail
  apply more.not_ge
  apply mx
  apply member
  refine ⟨U,q,rfl,?_⟩
  have a := (cells_triangle G₀ V U).trans (Nat.add_le_add_left dist _)
  have c := Nat.mul_le_mul_left cost more
  rw [Nat.mul_succ] at c
  change cells G₀ U + cost*value P G ≤ d + cost*value P U
  omega

theorem repairHeavy (init : Initial B G₀ h l h l)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pos : 0 < h) (pres : Prescriptions B O L b h) (small : b ≤ h)
    (start : Installed B G O L h) (near : cells G₀ G ≤ n*(3*b))
    (room : 22*b < l) :
    ∃ V, Installed B V O L h ∧ HeavyProper B V h ∧ cells G₀ V ≤ n*(21*b) := by
  rw [show n*(21*b) = n*(3*b)*(6+1) by ring]
  refine iterateRepair (fun x => ¬light B h x) (fun V => Installed B V O L h)
    (fun V => HeavyProper B V h) init.proper bases (fun _ p => p.rows)
    start _ _ near ?_
  intro V pg cost fail
  unfold HeavyProper at fail
  push Not at fail
  obtain ⟨X,i,r,hot,eq,ne⟩ := fail
  obtain ⟨t,free,id⟩ := duplicateFree pg.keeps pres eq ne
  obtain ⟨D,miss⟩ := omission pg.rows bases eq ne
  have dup : 2 ≤ tally V X {V X i} := by
    by_contra! bad
    exact ne (card_le_one.mp (show tally V X {V X i} ≤ 1 by omega) i
      (mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr rfl⟩) r
      (mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr eq.symm⟩))
  have far : n*b + cells G₀ V < l*n := by
    have c := Nat.mul_lt_mul_of_pos_right room (Fin.pos X)
    rw [show 22*b*n = n*b+n*(3*b)*(6+1) by ring] at c
    omega
  obtain ⟨F,K,u,v,p⟩ := pg.relay init bases spread pos pres small hot free id far D
  obtain ⟨W,w,dist,inc,hit⟩ := p.improve pg free id hot dup miss
  refine ⟨W,w,dist,?_⟩
  unfold value
  apply sum_lt_sum (fun j _ => card_le_card (inc j))
  exact ⟨D,mem_univ _,card_lt_card ⟨inc D,fun m => miss (mem_filter.mp (m hit)).1⟩⟩

end RotaHighGirth.Growing.ESpread
