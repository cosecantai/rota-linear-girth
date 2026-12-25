module
public import RotaHighGirth.ESpreadMoment
public import RotaHighGirth.ESpreadRelocate

/-! The product row types force a uniform lower bound on the number
of light entries in every large rectangle simultaneously. -/

@[expose] public section
namespace RotaHighGirth.Growing.ESpread
open Finset
open scoped Classical
variable {A Q P m n h u r : ℕ}

theorem mix (f : Fin n ↪ Types A Q m) (emb : Fin A × Fin (P*r) ↪ Fin n)
    (pool : Fintype.card (Types A Q m) ≤ 2*n)
    (pq : P ≤ Q) (qp : 0 < Q) (hp : 0 < h)
    (wide : 4*(n-A*(P*r)) ≤ h) (rate : 16*Q*n*r ≤ h^2) (floor : 8*Q*u*n ≤ h^2)
    (light : Fin n → Fin n → Prop) [∀ j i, Decidable (light j i)]
    (mark : ∀ a, ∀ c : Fin P, ∀ s : Fin r, ∀ i, ((f i).1 a).val = c.val →
      light (emb (a,finProdFinEquiv (c,s))) i)
    (R C : Finset (Fin n)) (rows : h ≤ R.card) (cols : h ≤ C.card) :
    u*n ≤ ∑ j ∈ C, (R.filter (light j)).card := by
  let low := univ.filter fun p : Fin A × Fin (P*r) =>
    4*Q*(R.filter (light (emb p))).card ≤ R.card
  let key (p : Fin A × Fin (P*r)) : (Fin A × Fin Q) × Fin r :=
    ((p.1,Fin.castLE pq (finProdFinEquiv.symm p.2).1),(finProdFinEquiv.symm p.2).2)
  have maps : Set.MapsTo key low (weak f R ×ˢ (univ : Finset (Fin r)) : Finset ((Fin A × Fin Q) × Fin r)) := by
    intro p hp'
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    apply le_trans _ (mem_filter.mp hp').2
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨ir,x⟩ := mem_filter.mp hi
    have y := mark p.1 (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2 i
      (congrArg Fin.val x)
    rw [Prod.mk.eta,Equiv.apply_symm_apply,Prod.mk.eta] at y
    exact mem_filter.mpr ⟨ir,y⟩
  have inj : Function.Injective key := by
    intro p q eq
    have e := congrArg Prod.fst eq
    refine Prod.ext (congrArg (fun z : Fin A × Fin Q => z.1) e) (finProdFinEquiv.symm.injective (Prod.ext ?_ ?_))
    · exact Fin.ext (congrArg (fun z : Fin A × Fin Q => z.2.val) e)
    exact congrArg (fun z : (Fin A × Fin Q) × Fin r => z.2) eq
  have bound := card_le_card_of_injOn key maps inj.injOn
  rw [card_product,card_univ,Fintype.card_fin] at bound
  have few : 4*low.card ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ hp
    have a := (Nat.mul_le_mul_left _ rows).trans (weakBound f R)
    have w := a.trans (Nat.mul_le_mul_left _ pool)
    linarith only [rate,Nat.mul_le_mul_right r w,Nat.mul_le_mul_right h bound]
  let skip := (univ.image emb)ᶜ ∪ low.image emb
  have skipped : 2*skip.card ≤ h := by
    have z := card_union_le (univ.image emb)ᶜ (low.image emb)
    rw [card_compl,Fintype.card_fin,card_image_of_injective _ emb.injective,
      card_image_of_injective _ emb.injective,card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin] at z
    unfold skip; omega
  have kept : h ≤ 2*(C \ skip).card := by
    have := card_le_card (show C ∩ skip ⊆ skip from inter_subset_right)
    have eq := card_sdiff_add_card_inter C skip
    omega
  have total : (C \ skip).card*h ≤ 4*Q*∑ j ∈ C, (R.filter (light j)).card := by
    calc
      _ = ∑ _j ∈ C \ skip, h := by simp
      _ ≤ 4*Q*∑ j ∈ C \ skip, (R.filter (light j)).card := by
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        have out := (mem_sdiff.mp hj).2
        have hit : j ∈ univ.image emb := by
          by_contra no
          exact out (mem_union_left _ (mem_compl.mpr no))
        obtain ⟨p,_,rfl⟩ := mem_image.mp hit
        apply rows.trans; apply le_of_not_ge
        intro bad
        exact out (mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,bad⟩,rfl⟩))
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*Q by omega)
  linarith only [total,Nat.mul_le_mul_right h kept,floor]

end RotaHighGirth.Growing.ESpread
