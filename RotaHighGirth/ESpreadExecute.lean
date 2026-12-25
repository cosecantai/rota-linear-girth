module
public import RotaHighGirth.ESpreadChain
public import RotaHighGirth.ELightChain

/-! Execute every suitable ordered tuple, selecting the appropriate
case and the subset of helper paths which actually switch. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n b h l a H : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E} {L : Fin n → Finset (Fin n)}
  {X Y D F K U P Q S i j t r : Fin n} {Z W Z' W' : Finset (Fin n)}
  {c : Choices n}

theorem executeChoices : ExecuteChoices M B O L a h b := by
  intro V G X Y i Z W Z' W' c d ok budget
  obtain ⟨D,F,K,U,P,Q,S⟩ := c
  unfold Suitable at ok
  rcases ok with ⟨_,t,r,ch⟩ | ⟨_,nd,free,out,alt⟩
  · obtain ⟨N,res⟩ := chainResult ch d.freeX d.freeY d.zx d.zy d.zx d.distinct
      (.inl ⟨rfl,rfl,rfl⟩)
    have ch' : Chain B G L a h (insert X Z') W' (G X i) i i X Y X F K U P Q S t r := by
      rwa [insert_eq_of_mem d.zx]
    exact d.chain ch' d.distinct rfl (.inl ⟨rfl,rfl⟩) res budget D (fun h => False.elim (h rfl))
  have dx : D ≠ X := fun e => nd (e.symm ▸ d.zx)
  have dy : D ≠ Y := fun e => nd (e.symm ▸ d.zy)
  rcases alt with ⟨np,_,test⟩ | ⟨_,j,t,r,ji,jf,eq,ch⟩
  · obtain ⟨pd,pz⟩ := not_or.mp (mt mem_insert.mpr np)
    have px : P ≠ X := fun e => pz (e.symm ▸ d.zx)
    have py : P ≠ Y := fun e => pz (e.symm ▸ d.zy)
    obtain ⟨N,res⟩ := directResult d.freeX d.freeY free dx dy px py pd test
    exact d.direct nd np out res budget F K U Q S
  obtain ⟨N,res⟩ := chainResult ch d.freeX d.freeY (mem_insert_of_mem d.zx) (mem_insert_of_mem d.zy)
    (mem_insert_self ..) dy (.inr ⟨dx,ji,free,jf,rfl,eq⟩)
  exact d.chain ch dy rfl (.inr ⟨nd,eq,out⟩) res budget D (fun _ => rfl)

variable {k A C : ℕ}

theorem groupedMoves (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (large : 2560000 ≤ H) (nn : H^200 ≤ n) (ka : k ≤ A)
    (few : H^100*A ≤ n) (close : H^100*C ≤ n*n)
    (density : DenseChoices B O L G₀ H) :
    GroupMoves M B O L G₀ (H^120) (H^100) A C :=
  groupOfChoices rk rows hg large nn ka few close density executeChoices

end RotaHighGirth.Growing.ESpread
