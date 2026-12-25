module
public import RotaHighGirth.GrowingTransfer
public import RotaHighGirth.GrowingThird

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k h r : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v : Fin n}
variable {L : Fin n → Finset (Fin n)} {F : Active M n} {H : Finset E} {S : Finset (Fin n)}

variable {w b ℓ : ℕ}

theorem Fitted.third (fit : Fitted F B G L O u v 3)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k) (hk : 1 ≤ k) (big : 1000*(k+1) ≤ h)
    (wide : 1000*k ≤ w) (scale : 1000*n ≤ w*h)
    (many : 300*h ≤ F.I.card) (z : Fin n) (missing : 2*w ≤ (F.missing (cols G z)).card) :
    False := by
  obtain ⟨zu,zv⟩ := thirdDistinct fit.first fit.second (by omega :
    0 < (F.missing (cols G z)).card)
  rcases thirdOrientation rk hg F (fit.opt.proper.size z) many missing big wide hk with ok | rev
  · obtain ⟨D,loss⟩ := fit.branches rk rows hg lock zu zv (by decide)
    exact ok.impossible rk hg hk big wide scale D loss
  obtain ⟨i,hi,all⟩ := rev
  obtain ⟨F',reverse⟩ := F.flip rk hi (fun x hx => by
    obtain ⟨hxI,ne,miss,ncol⟩ := mem_filter.mp hx
    exact fit.block rk hi hxI ne miss ncol (by decide))
  have fit' := fit.reverse rk hi reverse (by decide)
  obtain ⟨D,loss⟩ := fit'.branches rk rows hg lock zv zu (by decide)
  have same : cols (move G u v (F.P i)) z = cols G z := by rw [cols,moveOther zu zv]; rfl
  have margin := all F' reverse
  rw [← same] at margin
  exact margin.impossible rk hg hk big wide scale D loss

/-- A joint omission guarantee on the reserved columns need only hold
for light labels with few requests. -/
def Joint (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (H : Finset E) (b ℓ : ℕ) : Prop :=
  ∀ x y, x ∉ H → y ∉ H →
    freq (fun j => (L j).image (O j)) x ≤ b → freq (fun j => (L j).image (O j)) y ≤ b →
    ℓ ≤ (S.filter fun j => x ∉ cols O j ∧ y ∉ cols O j).card

theorem Balanced.impossible (ref : Balanced B O L H S k h)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (joint : Joint O L S H b ℓ) (cut : k*n ≤ b*h)
    (supply : k*n ≤ ℓ*h) (room : w*S.card ≤ 100*k*n) (wide : 1000*k ≤ w)
    (scale : 1000*n ≤ w*h) (fit : Fitted F B G L O u v 1) (many : 3*k ≤ F.I.card) :
    False := by
  obtain ⟨G',a,d,F',fit',lots,ha,hb,close⟩ := ref.amplify rk rows hg fit many
  let A (j : Fin n) := (L j).image (O j)
  have mark : ∑ e ∈ F'.A ∪ F'.B, freq A e ≤ k*n := by
    unfold freq
    rw [countEdges]
    have low (j : Fin n) : ((F'.A ∪ F'.B).filter (fun e => e ∈ A j)).card ≤ k :=
      (card_le_card (fun _ he => (mem_filter.mp he).2 : _ ⊆ A j)).trans
        (card_image_le.trans (ref.lock j))
    simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_comm n] using
      (sum_le_sum (s := univ) fun j _ => low j)
  have enough : k*n ≤ 10*b*h := cut.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨I,sub,size,eligible⟩ := trimRequests F' H (freq A) lots ha hb mark enough
  let T := F'.restrict I sub
  have pair (i : E) (hi : i ∈ T.I) :
      ℓ ≤ (S.filter fun j => i ∉ cols O j ∧ T.b i ∉ cols O j).card := by
    obtain ⟨x,y,c,d⟩ := eligible i hi
    exact joint i (F'.b i) x y c d
  have many' : 300*h ≤ T.I.card := size
  obtain ⟨z,_,miss⟩ := reservedThird T pair close many' supply room ref.pos (Fin.pos a)
  exact (fit'.restrict I sub).third rk rows hg ref.lock ref.pos ref.big wide scale many' z miss

end RotaHighGirth.Growing
