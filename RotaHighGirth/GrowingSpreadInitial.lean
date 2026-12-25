module

public import RotaHighGirth.GrowingPairs
public import RotaHighGirth.GrowingExceptions
public import RotaHighGirth.GrowingDense

/-! Part II.2. The initial large-spread grid with marked cells. -/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset Matroid
variable {E : Type*} [DecidableEq E] {n k h q b l G U M : ℕ}
variable {B : Fin n → Finset E} {N : Matroid E}

/-- Distribute bases of a contraction, force the resulting label requests
and freeze exactly those requests in the resulting proper grid. For the
eligible light labels the joint omissions are all in S. -/
theorem spreadInitial (rk : N.eRank = n) (rows : ∀ i, N.IsBase (B i))
    (hg : Girth N n k) (spread : SpreadRows B (1000*h))
    (hk : 1 ≤ k) (kh : k ≤ h) (scale : k*n ≤ h*h)
    (big : 2560000 ≤ h) (cube : n^2 ≤ h^3) (small : 1000*h ≤ n)
    (colors : 5*n ≤ q*h) (qsmall : q ≤ n) (bd : b ≤ 10*h)
    (slots : q*q*(l+2*b) < h) (cap : M ≤ h) (short : G*96 ≤ 49*h)
    (pos : 0 < G) (space : 4*n ≤ G*U) (conflict : 4*k^2 ≤ G)
    (risk : n^2*G*(2*M)^96 < G^96)
    (room : 2*(U*(k+k*n/(M+1))) ≤ M+1)
    (load : U*(k+k*n/(M+1)) ≤ 50*h) :
    ∃ (F : Set E) (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n))
      (S : Finset (Fin n)), F ⊆ N.E ∧
      (∀ H : Set E, N.closure H = H →
        2*(k+1)*(∑ i, away (B i) H) ≤ 1000*h*n → F ⊆ H) ∧
      Proper B O ∧ (∀ j, (L j).card ≤ k) ∧
      (∀ j, N.E ⊆ N.closure (↑((L j).image (O j)) ∪ F)) ∧
      S.card = q*q*(l+2*b) ∧
      ∀ x y, freq B x+h ≤ n → freq B y+h ≤ n →
        freq (fun j => (L j).image (O j)) x ≤ b →
        freq (fun j => (L j).image (O j)) y ≤ b →
        l ≤ (S.filter fun j => x ∉ cols O j ∧ y ∉ cols O j).card := by
  obtain ⟨F,ground,high,core⟩ := denseCoreOfSpread rk rows hg (k+1) (1000*h*n)
    (fun T _ sz => by rw [mul_comm (k+1)]; exact Nat.mul_le_mul_right _ (spread T sz))
  have dense (H : Set E) (closed : N.closure H = H)
      (cost : 2*(k+1)*(∑ i, away (B i) H) ≤ 1000*h*n) : F ⊆ H := by
    apply core H closed
    have nz : 0 < 1000*h*n := Nat.mul_pos (by omega) (by omega)
    rw [mul_assoc, mul_comm (k+1)] at cost
    omega
  obtain ⟨P,J,arr,cl,rw,inj,span⟩ := reserve rk rows hk (by omega) high
  obtain ⟨O,S,pg,keep,sz,pairs⟩ := fill (fun i => baseSize rk (rows i)) arr inj cl rw
    spread kh scale big cube small colors qsmall bd slots cap short pos space conflict risk room load
  obtain ⟨L,ll,eq⟩ := reduceLocks (G := O) (O := O) (J := fun _ => univ) cl
    (fun j => (pg.injective j).injOn) keep (fun _ _ _ => rfl)
  refine ⟨F,O,L,S,ground,dense,pg,ll,?_,sz,?_⟩
  · intro j
    rw [eq]
    exact span j
  · simp only [eq]
    exact pairs

end RotaHighGirth.Growing.Request
