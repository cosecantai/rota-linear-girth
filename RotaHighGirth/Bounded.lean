module

public import RotaHighGirth.Reverse

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n : ℕ}

/-- G is indexed column first, then row. -/
def cols (G : Fin n → Fin n → E) (j : Fin n) := univ.image (G j)

structure Proper (B : Fin n → Finset E) (G : Fin n → Fin n → E) : Prop where
  injective : ∀ j, Function.Injective (G j)
  rows : ∀ i, univ.image (fun j => G j i) = B i

def Full (M : Matroid E) (B : Fin n → Finset E) : Prop :=
  ∃ G, Proper B G ∧ ∀ j, M.IsBase (cols G j)

variable {B : Fin n → Finset E} {G : Fin n → Fin n → E}
theorem Proper.size (pg : Proper B G) (j : Fin n) : (cols G j).card = n := by
  rw [cols,card_image_of_injective _ (pg.injective j),card_univ,Fintype.card_fin]

theorem Proper.frequency (pg : Proper B G) (size : ∀ i, (B i).card = n) (e : E) :
    freq (cols G) e = freq B e := by
  have aux (f : Fin n → E) (hf : Set.InjOn f (univ : Finset (Fin n))) :
      (if e ∈ univ.image f then 1 else 0 : ℕ) =
      ∑ i, if f i = e then 1 else 0 := by
    rw [← card_filter]
    by_cases h : e ∈ univ.image f
    · rw [ite_eq_left h]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have eq : (univ.filter fun j => f j = f i) = {i} := by
        ext j
        simp [show f j = f i ↔ j = i from ⟨fun h => hf (mem_univ _) hi h,congrArg _⟩]
      rw [eq,card_singleton]
    · rw [ite_eq_right h]
      symm
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi =>
        h (mem_image.mpr ⟨i,mem_filter.mp hi⟩))
  unfold freq
  rw [card_filter,card_filter]
  calc
    _ = ∑ j, ∑ i, if G j i = e then 1 else 0 :=
      sum_congr rfl fun j _ => aux (G j) (pg.injective j).injOn
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← pg.rows i]
      exact (aux (fun j => G j i) (card_image_iff.mp (by
        rw [pg.rows,size,card_univ,Fintype.card_fin]))).symm

theorem existsProper (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) :
    ∃ G, Proper B G := by
  obtain ⟨G,hinj,hr⟩ := properGrid B n (fun i => baseSize rk (rows i))
    (fun e => by simpa [freq] using card_le_univ (univ.filter fun i => e ∈ B i))
  exact ⟨G,hinj,hr⟩

def Near (M : Matroid E) (A : Finset E) := ∃ x ∈ A, M.Indep (A.erase x)
noncomputable def price (M : Matroid E) (A : Finset E) :=
  if M.IsBase A then 0 else if Near M A then 2 else 5

/-- Work with an integer-valued cost. A deficiency-one column is dependent,
but becomes independent after deleting an element. -/
noncomputable def cost (M : Matroid E) (G : Fin n → Fin n → E) : ℕ :=
  ∑ j, price M (cols G j)

def Cheapest (M : Matroid E) (B : Fin n → Finset E) (G : Fin n → Fin n → E) : Prop :=
  Proper B G ∧ ∀ G', Proper B G' → cost M G ≤ cost M G'

theorem existsCheapest (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) :
    ∃ G, Cheapest M B G := by
  obtain ⟨G,pg⟩ := existsProper rk rows
  have ex : ∃ k : ℕ, ∃ H, Proper B H ∧ cost M H = k := ⟨_,G,pg,rfl⟩
  obtain ⟨H,ph,h⟩ := Nat.find_spec ex
  exact ⟨H,ph,fun H' ph' => h.trans_le (Nat.find_min' ex ⟨_,ph',rfl⟩)⟩

/-- Branch data at the initial orientation and after each single reversal.
Only third columns missing at least one active pair are needed. -/
structure Supported (F : Active M n) (C : Finset E) : Prop where
  direct : Nonempty (Branches F C)
  reversed : ∀ i ∈ F.I, ∀ F' : Active M n, F.ReverseAt i F' → Nonempty (Branches F' C)

theorem Supported.orient {F : Active M n} {C : Finset E}
    (hs : Supported F C) (rk : M.eRank = n) (hg : HighGirth M n)
    {l : ℕ} (large : 2*l+1 ≤ F.I.card) :
    ∃ F' : Active M n, Nonempty (Branches F' C) ∧
      F.I.card ≤ F'.I.card + 3 ∧ (F.missing C).card ≤ (F'.missing C).card + 3 ∧
      l ≤ (C \ F'.B).card := by
  by_cases h : l ≤ (C \ F.B).card
  · exact ⟨F,hs.direct,by omega,by omega,h⟩
  obtain ⟨D⟩ := hs.direct
  obtain ⟨i,hi,loss⟩ := F.remaining rk hg (card_pos.mp (by omega))
  obtain ⟨F',rev⟩ := F.flip rk hi (fun x hx => by
    obtain ⟨hxI,ne,miss,ncol⟩ := mem_filter.mp hx
    exact D.blockP i hi x hxI ne miss ncol)
  obtain ⟨a,b,c⟩ := F.reverseBounds rk rev loss D.sizeC
  exact ⟨F',hs.reversed i hi _ rev,a,b,by omega⟩

structure Scene (M : Matroid E) (B : Fin n → Finset E) where
  grid : Fin n → Fin n → E
  proper : Proper B grid
  fan : Active M n
  positions : ∃ a b, cols grid a = fan.A ∧ cols grid b = fan.B
  support : ∀ j, (fan.missing (cols grid j)).Nonempty → Supported fan (cols grid j)

theorem Scene.joint (S : Scene M B) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (cap : ∀ e, 0 < freq B e → 2 * freq B e + 240 ≤ n) (many : n < 6 * S.fan.I.card) :
    ∃ j, 40 < (S.fan.missing (cols S.grid j)).card := by
  let A (e : E) := univ.filter fun j => e ∈ cols S.grid j
  obtain ⟨a,b,ha,hb⟩ := S.positions
  have bound (e : E) (j : Fin n) (he : e ∈ cols S.grid j) : 2*(A e).card + 240 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    change 2 * freq (cols S.grid) e + 240 ≤ n
    rw [S.proper.frequency (fun i => baseSize rk (rows i))]
    apply cap
    rw [← S.proper.frequency (fun i => baseSize rk (rows i))]
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have low : S.fan.I.card * 240 ≤ ∑ j, (S.fan.missing (cols S.grid j)).card := by
    unfold Active.missing
    rw [countEdges]
    calc
      _ = ∑ _x ∈ S.fan.I, 240 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have eq : (A x ∪ A (S.fan.b x))ᶜ =
            (univ.filter fun j => x ∉ cols S.grid j ∧ S.fan.b x ∉ cols S.grid j) := by
          ext j
          simp [A]
        rw [← eq]
        exact absentPair _ _ (bound x a (by rw [ha]; exact (mem_sdiff.mp (S.fan.src hx)).1))
          (bound _ b (by rw [hb]; exact (mem_sdiff.mp (S.fan.dst _ hx)).1))
  by_contra! bad
  have high := sum_le_sum (s := univ) (fun j _ => bad j)
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at high
  omega

theorem Scene.noCap (S : Scene M B) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (hn : 242 ≤ n) (cap : ∀ e, 0 < freq B e → 2 * freq B e + 240 ≤ n)
    (many : n + 18 < 6 * S.fan.I.card) : False := by
  obtain ⟨j,hj⟩ := S.joint rk rows cap (by omega)
  have hs := S.support j (card_pos.mp (by omega))
  obtain ⟨F,⟨D⟩,nt,nk,nd⟩ := hs.orient rk hg (l := (n+11)/12) (by omega)
  have hu : n ≤ 6 * F.I.card := by omega
  have hv : n ≤ 12 * (cols S.grid j \ F.B).card := by omega
  have low := D.lower rk hg
  have big : F.I.card < D.total := by
    have hu' := Nat.mul_le_mul_right (cols S.grid j \ F.B).card
      (show 40 ≤ F.I.card by omega)
    have hv' := Nat.mul_le_mul_left F.I.card
      (show 20 ≤ (cols S.grid j \ F.B).card by omega)
    omega
  exact impossibleCount hn hu hv (by omega : 37 < (F.missing (cols S.grid j)).card) low
    (D.upper rk hg big)

end RotaHighGirth
