module
public import RotaHighGirth.EChains

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l a H : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
    {x : E} {X Y D F K U P Q S i j t r : Fin n} {Z W : Finset (Fin n)}
variable {m q : ℕ}


def goodD (B : Fin n → Finset E) (G₀ G : Grid n E) (L : Fin n → Finset (Fin n))
    (a h m : ℕ) (Z : Finset (Fin n)) (X Y i D : Fin n) :=
  D ∉ Z ∧ i ∉ L D ∧ G X i ∉ cols G D ∧ (stained G₀ G m D).card ≤ m ∧
  (∀ j ∈ L Y, G Y j ≠ G D i) ∧ (light B h (G D i) → ready G L a h Y (G D i) {i})

theorem donors (pg : Installed B G O L h)
    (bases : ∀ i, (B i).card = n) (pres : Prescriptions B O L b h)
    (room : Room n b h l a m q) (near : cells G₀ G ≤ m*q)
    (few : Z.card ≤ m) (lit : light B h (G X i)) (Y : Fin n) :
    h/4 ≤ ways (goodD B G₀ G L a h m Z X Y i) := by
  let A := univ.filter fun D => m < (stained G₀ G m D).card
  let C := univ.filter fun D => G D i ∈ (L Y).image (G Y)
  let T := univ.filter fun D => light B h (G D i) ∧ ¬ ready G L a h Y (G D i) {i}
  have mp := room.pos
  have am : A.card ≤ m := fewStained pg bases near (by omega) room.few
  have cm : C.card ≤ b := by
    apply le_trans _ (pres.width Y)
    apply le_trans _ (card_image_le (f:=G Y))
    exact card_le_card_of_injOn (fun D => G D i) (fun _ u => (mem_filter.mp u).2)
      (rowOne pg.rows bases i).injOn
  have tm : T.card ≤ m := notReady pg bases pres room Y i (by simp)
  have bad : (Z ∪ taken L i ∪ A ∪ C ∪ T).card ≤ m+b+m+b+m :=
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
        (Nat.add_le_add few (pres.height _))) am)) cm)) tm)
  have lb := misses pg bases lit
  apply ways_shrink (B:=Z ∪ taken L i ∪ A ∪ C ∪ T) (A:=univ.filter fun D => G X i ∉ cols G D)
  · have := room.spare
    have := room.scale
    have := room.wid
    have := room.tiny
    omega
  intro D hd good
  simp only [mem_union,not_or,mem_taken] at good
  obtain ⟨⟨⟨⟨z,v⟩,u⟩,w⟩,t⟩ := good
  exact ⟨z,v,(mem_filter.mp hd).2,le_of_not_gt fun e => u (mem_filter.mpr ⟨mem_univ _,e⟩),
    fun j hj eq => w (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨j,hj,eq⟩⟩),
    fun e => of_not_not fun e' => t (mem_filter.mpr ⟨mem_univ _,e,e'⟩)⟩

set_option maxHeartbeats 900000 in
theorem tupleCount (pg : Installed B G O L h) (init : Initial B G₀ h l h l)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pres : Prescriptions B O L b h) (room : Room n b h l a m q)
    (near : cells G₀ G ≤ m*q) (few : Z.card ≤ m) (skip : W.card ≤ m)
    (free : i ∉ L X) (heavy : ¬light B h (G X i) → Function.Injective (G X))
    (zy : Y ∈ Z) :
    (h/4)*(n*(l/4)*((l/4)*(h/4)*(h/4)*(h/4))) ≤ ways (Suitable B G L a h Z W X Y i) := by
  have mp := room.pos
  have hl := room.scale
  have sp := room.spare
  have hn := room.cap
  by_cases lit : light B h (G X i)
  swap
  · have clean : (stained G₀ G m X).card ≤ m :=
      (card_le_card_of_injOn (G X) (fun _ u => (mem_filter.mp u).2) (heavy lit).injOn).trans
        ((fewUnlucky near (by omega)).trans room.tiny)
    apply le_trans (Nat.mul_le_mul_right _ (show h/4 ≤ n by omega))
    apply ways_pad
    intro D
    apply le_trans (chains pg init bases spread pres room near (by omega : Z.card ≤ m+1)
      skip lit free rfl clean i Y)
    apply ways_mono
    rintro ⟨F,K,U,P,Q,S⟩ c
    exact .inl ⟨lit,c⟩
  apply ways_take (donors pg bases pres room near few lit Y)
  rintro D ⟨z,v,miss,clean,clear,rd⟩
  by_cases case1 : G D i ∉ cols G Y ∨ light B h (G D i)
  · have good : ready G L a h Y (G D i) {i} := by
      rcases case1 with out|u
      · have eq : passes G L a Y (G D i) {i} = univ :=
          filter_true_of_mem fun _ _ => Or.inl out
        unfold ready
        rw [eq,card_univ,Fintype.card_fin]
        omega
      exact rd u
    have few' := card_insert_le D Z
    have le : n*(l/4)*((l/4)*(h/4)*(h/4)*(h/4)) ≤ n*(n*(n*((h/4)*(n*n)))) := by
      rw [mul_assoc n]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) ?_)
      rw [mul_assoc,mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul le_rfl (Nat.mul_le_mul (by omega) (by omega)))
    apply le_trans le
    apply ways_pad; intro F
    apply ways_pad; intro K
    apply ways_pad; intro U
    apply ways_take (good.many (Z:=insert D Z) (by omega))
    rintro P ⟨p,t⟩
    apply ways_pad; intro Q
    apply le_trans (Fintype.card_fin n).symm.le
    exact ways_all fun S => Or.inr ⟨lit,z,v,miss,Or.inl ⟨p,case1,t⟩⟩
  push Not at case1
  obtain ⟨j,_,e⟩ := mem_image.mp case1.1
  have ji : j ≠ i := by
    intro ji; subst j
    exact z ((rowOne pg.rows bases i e) ▸ zy)
  have fj : j ∉ L Y := fun u => clear _ u e
  apply le_trans (chains pg init bases spread pres room near
    ((card_insert_le D Z).trans (by omega)) skip case1.2 fj e clean i Y)
  apply ways_mono
  rintro ⟨F,K,U,P,Q,S⟩ ⟨t,r,c⟩
  exact .inr ⟨lit,z,v,miss,Or.inr ⟨case1.2,j,t,r,ji,fj,e,c⟩⟩

theorem suitable_many (pg : Installed B G O L (n/H))
    (init : Initial B G₀ (n/H) (n/H^20) (n/H) (n/H^20))
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*(n/H)))
    (pres : Prescriptions B O L b (n/H)) (large : 2560000 ≤ H) (nn : H^200 ≤ n)
    (small : H^100*b ≤ n) (near : H^100*cells G₀ G ≤ n*n)
    (few : H^90*Z.card ≤ n) (skip : H^90*W.card ≤ n) (free : i ∉ L X)
    (heavy : ¬light B (n/H) (G X i) → Function.Injective (G X))
    (_zx : X ∈ Z) (zy : Y ∈ Z) :
    n^7 ≤ H^90*(univ.filter (Suitable B G L (H^50) (n/H) Z W X Y i)).card := by
  obtain ⟨room,lim,bound,_,h,l⟩ := tupleRoom large nn small
  have cnt := tupleCount pg init bases spread pres room (bound _ near) (lim _ few) (lim _ skip) free heavy zy
  have step := Nat.mul_le_mul h (Nat.mul_le_mul (Nat.mul_le_mul (le_refl n) l)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l h) h) h))
  apply le_trans _ (Nat.mul_le_mul_left (H^90) cnt)
  rw [show n^7 = n*(n*n*(n*n*n*n)) by ring]
  apply step.trans
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (show 0 < H by omega) (by decide : 50 ≤ 90)))
  exact le_of_eq (by ring)

end RotaHighGirth.Growing.ESpread
