module
public import RotaHighGirth.ESpreadInitial
public import RotaHighGirth.ESpreadGrid
public import RotaHighGirth.ESpreadSelect
public import RotaHighGirth.ESpreadMix

/-! Construct the simultaneous initial array without permanent estimates. -/

@[expose] public section
namespace RotaHighGirth.Growing.ESpread
open Finset Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h b A Q m P r l q d : ℕ}
    {B : Fin n → Finset E} {D : Finset (Fin n)} {Y X : Finset E}
    {L : Fin n → Finset (Fin n)} {F : Fin n → Finset E}

theorem prepare (size : ∀ i, (B i).card = n)
    (spread : SpreadRows B (20*h)) (hn : 0 < n) (hb : b < h)
    (p : Plan B h l D L F)
    (emb : Fin A × Fin d ↪ Fin n) (avoid : ∀ z, emb z ∉ D)
    (width : 2*r ≤ d) (cap : D.card + 2*(A*r) < b)
    (K : Fin A → Finset (Fin n)) (small : ∀ a, (K a).card ≤ b)
    (lights : ∀ x ∈ X, freq B x+h ≤ n) (enough : ∀ i, 5*h ≤ (B i ∩ X).card)
    (sub : Y ⊆ X) (sizes : ∀ i, 3*b ≤ (B i ∩ Y).card ∧ (B i ∩ Y).card ≤ h) :
    ∃ G, Proper B G ∧ (∀ j ∈ D, ∀ i ∈ L j, freq B (G j i)+h ≤ n) ∧
      (∀ j ∈ D, ∀ i, G j i ∉ F j) ∧
      (∀ a, ∀ t : Fin d, t.val < r → ∀ i, G (emb (a,t)) i ∉ Y) ∧
      (∀ a, ∀ t : Fin d, d ≤ t.val+r → ∀ i ∈ K a, G (emb (a,t)) i ∈ Y) := by
  let I := univ.filter fun t : Fin d => t.val < r
  let J := univ.filter fun t : Fin d => d ≤ t.val+r
  have shortI : I.card ≤ r := by
    rw [← card_range r]
    exact card_le_card_of_injOn Fin.val (fun _ ht => mem_range.mpr (mem_filter.mp ht).2)
      (fun _ _ _ _ eq => Fin.ext eq)
  have shortJ : J.card ≤ r := by
    rw [← card_range r]
    apply card_le_card_of_injOn (fun t : Fin d => d-1-t.val)
    · intro t ht
      have := (mem_filter.mp ht).2
      exact mem_range.mpr (by dsimp; omega)
    intro t _ u _ eq
    dsimp at eq
    exact Fin.ext (by omega)
  let T := (univ ×ˢ J).image emb
  let U := (univ ×ˢ I).image emb
  have dis : ∀ j ∈ T ∪ U, j ∉ D := by
    intro j hj
    rcases mem_union.mp hj with ht|hu
    · obtain ⟨z,_,rfl⟩ := mem_image.mp ht
      exact avoid z
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    exact avoid z
  have sep : Disjoint T U := by
    apply disjoint_left.mpr
    intro j ht hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨w,hw,eq⟩ := mem_image.mp hu
    have e := emb.injective eq
    subst w
    have := (mem_filter.mp (mem_product.mp hz).2).2
    have := (mem_filter.mp (mem_product.mp hw).2).2
    omega
  have short : (D ∪ (T ∪ U)).card < b := by
    have c (S : Finset (Fin d)) (hs : S.card ≤ r) : ((univ ×ˢ S).image emb).card ≤ A*r := by
      apply card_image_le.trans
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_left _ hs
    have t : T.card ≤ A*r := c J shortJ
    have u : U.card ≤ A*r := c I shortI
    have := card_union_le T U
    have := card_union_le D (T ∪ U)
    omega
  let K' := Function.extend emb (fun z => K z.1) (fun _ => ∅)
  have ke (z) : K' (emb z) = K z.1 := by simp [K',Function.Injective.extend_apply emb.injective]
  have few (j) (hj : j ∈ T) : (K' j).card ≤ b := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hj
    rw [ke]
    exact small z.1
  obtain ⟨G,pg,ok,free,t,u⟩ := planGrid size spread hn hb p dis sep short few lights enough sub sizes
  refine ⟨G,pg,ok,free,?_,?_⟩
  · intro a s hs
    exact u _ (mem_image.mpr ⟨(a,s),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,hs⟩⟩,rfl⟩)
  intro a s hs i hi
  exact t _ (mem_image.mpr ⟨(a,s),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,hs⟩⟩,rfl⟩) i (by rw [ke]; exact hi)


structure Scales (n h b q l A P Q r : ℕ) : Prop where
  hn : 0 < n
  hb : b < h
  hh : 2560000 ≤ h
  cube : n^2 ≤ h^3
  hq : 5*n ≤ q*h
  small : q ≤ n
  choose : 4*b*n ≤ h^2
  big : 256*n^3 < b^4
  pr : 0 < r
  pp : 2 ≤ P
  pq : P ≤ Q
  fits : Q^A ≤ n
  active : P*(2*n) ≤ Q*b
  cap : q*q*l*q + 2*(A*r) < b
  space : A*(P*r) + q*q*l*q ≤ n
  wide : 4*(n-A*(P*r)) ≤ h
  rate : 16*Q*n*r ≤ h^2
  floor : 8*Q*l*n ≤ h^2

theorem build (size : ∀ i, (B i).card=n) (spread : SpreadRows B (20*h))
    (s : Scales n h b q l A P Q r) :
    ∃ H, Initial B H h l h l := by
  obtain ⟨hn,hb,hh,cube,hq,small,bh,big,pr,pp,pq,fits,active,cap,space,wide,rate,floor⟩ := s
  have qp : 0 < Q := by omega
  obtain ⟨D,L,W,sz,p⟩ := plan size spread hn hh cube hq small (r:=l) (by omega)
  let Z := (univ.biUnion B).filter fun x => n < freq B x+h
  let X := (univ.biUnion B) \ Z
  have high := lightSupply size spread (by omega) hn (H:=Z) (fun _ hx => (mem_filter.mp hx).2.le)
  have lights (x) (hx : x ∈ X) : freq B x+h ≤ n :=
    le_of_not_gt fun hot => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hot⟩)
  have enough (i) : 5*h ≤ (B i ∩ X).card := by
    have sub : B i \ Z ⊆ B i ∩ X := by
      intro x hx
      obtain ⟨xb,xz⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨xb,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,xb⟩,xz⟩⟩
    have := card_sdiff_add_card_inter (B i) Z
    have := card_le_card (show B i ∩ Z ⊆ Z from inter_subset_right)
    have := size i
    apply le_trans _ (card_le_card sub)
    omega
  obtain ⟨Y,sub,sizes⟩ := select B X enough
    (fun i => (card_le_card inter_subset_left).trans_eq (size i)) hn (by omega) bh big
  let m := n / Q^A + 1
  have cnt : Fintype.card (Types A Q m) = Q^A*m := by
    simp [Types]
  have pos : 0 < Q^A := by positivity
  have room : n ≤ Fintype.card (Types A Q m) := by
    rw [cnt,mul_comm]
    exact (Nat.lt_mul_div_succ n pos |>.le.trans_eq (Nat.mul_comm ..))
  have pool : Fintype.card (Types A Q m) ≤ 2*n := by
    rw [cnt,show Q^A*m = Q^A*(n/Q^A) + Q^A by unfold m; ring]
    have := Nat.mul_div_le n (Q^A)
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Types A Q m) by simpa using room)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin A × Fin (P*r)) ≤ Fintype.card (↥Dᶜ) by
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_compl,sz]; omega)
  let emb := e.trans (Function.Embedding.subtype fun j => j ∈ Dᶜ)
  have avoid (z) : emb z ∉ D := mem_compl.mp (e z).property
  let K (a) := univ.filter fun i => ((f i).1 a).val < P
  have few (a) : (K a).card ≤ b :=
    Nat.le_of_mul_le_mul_left ((activeRows f a P).trans ((Nat.mul_le_mul_left P pool).trans active)) qp
  obtain ⟨G,pg,ok,free,first,last⟩ := prepare size spread hn hb p emb avoid
    (Nat.mul_le_mul_right r pp) (by omega) K few lights enough sub sizes
  obtain ⟨H,ph,out,marked⟩ := spreadBlocks size pg pr (by omega : 0 < P) emb
    (fun i a => ((f i).1 a).val) Y first
    (fun a t ht i hi => last a t ht i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  have old (j) (hj : j ∈ D) : H j = G j := by
    apply out
    intro hit
    obtain ⟨z,_,rfl⟩ := mem_image.mp hit
    exact avoid z hj
  refine ⟨H,ph,p.ready H ph ?_ ?_,?_⟩
  · intro j hj
    rw [old j hj]; exact ok j hj
  · intro j hj
    rw [old j hj]; exact free j hj
  exact mix f emb pool pq qp (by omega) wide rate floor
    (fun j i => freq B (H j i)+h ≤ n) (fun a c t i hi => lights _ (sub (marked a c t i hi)))

end RotaHighGirth.Growing.ESpread
