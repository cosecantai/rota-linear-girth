module
public import RotaHighGirth.EInstallSupply

/-! Heavy moves use a positive density of ordered pairs of auxiliary
columns, even after prescribed and changed cells are discarded. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {Z W A C : Finset (Fin n)} {u : Fin n → Fin n}

theorem Options.count (o : Options B G L h x i D Z W A C u)
    (init : Initial B G₀ h l h l) (width : ∀ j, (L j).card ≤ b) :
    l*n ≤ (∑ F ∈ A, (C.filter fun K => usable B G L h K (u F)).card) +
      n*b + cells G₀ G := by
  have inj : Set.InjOn u (↑A : Set (Fin n)) :=
    fun _ a _ c e => o.unique (.inl a) (.inl c) e
  have total := init.mixing (A.image u) C (by rw [card_image_iff.mpr inj]; exact o.first) o.last
  let diff j := univ.filter fun r => G₀ j r ≠ G j r
  have per j : ((A.image u).filter fun r => freq B (G₀ j r) + h ≤ n).card ≤
      (A.filter fun F => usable B G L h j (u F)).card + b + (diff j).card := by
    let good := A.filter fun F => usable B G L h j (u F)
    have sub : ((A.image u).filter fun r => freq B (G₀ j r) + h ≤ n) ⊆
        (good.image u ∪ L j) ∪ diff j := by
      intro r m
      obtain ⟨rmem,v⟩ := mem_filter.mp m
      obtain ⟨F,f,rfl⟩ := mem_image.mp rmem
      by_cases d : G₀ j (u F) = G j (u F)
      · by_cases k : u F ∈ L j
        · exact mem_union_left _ (mem_union_right _ k)
        rw [d] at v
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr
          ⟨F,mem_filter.mpr ⟨f,k,v⟩,rfl⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,d⟩)
    apply (card_le_card sub).trans
    exact (card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add card_image_le (width j))) _)
  have s := total.trans (sum_le_sum (s:=C) fun j _ => per j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← countEdges] at s
  have c : C.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact s.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right b c) _)
    (sum_le_sum_of_subset (subset_univ C)))

structure Relay (B : Fin n → Finset E) (G : Grid n E) (L : Fin n → Finset (Fin n))
    (h : ℕ) (x : E) (i X D F K t r : Fin n) : Prop where
  FX : F ≠ X
  FD : F ≠ D
  KX : K ≠ X
  KD : K ≠ D
  FK : F ≠ K
  ti : t ≠ i
  ri : r ≠ i
  tr : t ≠ r
  first : usable B G L h F i
  middle : usable B G L h K t
  last : usable B G L h D r
  moveF : t ∉ L F
  moveK : r ∉ L K
  labelF : G F t = x
  labelK : G K r = x

theorem Installed.relay (pg : Installed B G O L h) (init : Initial B G₀ h l h l)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pos : 0 < h) (pres : Prescriptions B O L b h) (small : b ≤ h)
    (hot : ¬light B h x) (free : i ∉ L X) (eq : G X i = x)
    (near : n*b + cells G₀ G < l*n) (D : Fin n) :
    ∃ F K t r, Relay B G L h x i X D F K t r := by
  have num := pg.mobileMany bases pres hot free eq
  obtain ⟨A,C,u,o⟩ := pg.options (i:=i) bases spread pos pres small D {X,D} {i}
    ((card_insert_le ..).trans (by rw [card_singleton]; omega))
    (by rw [card_singleton]; omega) num
  have m := o.count init pres.width
  have density : 0 < ∑ F ∈ A, (C.filter fun K => usable B G L h K (u F)).card := by omega
  obtain ⟨F,hF,hf⟩ := exists_ne_zero_of_sum_ne_zero density.ne'
  obtain ⟨K,hk⟩ := card_pos.mp (Nat.pos_of_ne_zero hf)
  obtain ⟨hK,mid⟩ := mem_filter.mp hk
  have f := mem_union_left C hF
  have k := mem_union_right A hK
  obtain ⟨nf,lf,ef⟩ := o.copy F f
  obtain ⟨nk,lk,ek⟩ := o.copy K k
  simp only [mem_insert,mem_singleton,not_or] at nf nk
  have ne : F ≠ K := by
    rintro rfl
    exact hot (ef ▸ mid.2)
  have ti : u F ≠ i := by
    intro e
    rw [e] at ef
    exact hot (ef ▸ (o.atFirst F hF).2)
  exact ⟨F,K,u F,u K,nf.1,nf.2,nk.1,nk.2,ne,ti,
    fun e => (o.atLast K hK).2 (mem_singleton.mpr e),
    fun e => ne (o.unique (.inl hF) (.inr hK) e),o.atFirst F hF,mid,(o.atLast K hK).1,lf,lk,ef,ek⟩

end RotaHighGirth.Growing.ESpread
