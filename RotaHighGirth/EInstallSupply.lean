module
public import RotaHighGirth.EInstallRows

/-! Count candidate free light cells and the columns admitting a
movable copy of a specified heavy label. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}

def usable (B : Fin n → Finset E) (G : Grid n E) (L : Fin n → Finset (Fin n))
    (h : ℕ) (j i : Fin n) := i ∉ L j ∧ light B h (G j i)

def mobile (G : Grid n E) (L : Fin n → Finset (Fin n)) (x : E) :=
  univ.filter fun j => ∃ i, i ∉ L j ∧ G j i = x

theorem Installed.usableRow (pg : Installed B G O L h)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pos : 0 < h) (pres : Prescriptions B O L b h) (small : b ≤ h) (i : Fin n) :
    20*h ≤ (univ.filter fun j => usable B G L h j i).card := by
  let S := univ.filter fun j => light B h (G j i)
  have c : 25*h ≤ S.card := lightCount bases spread pos (Fin.pos i) _ (rowOne pg.rows bases i)
  have bound := le_card_sdiff (taken L i) S
  have ht := pres.height i
  refine le_trans (show 20*h ≤ (S \ taken L i).card by omega) (card_le_card ?_)
  intro j hj
  obtain ⟨m,g⟩ := mem_sdiff.mp hj
  exact mem_filter.mpr ⟨mem_univ _,fun f => g (mem_taken.mpr f),(mem_filter.mp m).2⟩

theorem Installed.usableCol (pg : Installed B G O L h)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pos : 0 < h) (pres : Prescriptions B O L b h) (small : b ≤ h) (j : Fin n) :
    20*h ≤ (univ.filter fun i => usable B G L h j i).card := by
  let Q := (cols G j).filter fun y => ¬ light B h y
  have count : Q.card + 25*h ≤ n := by
    rw [show 25*h = 5*(5*h) by omega]
    apply lightSupply (h:=5*h) bases (by simpa [← mul_assoc] using spread)
      (by omega) (Fin.pos j)
    intro e he
    have he' := (mem_filter.mp he).2
    unfold light at he'
    omega
  let T := univ.filter fun i => G j i ∈ Q
  have ht : T.card ≤ Q.card + 2*h := pg.excess j Q (fun _ m => (mem_filter.mp m).2)
  have bnd := card_union_le T (L j)
  have width := pres.width j
  refine le_trans (show 20*h ≤ (T ∪ L j)ᶜ.card by
    rw [card_compl,Fintype.card_fin]; omega) (card_le_card ?_)
  intro i m
  have out := mem_compl.mp m
  refine mem_filter.mpr ⟨mem_univ _,fun h => out (mem_union_right _ h),?_⟩
  by_contra bad
  exact out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ _),bad⟩⟩))

theorem Installed.mobileMany (pg : Installed B G O L h) (bases : ∀ i, (B i).card = n)
    (pres : Prescriptions B O L b h) (hot : ¬light B h x)
    (free : i ∉ L X) (eq : G X i = x) :
    n ≤ (mobile G L x).card + 4*h := by
  let T := univ.filter fun j => x ∈ (L j).image (O j)
  let S := univ.filter fun r => x ∈ B r
  have strict : T.card < S.card := by
    have hit j (m : j ∈ T) : ∃ r, r ∈ L j ∧ G j r = x := by
      obtain ⟨r,w,e⟩ := mem_image.mp (mem_filter.mp m).2
      exact ⟨r,w,(pg.keeps j w).trans e⟩
    have : Nonempty (Fin n) := ⟨i⟩
    choose! t locked value using hit
    have inj : Set.InjOn t T := by
      intro j hj k hk e
      exact rowOne pg.rows bases (t j) ((value j hj).trans (by rw [e]; exact (value k hk).symm))
    have supply j r (m : G j r = x) : r ∈ S := mem_filter.mpr
      ⟨mem_univ _,by rw [← pg.rows]; exact mem_image.mpr ⟨j,mem_univ _,m⟩⟩
    have no : i ∉ T.image t := by
      intro m
      obtain ⟨j,u,e⟩ := mem_image.mp m
      have ex : j = X := rowOne pg.rows bases i ((by rw [← e]; exact value j u :
        G j i = x).trans eq.symm)
      subst j
      exact free (e ▸ locked _ u)
    have low := card_le_card (insert_subset (s:=T.image t) (supply X i eq)
      (image_subset_iff.mpr (fun j m => supply j _ (value j m))))
    rwa [card_insert_of_notMem no,card_image_iff.mpr inj] at low
  have low : T.card ≤ h := (pres.heavy x (lt_of_not_ge hot)).resolve_right strict.ne
  have upper : RotaHighGirth.freq (cols G) x ≤ T.card + (mobile G L x).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro j hj
    obtain ⟨r,_,e⟩ := mem_image.mp (mem_filter.mp hj).2
    by_cases m : r ∈ L j
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_image.mpr
        ⟨r,m,(pg.keeps j m).symm.trans e⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,r,m,e⟩)
  have := pg.freq x hot
  omega

structure Options (B : Fin n → Finset E) (G : Grid n E) (L : Fin n → Finset (Fin n))
    (h : ℕ) (x : E) (i D : Fin n) (Z W A C : Finset (Fin n)) (u : Fin n → Fin n) : Prop where
  first : h ≤ A.card
  last : h ≤ C.card
  atFirst : ∀ j ∈ A, usable B G L h j i
  atLast : ∀ j ∈ C, usable B G L h D (u j) ∧ u j ∉ W
  copy : ∀ j ∈ A ∪ C, j ∉ Z ∧ u j ∉ L j ∧ G j (u j) = x
  unique : Set.InjOn u (A ∪ C)

theorem Installed.options (pg : Installed B G O L h)
    (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pos : 0 < h) (pres : Prescriptions B O L b h) (small : b ≤ h)
    (D : Fin n) (Z W : Finset (Fin n)) (few : Z.card ≤ 5*h) (skip : W.card ≤ 5*h)
    (num : n ≤ (mobile G L x).card + 4*h) :
    ∃ A C u, Options B G L h x i D Z W A C u := by
  have : Nonempty (Fin n) := ⟨i⟩
  choose! u lock eq using fun j (m : j ∈ mobile G L x) => (mem_filter.mp m).2
  let T := mobile G L x \ Z
  have size : n ≤ T.card + 9*h := by
    have := le_card_sdiff Z (mobile G L x)
    unfold T
    omega
  have inj : Set.InjOn u T := by
    intro j m k w e
    have v := eq k (mem_sdiff.mp w).1
    exact rowOne pg.rows bases (u j) ((eq j (mem_sdiff.mp m).1).trans
      (by rw [e]; exact v.symm))
  let R := univ.filter fun j => usable B G L h j i
  let S := univ.filter fun r => usable B G L h D r
  let A := R ∩ T
  let C := T.filter fun j => u j ∈ S \ W
  have ac : A ∪ C ⊆ T := union_subset inter_subset_right (filter_subset _ _)
  refine ⟨A,C,u,?_,?_,fun _ m => (mem_filter.mp (mem_inter.mp m).1).2,?_,?_,inj.mono (by exact_mod_cast ac)⟩
  · have a : 20*h ≤ R.card := pg.usableRow bases spread pos pres small i
    have d : (R ∪ T).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have e := card_union_add_card_inter R T
    unfold A
    omega
  · have a : 20*h ≤ S.card := pg.usableCol bases spread pos pres small D
    have d : (S \ W ∪ T.image u).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have e := card_union_add_card_inter (S \ W) (T.image u)
    rw [card_image_iff.mpr inj] at e
    have f := le_card_sdiff W S
    refine le_trans (show h ≤ (S \ W ∩ T.image u).card by omega) ?_
    apply le_trans _ (card_image_le (f:=u))
    apply card_le_card
    intro r m
    obtain ⟨k,v,rfl⟩ := mem_image.mp (mem_inter.mp m).2
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨v,(mem_inter.mp m).1⟩,rfl⟩
  · intro j m
    obtain ⟨v,w⟩ := mem_sdiff.mp (mem_filter.mp m).2
    exact ⟨(mem_filter.mp v).2,w⟩
  intro j m
  obtain ⟨v,w⟩ := mem_sdiff.mp (ac m)
  exact ⟨w,lock j v,eq j v⟩

end RotaHighGirth.Growing.ESpread
