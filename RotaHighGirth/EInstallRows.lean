module
public import RotaHighGirth.EInstallAux

/-! The first array after installation. Bound the heavy excess in each
column and the number of columns that still contain each heavy label. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}

def light (B : Fin n → Finset E) (h : ℕ) (x : E) := freq B x+h ≤ n

def HeavyBound (B : Fin n → Finset E) (G : Grid n E) (h : ℕ) :=
  ∀ j (Q : Finset E), (∀ x ∈ Q, ¬light B h x) →
    (univ.filter fun i => G j i ∈ Q).card ≤ Q.card + 2*h

structure Installed (B : Fin n → Finset E) (G O : Grid n E)
    (L : Fin n → Finset (Fin n)) (h : ℕ) : Prop where
  rows : ∀ i, univ.image (fun j => G j i) = B i
  keeps : Keeps L O G
  excess : HeavyBound B G h
  freq : ∀ x, ¬light B h x → n ≤ RotaHighGirth.freq (cols G) x + 3*h

theorem lightCount (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pos : 0 < h) (hn : 0 < n) (f : Fin n → E) (inj : Function.Injective f) :
    25*h ≤ (univ.filter fun i => light B h (f i)).card := by
  let S := univ.filter fun i => light B h (f i)
  have heavy (x : E) (hx : x ∈ Sᶜ.image f) : n ≤ freq B x + 5*h := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    have h' : ¬light B h (f i) := fun k => mem_compl.mp m (mem_filter.mpr ⟨mem_univ _,k⟩)
    unfold light at h'
    omega
  have bound := lightSupply bases (h:=5*h) (by simpa [← mul_assoc] using spread)
    (by omega) hn heavy
  rw [card_image_of_injective _ inj,card_compl,Fintype.card_fin] at bound
  change 25*h ≤ S.card
  omega

theorem installRows (bases : ∀ i, (B i).card = n) (spread : SpreadRows B (100*h))
    (pres : Prescriptions B O L b h) (pg : Proper B G)
    (pos : 0 < h) (hn : 0 < n) (small : b ≤ h) (load : n*b ≤ h*h)
    (overlap : ∀ x, freq (fun j => (L j).image (G j)) x ≤ h) :
    ∃ V, Installed B V O L h ∧ cells G V ≤ n*(3*b) := by
  let P := taken L
  let R i := (P i).image (fun j => O j i)
  let Q i := univ.filter fun j => G j i ∈ R i
  have labels i : (Q i).image (fun j => G j i) = R i := by
    refine Subset.antisymm (image_subset_iff.mpr fun j m => (mem_filter.mp m).2) ?_
    intro x hx
    obtain ⟨j,m,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,eq⟩ := mem_image.mp (show O j i ∈ univ.image (fun j => G j i) by
      rw [pg.rows]; exact pres.inside _ _ (mem_taken.mp m))
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact mem_image_of_mem _ m⟩,eq⟩
  have qcard i : (Q i).card = (P i).card := by
    rw [← card_image_of_injective _ (rowOne pg.rows bases i),labels]
    exact card_image_iff.mpr (pres.row i)
  let S i := univ.filter fun j => light B h (G j i)
  let D i := S i \ (P i ∪ Q i)
  have plenty i : 2*h ≤ (D i).card := by
    have t : 25*h ≤ (S i).card := lightCount bases spread pos hn _ (rowOne pg.rows bases i)
    have u := card_union_le (P i) (Q i)
    have w := le_card_sdiff (P i ∪ Q i) (S i)
    have v : (P i).card ≤ b := pres.height i
    rw [qcard] at u
    unfold D
    omega
  obtain ⟨A,aux,cap⟩ := auxiliary D plenty pos small load
  have member i j (m : j ∈ A i) := mem_sdiff.mp ((aux i).1 m)
  choose V rows fixed onQ rest using fun i => reroute (P i) (Q i) (A i)
    (fun j => G j i) (fun j => O j i) (labels i) (qcard i)
    (fun j m => mem_compl.mpr (member i j m).2) (by rw [(aux i).2]; exact pres.height i)
  let W j i := V i j
  have keep : Keeps L O W := fun j i m => fixed i _ (mem_taken.mpr m)
  have outside j i (p : i ∉ L j) (a : j ∉ A i) (hot : ¬light B h (W j i)) :
      W j i = G j i := by
    have no : j ∉ P i := fun m => p (mem_taken.mp m)
    by_cases q : j ∈ Q i
    · obtain ⟨k,m,e⟩ := mem_image.mp (onQ i j (mem_sdiff.mpr ⟨q,no⟩))
      exact (hot (show light B h (V i j) by rw [← e]; exact (mem_filter.mp (member i k m).1).2)).elim
    exact rest i j (by simp [no,q,a])
  refine ⟨W,⟨fun i => (rows i).trans (pg.rows i),keep,?_,?_⟩,?_⟩
  · intro j U hot
    let extra := univ.filter fun i => j ∈ A i
    let base := univ.filter fun i => G j i ∈ U
    have sub : (univ.filter fun i => W j i ∈ U) ⊆ base ∪ L j ∪ extra := by
      intro i hi
      by_cases a : j ∈ A i
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩)
      refine mem_union_left _ ?_
      by_cases p : i ∈ L j
      · exact mem_union_right _ p
      have m := (mem_filter.mp hi).2
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,outside j i p a (hot _ m) ▸ m⟩)
    have cb : base.card ≤ U.card := card_le_card_of_injOn (G j)
      (fun _ m => (mem_filter.mp m).2) (pg.injective j).injOn
    have ca : extra.card ≤ h := cap j
    have cp := pres.width j
    have a := card_union_le base (L j)
    have u := card_union_le (base ∪ L j) extra
    exact (card_le_card sub).trans (by omega)
  · intro x hot
    let hit (U : Fin n → Fin n → E) := univ.filter fun j => x ∈ (L j).image (U j)
    have fixedHit : hit O ⊆ univ.filter fun j => x ∈ cols W j := by
      intro j hj
      obtain ⟨i,m,rfl⟩ := mem_image.mp (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,keep j m⟩⟩
    have f : n < freq B x+h := lt_of_not_ge hot
    rcases pres.heavy x f with low|all
    · have : NeZero n := ⟨hn.ne'⟩
      let orig (k : Fin n) := Function.invFun (fun j => G j (Function.invFunOn (O k) (L k : Set (Fin n)) x)) x
      have sub : (univ.filter fun j => x ∈ cols G j) ⊆
          (univ.filter fun j => x ∈ cols W j) ∪ hit G ∪ (hit O).image orig := by
        intro j hj
        obtain ⟨i,_,eq⟩ := mem_image.mp (mem_filter.mp hj).2
        by_cases q : j ∈ Q i
        · obtain ⟨k,m,e⟩ := mem_image.mp (mem_filter.mp q).2
          have target : k ∈ hit O := mem_filter.mpr ⟨mem_univ _,
            mem_image.mpr ⟨i,mem_taken.mp m,e.trans eq⟩⟩
          refine mem_union_right _ (mem_image.mpr ⟨k,target,?_⟩)
          have inv : Function.invFunOn (O k) (L k : Set (Fin n)) x = i := by
            rw [← e.trans eq]
            exact (pres.col k).leftInvOn_invFunOn (mem_taken.mp m)
          unfold orig
          rw [inv,← eq]
          exact Function.leftInverse_invFun (rowOne pg.rows bases i) j
        by_cases p : j ∈ P i
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _,mem_image.mpr ⟨i,mem_taken.mp p,eq⟩⟩))
        have a : j ∉ A i := fun m => hot (eq ▸ (mem_filter.mp (member i j m).1).2)
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
          mem_image.mpr ⟨i,mem_univ _,(rest i j (by simp [p,q,a])).trans eq⟩⟩))
      have ineq := (card_le_card sub).trans (card_union_le _ _)
      have t := card_union_le (univ.filter fun j => x ∈ cols W j) (hit G)
      have a : ((hit O).image orig).card ≤ h := card_image_le.trans low
      have c : (hit G).card ≤ h := overlap x
      rw [← pg.frequency bases x] at f
      unfold freq at f ⊢
      omega
    have c : (hit O).card = freq B x := all
    have e : (hit O).card ≤ freq (cols W) x := card_le_card fixedHit
    omega
  unfold cells
  rw [← countEdges]
  have byRow i : (univ.filter fun j => G j i ≠ W j i).card ≤ 3*b := by
    have sub : (univ.filter fun j => G j i ≠ W j i) ⊆ P i ∪ Q i ∪ A i := by
      intro j hj
      exact Classical.byContradiction fun no => (mem_filter.mp hj).2 (rest i j no).symm
    have c := card_union_le (P i) (Q i)
    have a := card_union_le (P i ∪ Q i) (A i)
    have ht : (P i).card ≤ b := pres.height i
    have ca := (aux i).2
    rw [qcard] at c
    exact (card_le_card sub).trans (by omega)
  simpa using sum_le_sum (s:=univ) fun i _ => byRow i

end RotaHighGirth.Growing.ESpread
