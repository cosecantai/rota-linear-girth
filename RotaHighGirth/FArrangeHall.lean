module
public import RotaHighGirth.FArrangeInterface
public import RotaHighGirth.GrowingExtend

/-! Complete any sufficiently sparse partial array of prescribed positions
in the exceptional rows. Both the initial and the later permutations use
this same Hall argument. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Arrange
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {t n K q : ℕ}
    {D S : Fin t → Finset E} {f : Fin t → E → Fin n} {C : Finset (Fin n)}
    {ρ : Finset E → ℕ} {J : Finset E}

structure Partial (S : Fin t → Finset E) (f : Fin t → E → Fin n) : Prop where
  row : ∀ i, Set.InjOn (f i) (S i)
  col : ∀ i j x, x ∈ S i → x ∈ S j → f i x = f j x → i = j

def occupied (S : Fin t → Finset E) (f : Fin t → E → Fin n) (j : Fin n) :=
  univ.biUnion fun i => (S i).filter fun x => f i x = j

theorem occupiedSmall (h : Partial S f) (j : Fin n) :
    (occupied S f j).card ≤ t := by
  have one i : ((S i).filter fun x => f i x = j).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact h.row i (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  exact card_biUnion_le.trans ((sum_le_sum (fun i _ => one i)).trans (by simp))

theorem occupiedFew (S : Fin t → Finset E) (f : Fin t → E → Fin n) (x : E)
    (Y : Finset (Fin n)) : (Y.filter fun j => x ∈ occupied S f j).card ≤ t := by
  have sub : (Y.filter fun j => x ∈ occupied S f j) ⊆ univ.image (fun i => f i x) := by
    intro j hj
    obtain ⟨i,_,m⟩ := mem_biUnion.mp (mem_filter.mp hj).2
    exact mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp m).2⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem extendOne (pos : 0 < n) (h : Partial S f) (i : Fin t)
    (T : Finset E) (sub : S i ⊆ T) (size : T.card = n) (room : (S i).card + 2*t ≤ n) :
    ∃ g : E → Fin n, Set.InjOn g T ∧ (∀ x ∈ S i, g x = f i x) ∧
      ∀ l, l ≠ i → ∀ x ∈ T, x ∈ S l → g x ≠ f l x := by
  let X := T \ S i
  let Y := (S i |>.image (f i))ᶜ
  have sz : X.card = Y.card := by
    unfold X Y
    rw [card_sdiff_of_subset sub,size,card_compl,Fintype.card_fin,card_image_iff.mpr (h.row _)]
  obtain ⟨u,inj,im,free⟩ := avoidSparse X Y (occupied S f) pos sz
    (show t+t ≤ X.card by unfold X; rw [card_sdiff_of_subset sub,size]; omega)
    (fun j _ => occupiedSmall h j) (fun x _ => occupiedFew S f x Y)
  let g (x : E) := if x ∈ S i then f i x else u x
  have out x (hx : x ∈ T) (no : x ∉ S i) : u x ∉ (S i).image (f i) :=
    mem_compl.mp (show u x ∈ Y from im ▸ mem_image_of_mem u (show x ∈ X from mem_sdiff.mpr ⟨hx,no⟩))
  refine ⟨g,?_,fun x m => ite_eq_left m,?_⟩
  · intro x hx y hy eq
    unfold g at eq
    split_ifs at eq with a b b
    · exact h.row i a b eq
    · exact (out y hy b (mem_image.mpr ⟨x,a,eq⟩)).elim
    · exact (out x hx a (mem_image.mpr ⟨y,b,eq.symm⟩)).elim
    exact inj (mem_sdiff.mpr ⟨hx,a⟩) (mem_sdiff.mpr ⟨hy,b⟩) eq
  intro l ne x hx m eq
  unfold g at eq
  split at eq
  · exact ne (h.col l i x m (by assumption) eq.symm)
  exact free x (mem_sdiff.mpr ⟨hx,by assumption⟩)
    (mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨m,eq.symm⟩⟩)

theorem completeMap (pos : 0 < n) (h : Partial S f) (sub : ∀ i, S i ⊆ D i)
    (size : ∀ i, (D i).card = n) (room : ∀ i, (S i).card + 2*t ≤ n) :
    ∃ g : Fin t → E → Fin n, Partial D g ∧ ∀ i, ∀ x ∈ S i, g i x = f i x := by
  let A (I : Finset (Fin t)) i := if i ∈ I then D i else S i
  have step (I : Finset (Fin t)) :
      ∃ g : Fin t → E → Fin n, Partial (A I) g ∧ ∀ i, ∀ x ∈ S i, g i x = f i x := by
    induction I using Finset.induction_on with
    | empty => exact ⟨f,by simpa [A] using h,fun _ _ _ => rfl⟩
    | @insert i I no ih =>
      obtain ⟨g,good,same⟩ := ih
      have si : A I i = S i := ite_eq_right no
      obtain ⟨u,inj,old,free⟩ := extendOne pos good i (D i)
        (by rw [si]; exact sub i) (size i) (by rw [si]; exact room i)
      let G := Function.update g i u
      have upd : G i = u := Function.update_self ..
      have off j (ne : j ≠ i) : G j = g j := Function.update_of_ne ne _ _
      have ai : A (insert i I) i = D i := by simp [A]
      have aj j (ne : j ≠ i) : A (insert i I) j = A I j := by simp [A,ne]
      refine ⟨G,⟨?_,?_⟩,?_⟩
      · intro j
        by_cases ne : j = i
        · subst j; rw [upd,ai]; exact inj
        rw [off j ne,aj j ne]
        exact good.row j
      · intro j k x hj hk eq
        by_cases ji : j = i
        · subst j
          by_cases ki : k = i
          · exact ki.symm
          rw [ai] at hj
          rw [aj k ki] at hk
          rw [upd,off k ki] at eq
          exact (free k ki x hj hk eq).elim
        rw [aj j ji] at hj
        rw [off j ji] at eq
        by_cases ki : k = i
        · subst k
          rw [ai] at hk
          rw [upd] at eq
          exact (free j ji x hk hj eq.symm).elim
        rw [aj k ki] at hk
        rw [off k ki] at eq
        exact good.col j k x hj hk eq
      intro j x hx
      by_cases ne : j = i
      · subst j
        rw [upd,old x (by rwa [si]),same i x hx]
      rw [off j ne,same j x hx]
  simpa [A] using step univ

theorem complete (pos : 0 < n) (h : Partial S f) (sub : ∀ i, S i ⊆ D i)
    (size : ∀ i, (D i).card = n) (room : ∀ i, (S i).card + 2*t ≤ n) :
    ∃ X : Fin t → Fin n → E,
      (∀ i, Function.Injective (X i) ∧ univ.image (X i) = D i) ∧
      (∀ j, Function.Injective fun i => X i j) ∧
      ∀ i, ∀ x ∈ S i, X i (f i x) = x := by
  obtain ⟨g,ok,same⟩ := completeMap pos h sub size room
  let u i (x : ↥(D i)) := g i x.val
  have bij i : Function.Bijective (u i) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y eq => Subtype.ext (ok.row i x.property y.property eq),by simp [size]⟩
  let X i := (Equiv.ofBijective (u i) (bij i)).symm
  have inverse i j : g i (X i j).val = j := (Equiv.ofBijective (u i) (bij i)).apply_symm_apply j
  refine ⟨fun i j => (X i j).val,fun i => ⟨Subtype.val_injective.comp (X i).injective,?_⟩,?_,?_⟩
  · exact eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ => (X i j).property)
      (by rw [card_image_of_injective _ (show Function.Injective (fun j => (X i j).val)
          from Subtype.val_injective.comp (X i).injective),card_univ,Fintype.card_fin,size])
  · intro j i l eq
    change (X i j).val = (X l j).val at eq
    exact ok.col i l _ (X i j).property (eq.symm ▸ (X l j).property)
      (by rw [inverse,eq,inverse])
  intro i x hx
  exact ok.row i (X i (f i x)).property (sub i hx) ((inverse _ _).trans (same i x hx).symm)

end RotaHighGirth.Growing.Arrange
