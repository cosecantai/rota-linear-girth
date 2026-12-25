module
public import RotaHighGirth.GrowingLightReserve

/-! Short simultaneous omission and list precolouring constraints. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h : ℕ} {B : Fin n → Finset E}
  {S : Finset (Fin n)} {F : Fin n → Finset E} {L : Fin n → Finset (Fin n)}
  {V : Fin n → Fin n → Finset E}

theorem designate [Nonempty E]
    (room : ∀ j ∈ S, ∀ i ∈ L j, (L j).card + S.card < (V j i).card) :
    ∃ O : Fin n → Fin n → E,
      (∀ j ∈ S, ∀ i ∈ L j, O j i ∈ V j i) ∧
      (∀ j ∈ S, Set.InjOn (O j) (L j)) ∧
      (∀ j ∈ S, ∀ k ∈ S, ∀ i ∈ L j, i ∈ L k → O j i = O k i → j = k) := by
  let D := S ×ˢ (univ : Finset (Fin n))
  let Cells := D.filter fun p => p.2 ∈ L p.1
  have build (X : Finset (Fin n × Fin n)) (sub : X ⊆ Cells) :
      ∃ f : Fin n × Fin n → E,
        (∀ p ∈ X, f p ∈ V p.1 p.2) ∧
        ∀ p ∈ X, ∀ q ∈ X, (p.1 = q.1 ∨ p.2 = q.2) → f p = f q → p = q := by
    induction X using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary E,by simp,by simp⟩
    | @insert p X fresh ih =>
      obtain ⟨f,mem,inj⟩ := ih ((subset_insert ..).trans sub)
      have hp := (mem_product.mp (mem_filter.mp (sub (mem_insert_self p X))).1).1
      let A := (L p.1).image fun i => f (p.1,i)
      let D' := S.image fun j => f (j,p.2)
      have gap : (A ∪ D').card < (V p.1 p.2).card :=
        ((card_union_le A D').trans (Nat.add_le_add card_image_le card_image_le)).trans_lt
          (room _ hp _ (mem_filter.mp (sub (mem_insert_self p X))).2)
      obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card gap
      simp only [mem_union,not_or] at out
      have neq (q) (hq : q ∈ X) (same : p.1 = q.1 ∨ p.2 = q.2) : x ≠ f q := by
        intro eq
        obtain ⟨hq',hl⟩ := mem_filter.mp (sub (mem_insert_of_mem hq))
        rw [eq] at out
        rcases same with e|e
        · exact out.1 (mem_image.mpr ⟨q.2,e.symm ▸ hl,by rw [e]⟩)
        exact out.2 (mem_image.mpr ⟨q.1,(mem_product.mp hq').1,by rw [e]⟩)
      let g := Function.update f p x
      have old (q) (hq : q ∈ X) : g q = f q := Function.update_of_ne
        (show q ≠ p from fun eq => fresh (eq ▸ hq)) x f
      have new : g p = x := Function.update_self ..
      refine ⟨g,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl|h
        · rw [new]; exact hx
        rw [old _ h]; exact mem _ h
      intro q hq r hr same eq
      rcases mem_insert.mp hq with e|hq' <;> rcases mem_insert.mp hr with d|hr'
      · exact e.trans d.symm
      · subst q
        rw [new,old _ hr'] at eq
        exact False.elim (neq _ hr' same eq)
      · subst r
        rw [new,old _ hq'] at eq
        exact False.elim (neq _ hq' (same.imp Eq.symm Eq.symm) eq.symm)
      rw [old _ hq',old _ hr'] at eq
      exact inj _ hq' _ hr' same eq
  obtain ⟨f,mem,inj⟩ := build Cells (Subset.refl _)
  have cell (j) (hj : j ∈ S) (i) (hi : i ∈ L j) : (j,i) ∈ Cells :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hj,mem_univ _⟩,hi⟩
  exact ⟨fun j i => f (j,i),fun j hj i hi => mem _ (cell j hj i hi),
    fun j hj _ hi _ hk eq => congrArg Prod.snd
      (inj _ (cell j hj _ hi) _ (cell j hj _ hk) (Or.inl rfl) eq),
    fun j hj k hk i hi h eq => congrArg Prod.fst
      (inj _ (cell j hj i hi) _ (cell k hk i h) (Or.inr rfl) eq)⟩


theorem grid (size : ∀ i, (B i).card = n)
    (spread : SpreadRows B (20*h)) (pos : 0 < h) (hn : 0 < n)
    (short : S.card < h) (small : ∀ j ∈ S, (L j).card ≤ h)
    (avoid : ∀ j ∈ S, ∀ i, (B i ∩ F j).card ≤ h)
    (room : ∀ j ∈ S, ∀ i ∈ L j, (L j).card + S.card < (V j i).card)
    (valid : ∀ j ∈ S, ∀ i ∈ L j, ∀ x ∈ V j i, x ∈ B i ∧ x ∉ F j)
    (rare : ∀ j ∈ S, ∀ x ∈ F j, freq B x+h ≤ n) :
    ∃ G, Proper B G ∧ (∀ j ∈ S, ∀ i ∈ L j, G j i ∈ V j i) ∧
      ∀ j ∈ S, ∀ i, G j i ∉ F j := by
  have : Nonempty E := by
    let i : Fin n := ⟨0,hn⟩
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B i).card by rw [size];exact hn)
    exact ⟨x⟩
  obtain ⟨O,allowed,inj,row⟩ := designate room
  have fits j hj i hi := valid j hj i hi _ (allowed j hj i hi)
  let A := fun j i => B i ∩ F j
  have sz : (univ : Finset (Fin n)).card = n := by simp
  have avail (j : Fin n) (hj : j ∈ S) (e : E)
      (hot : (univ : Finset (Fin n)).card ≤ freq B e + S.card) :
      freq (A j) e + S.card ≤ 2*h := by
    have out : e ∉ F j := fun he => by have := rare j hj e he;omega
    simp [freq,A,out]
    omega
  have ample : SpreadRows B (8*(2*h)+S.card) :=
    fun U hu => (Nat.mul_le_mul_right n (show 8*(2*h)+S.card ≤ 20*h by omega)).trans (spread U hu)
  obtain ⟨G,col,rows,atL,free⟩ := extendShort univ S (subset_univ _) sz.le
    (by omega) (fun i => (size i).trans sz.symm) (fun _ => card_filter_le ..)
    ample L O A (fun j hj => by have := small j hj; omega)
    (fun j hj i hi => (fits j hj i hi).1) inj row
    (fun j hj i hi h => (fits j hj i hi).2 (mem_inter.mp h).2)
    (fun j hj i => by have := avoid j hj i; unfold A; omega) avail
  refine ⟨G,⟨fun j => col j (mem_univ _),rows⟩,?_,?_⟩
  · intro j hj i hi
    rw [atL j hj i hi]
    exact allowed j hj i hi
  intro j hj i h
  apply free j hj i
  exact mem_inter.mpr ⟨by rw [← rows i]; exact mem_image_of_mem _ (mem_univ j),h⟩


structure Plan (B : Fin n → Finset E) (h r : ℕ) (D : Finset (Fin n))
    (L : Fin n → Finset (Fin n)) (W : Fin n → Finset E) : Prop where
  bound : ∀ j ∈ D, (L j).card ≤ h
  lim : ∀ j ∈ D, ∀ i, (B i ∩ W j).card ≤ h
  infreq : ∀ j ∈ D, ∀ x ∈ W j, freq B x+h ≤ n
  ready : ∀ G, Proper B G → (∀ j ∈ D, ∀ i ∈ L j, freq B (G j i)+h ≤ n) →
    (∀ j ∈ D, ∀ i, G j i ∉ W j) → ∀ i x y, freq B x+h ≤ n → freq B y+h ≤ n →
      r ≤ (univ.filter fun j => x ∉ cols G j ∧ y ∉ cols G j ∧ freq B (G j i)+h ≤ n).card

variable {r q : ℕ}

theorem plan (size : ∀ i, (B i).card = n)
    (spread : SpreadRows B (20*h)) (hn : 0 < n)
    (hh : 2560000 ≤ h) (cube : n^2 ≤ h^3)
    (hq : 5*n ≤ q*h) (small : q ≤ n) (cap : q*q*r*q < h) :
    ∃ D L W, D.card = q*q*r*q ∧ Plan B h r D L W := by
  have zero := spread ∅ (by simp)
  simp only [sdiff_empty,size,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at zero
  have low : 20*h ≤ n := Nat.le_of_mul_le_mul_right zero hn
  have qp : 1 ≤ q := by by_contra! bad; rw [show q=0 by omega,zero_mul] at hq; omega
  obtain ⟨S,F,sz,avoid,rare,block⟩ := makeBlocks hh cube hn size hq small
    (show q*q*r ≤ n by have := Nat.mul_le_mul_left (q*q*r) qp; omega)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S × Fin q) ≤ Fintype.card (Fin n) by
      simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,sz]; omega)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin q × Fin h) by
      simp only [Fintype.card_prod,Fintype.card_fin]; omega)
  let D := univ.image g
  let L' (a : Fin q) := univ.filter fun i => (u i).1 = a
  let L := Function.extend g (fun p => L' p.2) (fun _ => ∅)
  let W := Function.extend g (fun p => F p.1.val) (fun _ => ∅)
  have atL (p) : L (g p) = L' p.2 := by simp [L,Function.Injective.extend_apply g.injective]
  have atW (p) : W (g p) = F p.1.val := by simp [W,Function.Injective.extend_apply g.injective]
  have exactSize : D.card = q*q*r*q := by
    simp only [D,card_image_of_injective _ g.injective,card_univ,Fintype.card_prod,
      Fintype.card_coe,Fintype.card_fin,sz]
  have bound (j) (hj : j ∈ D) : (L j).card ≤ h := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    rw [atL,← Fintype.card_fin h,← card_univ]
    apply card_le_card_of_injOn (fun i => (u i).2) (fun _ _ => mem_univ _)
    intro i hi k hk e
    exact u.injective (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm) e)
  have lim (j) (_ : j ∈ D) (i) : (B i ∩ W j).card ≤ h := by
    rename_i hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    rw [atW]
    exact avoid _ _
  have infreq (j) (hj : j ∈ D) (x) (hx : x ∈ W j) : freq B x + h ≤ n := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    rw [atW] at hx
    exact rare _ _ hx
  refine ⟨D,L,W,exactSize,bound,lim,infreq,?_⟩
  intro G pg lit free i x y hx hy
  let a := (u i).1
  let good := fun j => (∀ k, x ∈ B k → x ∈ F j) ∧ (∀ k, y ∈ B k → y ∈ F j)
  have count : r ≤ (S.filter good).attach.card := by rw [card_attach];exact block _ _ hx hy
  let pair := fun p : ↥(S.filter good) => ((⟨p.val,(mem_filter.mp p.property).1⟩ : ↥S),a)
  apply count.trans
  apply card_le_card_of_injOn (fun p => g (pair p))
  · intro p _
    have hd : g (pair p) ∈ D := mem_image_of_mem _ (mem_univ _)
    have absent (z) (hz : ∀ k, z ∈ B k → z ∈ F p.val) : z ∉ cols G (g (pair p)) := by
      intro hit
      obtain ⟨k,_,eq⟩ := mem_image.mp hit
      apply free _ hd k
      rw [atW,eq]
      apply hz k
      rw [← eq,← pg.rows k]
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨_,ax,ay⟩ := mem_filter.mp p.property
    exact mem_filter.mpr ⟨mem_univ _,absent _ ax,absent _ ay,
      lit _ hd i (by rw [atL]; exact mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
  intro p _ w _ eq
  exact Subtype.ext (congrArg (fun v : ↥S × Fin q => v.1.val) (g.injective eq))


variable {D T U : Finset (Fin n)} {Y X : Finset E} {b : ℕ}
    {K : Fin n → Finset (Fin n)}

theorem planGrid (size : ∀ i, (B i).card = n)
    (spread : SpreadRows B (20*h)) (hn : 0 < n) (hb : b < h)
    (p : Plan B h r D L F)
    (dis : ∀ j ∈ T ∪ U, j ∉ D) (sep : Disjoint T U)
    (short : (D ∪ (T ∪ U)).card < b)
    (small : ∀ j ∈ T, (K j).card ≤ b)
    (lights : ∀ x ∈ X, freq B x+h ≤ n) (enough : ∀ i, 5*h ≤ (B i ∩ X).card)
    (sub : Y ⊆ X) (sizes : ∀ i, 3*b ≤ (B i ∩ Y).card ∧ (B i ∩ Y).card ≤ h) :
    ∃ G, Proper B G ∧ (∀ j ∈ D, ∀ i ∈ L j, freq B (G j i)+h ≤ n) ∧
      (∀ j ∈ D, ∀ i, G j i ∉ F j) ∧ (∀ j ∈ T, ∀ i ∈ K j, G j i ∈ Y) ∧
      (∀ j ∈ U, ∀ i, G j i ∉ Y) := by
  let S := D ∪ (T ∪ U)
  let A (j) := if j ∈ D then L j else if j ∈ T then K j else ∅
  let W (j) := if j ∈ D then F j else if j ∈ T then ∅ else Y
  let V (j i) := if j ∈ D then (B i ∩ X) \ F j else B i ∩ Y
  have few (j) (_ : j ∈ S) : (A j).card ≤ h := by
    unfold A; split
    · exact p.bound _ ‹_›
    split
    · exact (small _ ‹_›).trans hb.le
    simp
  have lim (j) (_ : j ∈ S) (i) : (B i ∩ W j).card ≤ h := by
    unfold W; split
    · exact p.lim _ ‹_› i
    split
    · simp
    exact (sizes _).2
  have room (j) (hj : j ∈ S) (i) (hi : i ∈ A j) : (A j).card + S.card < (V j i).card := by
    change S.card < b at short
    by_cases jd : j ∈ D
    · rw [show V j i = (B i ∩ X) \ F j from ite_eq_left jd]
      have z := card_sdiff_add_card_inter (B i ∩ X) (F j)
      have bound := (card_le_card (show (B i ∩ X) ∩ F j ⊆ B i ∩ F j from fun _ hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,(mem_inter.mp hz).2⟩)).trans (p.lim j jd i)
      have := enough i
      have := few j hj
      omega
    have jt : j ∈ T := by by_contra no; simp [A,jd,no] at hi
    simp only [A,V,jd,jt,↓reduceIte]
    have := small _ jt
    have := sizes i
    omega
  have valid (j) (_ : j ∈ S) (i) (hi : i ∈ A j) (x) (hx : x ∈ V j i) :
      x ∈ B i ∧ x ∉ W j := by
    by_cases jd : j ∈ D
    · simp [W,V,jd] at hx ⊢
      exact ⟨hx.1.1,hx.2⟩
    have jt : j ∈ T := by by_contra no; simp [A,jd,no] at hi
    simp [W,V,jd,jt] at hx ⊢
    exact hx.1
  have rare (j) (_ : j ∈ S) (x) (hx : x ∈ W j) : freq B x+h ≤ n := by
    unfold W at hx; split at hx
    · exact p.infreq j ‹_› x hx
    split at hx
    · simp at hx
    exact lights _ (sub hx)
  obtain ⟨G,pg,lit,free⟩ := grid size spread (by omega) hn (short.trans hb) few lim room valid rare
  refine ⟨G,pg,?_,?_,?_,?_⟩
  · intro j hj i hi
    have z := lit j (mem_union_left _ hj) i (by simpa [A,hj] using hi)
    simp [V,hj] at z
    exact lights _ z.1.2
  · intro j hj i
    simpa [W,hj] using free j (mem_union_left _ hj) i
  · intro j hj i hi
    have jd := dis j (mem_union_left _ hj)
    have z := lit j (mem_union_right _ (mem_union_left _ hj)) i (by simpa [A,jd,hj] using hi)
    simp [V,jd] at z
    exact z.2
  intro j hj i
  have jd := dis j (mem_union_right _ hj)
  have jt : j ∉ T := fun ht => disjoint_left.mp sep ht hj
  simpa [W,jd,jt] using free j (mem_union_right _ (mem_union_right _ hj)) i

end RotaHighGirth.Growing.ESpread
