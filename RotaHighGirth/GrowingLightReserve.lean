module
public import RotaHighGirth.GrowingPairs
public import RotaHighGirth.GrowingShort

/-! Part E, reserved columns. Duplicate each common omission block over a
partition of the rows and precolour the designated cells with light entries.
Even a specified row and a pair of light labels share many such columns. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h q r : ℕ} {B : Fin n → Finset E}
  {H : Finset E} {S : Finset (Fin n)} {F : Fin n → Finset E}
  {L : Fin n → Finset (Fin n)}

theorem lightSupply (size : ∀ i, (B i).card = n) (spread : SpreadRows B (20*h))
    (pos : 0 < h) (hn : 0 < n) (hot : ∀ e ∈ H, n ≤ freq B e + h) :
    H.card + 5*h ≤ n := by
  have zero := spread ∅ (by simp)
  simp only [sdiff_empty,size,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at zero
  have low : 20*h ≤ n := Nat.le_of_mul_le_mul_right zero hn
  by_contra! bad
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq (show n-5*h ≤ H.card by omega)
  have mass := sum_le_sum (s:=U) (fun e he => hot e (sub he))
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at mass
  have out := spread U (by omega)
  have eq : (∑ x ∈ U, freq B x) + ∑ i, (B i \ U).card = n*n := by
    unfold freq
    rw [countEdges,← sum_add_distrib]
    have per (i : Fin n) : (U.filter fun e => e ∈ B i).card + (B i \ U).card = n := by
      rw [filter_mem_eq_inter,inter_comm,add_comm,card_sdiff_add_card_inter,size]
    simp_rw [per]
    simp
  have split := Nat.mul_le_mul_right n (show n ≤ U.card+5*h by omega)
  have cost := Nat.mul_le_mul_right h (show U.card ≤ n by omega)
  linarith [Nat.mul_pos pos hn]

theorem designateLight [Nonempty E] (size : ∀ i, (B i).card = n)
    (supply : H.card + 5*h ≤ n) (pos : 0 < h)
    (short : S.card ≤ h) (small : ∀ j ∈ S, (L j).card ≤ h)
    (avoid : ∀ j ∈ S, ∀ i, (B i ∩ F j).card ≤ h) :
    ∃ O : Fin n → Fin n → E,
      (∀ j ∈ S, ∀ i ∈ L j, O j i ∈ B i ∧ O j i ∉ H ∧ O j i ∉ F j) ∧
      (∀ j ∈ S, Set.InjOn (O j) (L j)) ∧
      (∀ j ∈ S, ∀ k ∈ S, ∀ i ∈ L j, i ∈ L k → O j i = O k i → j = k) := by
  let D := S ×ˢ (univ : Finset (Fin n))
  let Cells := D.filter fun p => p.2 ∈ L p.1
  have build (X : Finset (Fin n × Fin n)) (sub : X ⊆ Cells) :
      ∃ f : Fin n × Fin n → E,
        (∀ p ∈ X, f p ∈ B p.2 ∧ f p ∉ H ∧ f p ∉ F p.1) ∧
        ∀ p ∈ X, ∀ q ∈ X, (p.1 = q.1 ∨ p.2 = q.2) → f p = f q → p = q := by
    induction X using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary E,by simp,by simp⟩
    | @insert p X fresh ih =>
      obtain ⟨f,mem,inj⟩ := ih ((subset_insert ..).trans sub)
      have hp := (mem_product.mp (mem_filter.mp (sub (mem_insert_self p X))).1).1
      let A := (L p.1).image fun i => f (p.1,i)
      let D' := S.image fun j => f (j,p.2)
      let Bad := H ∪ (B p.2 ∩ F p.1) ∪ A ∪ D'
      have gap : Bad.card < (B p.2).card := by
        have := card_union_le H (B p.2 ∩ F p.1)
        have := card_union_le (H ∪ (B p.2 ∩ F p.1)) A
        have := card_union_le (H ∪ (B p.2 ∩ F p.1) ∪ A) D'
        have : A.card ≤ h := card_image_le.trans (small _ hp)
        have : D'.card ≤ h := card_image_le.trans short
        have := avoid _ hp p.2
        unfold Bad
        rw [size]
        omega
      obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card gap
      simp only [Bad,mem_union,mem_inter,hx,true_and,not_or] at out
      have neq (q) (hq : q ∈ X) (same : p.1 = q.1 ∨ p.2 = q.2) : x ≠ f q := by
        intro eq
        obtain ⟨hq',hl⟩ := mem_filter.mp (sub (mem_insert_of_mem hq))
        rw [eq] at out
        rcases same with e|e
        · exact out.1.2 (mem_image.mpr ⟨q.2,e.symm ▸ hl,by rw [e]⟩)
        exact out.2 (mem_image.mpr ⟨q.1,(mem_product.mp hq').1,by rw [e]⟩)
      let g := Function.update f p x
      have old (q) (hq : q ∈ X) : g q = f q := Function.update_of_ne
        (show q ≠ p from fun eq => fresh (eq ▸ hq)) x f
      have new : g p = x := Function.update_self ..
      refine ⟨g,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl|h
        · rw [new]; exact ⟨hx,out.1.1.1,out.1.1.2⟩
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


theorem designatedGrid (size : ∀ i, (B i).card = n)
    (spread : SpreadRows B (20*h)) (pos : 0 < h) (hn : 0 < n)
    (short : S.card < h) (small : ∀ j ∈ S, (L j).card ≤ h)
    (avoid : ∀ j ∈ S, ∀ i, (B i ∩ F j).card ≤ h)
    (rare : ∀ j ∈ S, ∀ x ∈ F j, freq B x+h ≤ n) :
    ∃ G, Proper B G ∧ (∀ j ∈ S, ∀ i ∈ L j, freq B (G j i)+h ≤ n) ∧
      ∀ j ∈ S, ∀ i, G j i ∉ F j := by
  let H := (univ.biUnion B).filter fun x => n < freq B x+h
  have high := lightSupply size spread pos hn (H:=H) (fun _ hx => (mem_filter.mp hx).2.le)
  have : Nonempty E := by
    let i : Fin n := ⟨0,hn⟩
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B i).card by rw [size];exact hn)
    exact ⟨x⟩
  obtain ⟨O,allowed,inj,row⟩ := designateLight size high pos short.le small avoid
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
    (fun j hj i hi => (allowed j hj i hi).1) inj row
    (fun j hj i hi h => (allowed j hj i hi).2.2 (mem_inter.mp h).2)
    (fun j hj i => by have := avoid j hj i; unfold A; omega) avail
  refine ⟨G,⟨fun j => col j (mem_univ _),rows⟩,?_,?_⟩
  · intro j hj i hi
    rw [atL j hj i hi]
    by_contra! bad
    exact (allowed j hj i hi).2.1 (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨i,mem_univ _,(allowed j hj i hi).1⟩,bad⟩)
  intro j hj i h
  apply free j hj i
  exact mem_inter.mpr ⟨by rw [← rows i]; exact mem_image_of_mem _ (mem_univ j),h⟩

/-- The first two initial-array conditions of Part E hold simultaneously,
even when both absences and the light cell are requested together. -/
theorem spreadLightReserve (size : ∀ i, (B i).card = n)
    (spread : SpreadRows B (20*h)) (hn : 0 < n)
    (hh : 2560000 ≤ h) (cube : n^2 ≤ h^3)
    (hq : 5*n ≤ q*h) (small : q ≤ n) (cap : q*q*r*q < h) :
    ∃ G, Proper B G ∧ ∀ i x y, freq B x+h ≤ n → freq B y+h ≤ n →
      r ≤ (univ.filter fun j => x ∉ cols G j ∧ y ∉ cols G j ∧ freq B (G j i)+h ≤ n).card := by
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
  have short : D.card < h := by
    simp only [D,card_image_of_injective _ g.injective,card_univ,Fintype.card_prod,
      Fintype.card_coe,Fintype.card_fin,sz,cap]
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
  obtain ⟨G,pg,lit,free⟩ := designatedGrid size spread (by omega) hn short bound lim infreq
  refine ⟨G,pg,?_⟩
  intro i x y hx hy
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

/-- Explicit linear omission coefficient when the light-label threshold is
at least five times the reciprocal of q. -/
theorem spreadLinearOmissions (size : ∀ i, (B i).card = n)
    (spread : SpreadRows B (20*h)) (hn : 0 < n)
    (hh : 2560000 ≤ h) (scale : q^2 ≤ h)
    (hq : 5*n ≤ q*h) :
    ∃ G, Proper B G ∧ ∀ i x y, freq B x+h ≤ n → freq B y+h ≤ n →
      n/(q^4) ≤ (univ.filter fun j =>
        x ∉ cols G j ∧ y ∉ cols G j ∧ freq B (G j i)+h ≤ n).card := by
  have zero := spread ∅ (by simp)
  simp only [sdiff_empty,size,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at zero
  have low : 20*h ≤ n := Nat.le_of_mul_le_mul_right zero hn
  have cap : q*q*(n/q^4)*q < h := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
    rw [show q*(q*q*(n/q^4)*q) = n/q^4*q^4 by ring]
    exact (Nat.div_mul_le_self n (q^4)).trans_lt (by omega)
  have cube : n^2 ≤ h^3 := by
    calc
      n^2 ≤ (q*h)^2 := Nat.pow_le_pow_left (by omega) _
      _ = q^2*h^2 := mul_pow ..
      _ ≤ h*h^2 := Nat.mul_le_mul_right _ scale
      _ = h^3 := by ring
  have := Nat.le_self_pow (by decide : 2 ≠ 0) q
  exact spreadLightReserve size spread hn hh cube hq (by omega) cap

end RotaHighGirth.Growing
