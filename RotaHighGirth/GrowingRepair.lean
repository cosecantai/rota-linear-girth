module

public import RotaHighGirth.GrowingOptimal

/-! Repair the unlocked entries of a row arrangement.
No independence or injectivity assumption is made on the unlocked columns. -/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset
variable {E : Type*} [DecidableEq E] {n k : ℕ} {B : Fin n → Finset E}
variable {G O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}
variable {j i t h r : Fin n}

private def variety (G : Fin n → Fin n → E) := ∑ j, (cols G j).card

/-- An arrangement maximizing the total number of distinct column labels. -/
private structure Richest (B : Fin n → Finset E) (L : Fin n → Finset (Fin n))
    (O G : Fin n → Fin n → E) : Prop where
  rows : ∀ i, univ.image (fun j => G j i) = B i
  keep : Keeps L O G
  opt : ∀ H : Fin n → Fin n → E, (∀ i, univ.image (fun j => H j i) = B i) →
    Keeps L O H → variety H ≤ variety G

private theorem colBound (G : Fin n → Fin n → E) (j : Fin n) : (cols G j).card ≤ n := by
  simpa only [cols, card_univ, Fintype.card_fin] using
    (card_image_le (f := G j) (s := univ))

private theorem richestExists (rows : ∀ i, univ.image (fun j => O j i) = B i)
    (L : Fin n → Finset (Fin n)) : ∃ G, Richest B L O G := by
  classical
  have bound (G : Fin n → Fin n → E) : variety G < n*n+1 := by
    apply Nat.lt_succ_of_le
    simpa only [variety, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ => colBound G j))
  let scores := (range (n*n+1)).filter fun s =>
    ∃ G : Fin n → Fin n → E, (∀ i, univ.image (fun j => G j i) = B i) ∧
      Keeps L O G ∧ variety G = s
  have start : variety O ∈ scores :=
    mem_filter.mpr ⟨mem_range.mpr (bound O), O, rows, (fun _ _ _ => rfl), rfl⟩
  obtain ⟨s, mem, top⟩ := exists_max_image scores id ⟨_, start⟩
  obtain ⟨G, row, keep, rfl⟩ := (mem_filter.mp mem).2
  exact ⟨G, row, keep, fun H rh kh =>
    top _ (mem_filter.mpr ⟨mem_range.mpr (bound H), H, rh, kh, rfl⟩)⟩

private theorem colEntry (G : Fin n → Fin n → E) (j i : Fin n) : G j i ∈ cols G j :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

/-- A one-row swap with a new label at each end cannot decrease
either image size. The size grows strictly wherever the old label remains. -/
private theorem changeSize {A C : Fin n → E} {i : Fin n}
    (fresh : C i ∉ univ.image A) (off : ∀ l, l ≠ i → C l = A l) :
    (univ.image A).card ≤ (univ.image C).card ∧
    (A i ∈ univ.image C → (univ.image A).card < (univ.image C).card) := by
  have sub : insert (C i) (univ.image A) ⊆ insert (A i) (univ.image C) := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    by_cases eq : l = i
    · subst l
      exact mem_insert_self ..
    exact mem_insert_of_mem (mem_image.mpr ⟨l,hl,off l eq⟩)
  have count := card_le_card sub
  rw [card_insert_of_notMem fresh] at count
  constructor
  · have := card_insert_le (A i) (univ.image C)
    omega
  intro mem
  rw [insert_eq_of_mem mem] at count
  exact count

omit [DecidableEq E] in
private theorem swapOff (G : Fin n → Fin n → E) {j t : Fin n} (hi : h ≠ i) (l : Fin n) :
    move G j t {i} l h = G l h := by
  by_cases hj : l = j
  · simp [move, hj, switch, hi]
  by_cases ht : l = t
  · subst l
    simp [move, hj, switch, hi]
  rw [moveOther hj ht]

private theorem swapRows (rows : ∀ i, univ.image (fun j => G j i) = B i)
    (ne : j ≠ t) (i : Fin n) :
    ∀ h, univ.image (fun l => move G j t {i} l h) = B h := by
  intro h
  rw [← rows h]
  by_cases eq : h = i
  · subst h
    ext e
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨l,rfl⟩
      by_cases hj : l = j
      · exact ⟨t,by simp [move,hj,switch]⟩
      by_cases ht : l = t
      · exact ⟨j,by simp [move,ht,switch,ne.symm]⟩
      exact ⟨l,by rw [moveOther hj ht]⟩
    · rintro ⟨l,rfl⟩
      by_cases hj : l = j
      · exact ⟨t,by simp [move,hj,switch,ne.symm]⟩
      by_cases ht : l = t
      · exact ⟨j,by simp [move,ht,switch]⟩
      exact ⟨l,by rw [moveOther hj ht]⟩
  simp only [swapOff G eq]

/-- A duplicate can be transferred into a fresh column. At an optimum this
preserves the set of labels in the source column. -/
private theorem Richest.pass (rich : Richest B L O G)
    (uj : i ∉ L j) (dup : ∃ i', i' ≠ i ∧ G j i' = G j i)
    (ut : i ∉ L t) (old : G j i ∉ cols G t) :
    Richest B L O (move G j t {i}) ∧ cols (move G j t {i}) j = cols G j := by
  let H := move G j t {i}
  have ne : j ≠ t := by
    rintro rfl
    exact old (colEntry _ _ _)
  have row : ∀ a, univ.image (fun l => H l a) = B a := swapRows rich.rows ne i
  have keep : Keeps L O H := by
    intro l a ha
    refine Eq.trans ?_ (rich.keep l ha)
    by_cases h : a = i
    · subst a
      have lj : l ≠ j := by rintro rfl; exact uj ha
      have lt : l ≠ t := by rintro rfl; exact ut ha
      exact congrFun (moveOther lj lt) i
    exact swapOff G h l
  have sub : cols G j ⊆ cols H j := by
    intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    by_cases h : l = i
    · subst l
      obtain ⟨b,bne,beq⟩ := dup
      exact mem_image.mpr ⟨b,mem_univ _,(swapOff G bne j).trans beq⟩
    exact mem_image.mpr ⟨l,mem_univ _,swapOff G h j⟩
  have c₁ := card_le_card sub
  have c₂ : (cols G t).card ≤ (cols H t).card := by
    apply (changeSize (A := G t) (C := H t) (i := i) ?_ ?_).1
    · rw [show H t i = G j i by simp [H,move,switch,ne.symm]]
      exact old
    intro a ha
    exact swapOff G ha t
  let rest (K : Fin n → Fin n → E) :=
    ∑ l ∈ ((univ.erase j).erase t), (cols K l).card
  have split (K : Fin n → Fin n → E) :
      variety K = rest K + (cols K t).card + (cols K j).card := by
    unfold variety rest
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]
  have same : rest H = rest G := by
    apply sum_congr rfl
    intro l hl
    obtain ⟨nt,hl⟩ := mem_erase.mp hl
    obtain ⟨nj,_⟩ := mem_erase.mp hl
    dsimp [cols,H]
    rw [moveOther nj nt]
  have cmp := rich.opt H row keep
  rw [split,split,same] at cmp
  refine ⟨⟨row,keep,fun K kr kl => (rich.opt K kr kl).trans ?_⟩, ?_⟩
  · change variety G ≤ variety H
    rw [split,split,same]
    omega
  exact (eq_of_subset_of_card_le sub (by omega)).symm

private theorem rowInjective (rows : ∀ i, univ.image (fun j => G j i) = B i)
    (size : ∀ i, (B i).card = n) (i : Fin n) :
    Set.InjOn (fun j => G j i) (univ : Finset (Fin n)) :=
  card_image_iff.mp (by rw [rows, size, card_univ, Fintype.card_fin])

/-- Even before the columns are injective, the number of columns
containing a label is at most its frequency in the prescribed rows. -/
private theorem occursLe (rows : ∀ i, univ.image (fun j => G j i) = B i)
    (size : ∀ i, (B i).card = n) (e : E) : freq (cols G) e ≤ freq B e := by
  unfold freq
  rw [card_filter]
  have low (j : Fin n) : (if e ∈ cols G j then 1 else 0 : ℕ) ≤
      (univ.filter fun i => G j i = e).card := by
    split
    · rename_i h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
    exact Nat.zero_le _
  apply (sum_le_sum (s := univ) (fun j _ => low j)).trans
  rw [countEdges univ univ (fun j i => G j i = e), card_filter]
  apply sum_le_sum
  intro i _
  by_cases mem : e ∈ B i
  · rw [ite_eq_left mem]
    apply card_le_one.mpr
    intro a ha b hb
    have h₁ := mem_filter.mp ha
    have h₂ := mem_filter.mp hb
    exact rowInjective rows size i h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  rw [ite_eq_right mem]
  refine le_of_eq (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_))
  intro j hj
  apply mem
  rw [← rows i]
  exact mem_image.mpr ⟨j,mem_filter.mp hj⟩

/-- Eligible positions for the row swap with column j. -/
private def targetsAt (G : Fin n → Fin n → E) (L : Fin n → Finset (Fin n))
    (j i : Fin n) : Finset (Fin n) :=
  ((univ.filter fun t => i ∈ L t) ∪ (univ.filter fun t => G j i ∈ cols G t))ᶜ

private def offers (G : Fin n → Fin n → E) (L : Fin n → Finset (Fin n))
    (j i : Fin n) := (targetsAt G L j i).image fun t => G t i

private theorem offered {e : E} :
    e ∈ offers G L j i ↔ ∃ t, i ∉ L t ∧ G j i ∉ cols G t ∧ G t i = e := by
  simp [offers, targetsAt, and_assoc]

private theorem manyOffers (rows : ∀ i, univ.image (fun j => G j i) = B i)
    (size : ∀ i, (B i).card = n)
    (limit : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ k)
    (j i : Fin n) (hcap : 20 * freq B (G j i) ≤ 9*n) :
    n ≤ (offers G L j i).card + k + (9*n)/20 := by
  have sub := (rowInjective rows size i).mono (coe_subset.mpr (subset_univ (targetsAt G L j i)))
  rw [offers, card_image_iff.mpr sub, targetsAt, card_compl, Fintype.card_fin]
  have h := card_union_le (univ.filter fun t => i ∈ L t)
    (univ.filter fun t => G j i ∈ cols G t)
  have hocc := occursLe rows size (G j i)
  unfold freq at hocc hcap
  have := limit i
  omega

/-- A set of rows through which the duplicate can be moved. For each row we
keep a separate maximizing witness that has not touched it yet or any row
outside the set. This avoids choosing a common sequence of swaps. -/
private def Live (B : Fin n → Finset E) (L : Fin n → Finset (Fin n))
    (O G : Fin n → Fin n → E) (j : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, i ∉ L j ∧ ∃ A : Fin n → Fin n → E, Richest B L O A ∧
    cols A j = cols G j ∧ (∀ t, A t i = G t i) ∧
    (∀ h, h ∉ S → ∀ t, A t h = G t h) ∧ ∃ l, l ≠ i ∧ A j l = A j i

private theorem Richest.light (rich : Richest B L O G)
    (rows : ∀ i, univ.image (fun j => O j i) = B i)
    (size : ∀ i, (B i).card = n) (cap : ∀ j i, i ∉ L j → 20 * freq B (O j i) ≤ 9*n)
    (uj : i ∉ L j) : 20 * freq B (G j i) ≤ 9*n := by
  have mem : G j i ∈ univ.image (fun t => O t i) := by
    rw [rows, ← rich.rows i]
    exact mem_image_of_mem _ (mem_univ j)
  obtain ⟨t,_,eq⟩ := mem_image.mp mem
  have ut : i ∉ L t := by
    intro hit
    have same : t = j := rowInjective rich.rows size i (mem_univ _) (mem_univ _)
      ((rich.keep t hit).trans eq)
    exact uj (same ▸ hit)
  rw [← eq]
  exact cap _ _ ut

private theorem Richest.noRepeat (rich : Richest B L O G)
    (rowsO : ∀ i, univ.image (fun j => O j i) = B i)
    (size : ∀ i, (B i).card = n) (bounds : ∀ j, (L j).card ≤ k)
    (limit : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ k)
    (cap : ∀ j i, i ∉ L j → 20 * freq B (O j i) ≤ 9*n) (wide : 25*k ≤ n) (pos : 0 < n)
    (uj : i ∉ L j) (dup : ∃ i', i' ≠ i ∧ G j i' = G j i) : False := by
  classical
  let eligible := univ.filter fun S => i ∈ S ∧ Live B L O G j S
  have init : {i} ∈ eligible := by
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,?_⟩
    intro a ha
    obtain rfl := mem_singleton.mp ha
    exact ⟨uj,G,rich,rfl,fun _ => rfl,fun _ _ _ => rfl,dup⟩
  obtain ⟨S,hs,maxS⟩ := exists_max_image eligible card ⟨_,init⟩
  obtain ⟨is,live⟩ := (mem_filter.mp hs).2
  have light (a : Fin n) (ha : a ∈ S) : 20 * freq B (G j a) ≤ 9*n :=
    rich.light rowsO size cap (live a ha).1
  let C := S.image (G j)
  have step (a : Fin n) (ha : a ∈ S) :
      9*n < 20*(C.filter fun e => e ∈ B a).card := by
    obtain ⟨free,A,best,same,_,outside,rep⟩ := live a ha
    have sub : offers A L j a \ (L j).image (G j) ⊆ C.filter (fun e => e ∈ B a) := by
      intro e he
      obtain ⟨mem,nl⟩ := mem_sdiff.mp he
      obtain ⟨t,ut,old,rfl⟩ := offered.mp mem
      refine mem_filter.mpr ⟨?_,by rw [← best.rows a]; exact mem_image_of_mem _ (mem_univ t)⟩
      obtain ⟨next,labels⟩ := best.pass free rep ut old
      have here : A t a ∈ cols A j := by
        rw [← labels]
        exact mem_image.mpr ⟨a,mem_univ _,by simp [move,switch]⟩
      obtain ⟨h,_,eq⟩ := mem_image.mp (same ▸ here : A t a ∈ cols G j)
      suffices h ∈ S from mem_image.mpr ⟨h,this,eq⟩
      by_contra hn
      have uh : h ∉ L j := fun l => nl (mem_image.mpr ⟨h,l,eq⟩)
      have ne : h ≠ a := by rintro rfl; contradiction
      have more : insert h S ∈ eligible := by
        refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem is,?_⟩
        intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · refine ⟨uh,move A j t {a},next,labels.trans same,
            fun z => (swapOff A ne z).trans (outside _ hn z),?_,a,ne.symm,?_⟩
          · intro b hb z
            have bs : b ∉ S := fun h => hb (mem_insert_of_mem h)
            have ba : b ≠ a := by rintro rfl; contradiction
            exact (swapOff A ba z).trans (outside b bs z)
          · rw [swapOff A ne,outside _ hn,eq]
            simp [move,switch]
        obtain ⟨qf,D,db,dl,ds,dout,dd⟩ := live q hq
        exact ⟨qf,D,db,dl,ds,fun b hb => dout b (fun z => hb (mem_insert_of_mem z)),dd⟩
      have le := maxS _ more
      rw [card_insert_of_notMem hn] at le
      omega
    have l := card_le_card sub
    have loss : (offers A L j a).card ≤
        (offers A L j a \ (L j).image (G j)).card + ((L j).image (G j)).card :=
      card_le_card_sdiff_add_card
    have hl : ((L j).image (G j)).card ≤ k := card_image_le.trans (bounds j)
    have := manyOffers best.rows size limit j a (best.light rowsO size cap free)
    omega
  have low := sum_lt_sum_of_nonempty (show S.Nonempty from ⟨i,is⟩) step
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum,countEdges, mul_sum] at low
  have ub (e : E) (he : e ∈ C) : 20*(S.filter fun a => e ∈ B a).card ≤ 9*n := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (Nat.mul_le_mul_left 20 (card_le_card (filter_subset_filter _ (subset_univ S)))).trans
      (light a ha)
  have high := sum_le_sum ub
  rw [sum_const,Nat.nsmul_eq_mul] at high
  exact low.not_ge (high.trans (Nat.mul_le_mul_right _ card_image_le))

/-- Repair a row arrangement while preserving all the locked cells.
The initial columns need only be injective on their locked positions. -/
theorem repairUnlocked (rows : ∀ i, univ.image (fun j => O j i) = B i)
    (size : ∀ i, (B i).card = n) (bounds : ∀ j, (L j).card ≤ k)
    (limit : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ k)
    (inj : ∀ j, Set.InjOn (O j) ↑(L j)) (cap : ∀ j i, i ∉ L j → 20 * freq B (O j i) ≤ 9*n)
    (wide : 25*k ≤ n) (pos : 0 < n) : ∃ G, Proper B G ∧ Keeps L O G := by
  obtain ⟨G,rich⟩ := richestExists rows L
  refine ⟨G,⟨?_,rich.rows⟩,rich.keep⟩
  intro j i h eq
  by_contra ne
  have locked (a b : Fin n) (ab : a ≠ b) (same : G j a = G j b) : a ∈ L j := by
    by_contra ua
    exact rich.noRepeat rows size bounds limit cap wide pos ua ⟨b,ab.symm,same.symm⟩
  have ui := locked i h ne eq
  have uh := locked h i (Ne.symm ne) eq.symm
  exact ne (inj j ui uh ((rich.keep j ui).symm.trans (eq.trans (rich.keep j uh))))

/-- Repair a row arrangement while preserving all the locked cells.
The initial columns need only be injective on their locked positions. -/
theorem repair (rows : ∀ i, univ.image (fun j => O j i) = B i)
    (size : ∀ i, (B i).card = n) (bounds : ∀ j, (L j).card ≤ k)
    (limit : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ k)
    (inj : ∀ j, Set.InjOn (O j) ↑(L j)) (cap : ∀ e, 20 * freq B e ≤ 9*n)
    (wide : 100*k ≤ n) (pos : 0 < n) : ∃ G, Proper B G ∧ Keeps L O G := by
  exact repairUnlocked rows size bounds limit inj (fun _ _ _ => cap _) (by omega) pos

end RotaHighGirth.Growing
