module
public import RotaHighGirth.Exclusions

/-! Separation of marked occurrences. The same exchange step balances full
partitions and lightens a short column with one temporarily restored token. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q : Board m r}
  {A D M R X Y Z H : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}

def count (M A : Finset (Occ m r)) := (A ∩ M).card

def sep (M A : Finset (Occ m r)) := Set.InjOn Prod.fst (↑(A ∩ M) : Set (Occ m r))

structure Fit (M : Finset (Occ m r)) (μ : Finset (Occ m r) → ℕ) (Q : Board m r)
    : Prop extends Good r μ Q where
  separate : ∀ j, sep M (Q j)

def ok (M A : Finset (Occ m r)) (x : Occ m r) :=
  x ∈ M → ∀ y ∈ A ∩ M, y.1 ≠ x.1

theorem sep.sub (h : sep M A) (s : D ∩ R ⊆ A ∩ M) : sep R D :=
  fun _ hx _ hy eq => h (s hx) (s hy) eq

theorem Fit.put (h : Fit M μ Q) (law : RowRank m r μ)
    (free : ok M (Q j) x) (inc : x ∉ cl μ (Q j)) :
    Fit M μ (Capacity.put Q j x) := by
  have u := (law.mono (subset_insert x (Q j))).lt_of_ne (Ne.symm (mt mem_cl.mpr inc))
  have lim := (law.mono (subset_univ (insert x (Q j)))).trans_eq law.full
  have bound : load (Q j) x.1 < r :=
    lt_of_le_of_lt (card_le_card inter_subset_left) (by rw [← h.ind]; omega)
  refine ⟨h.toGood.put law bound inc,?_⟩
  intro i
  by_cases e : i = j
  · subst i
    rw [put_self]
    intro y hy z hz eq
    obtain ⟨a,c⟩ := mem_inter.mp hy
    obtain ⟨d,f⟩ := mem_inter.mp hz
    rcases mem_insert.mp a with rfl|ay <;> rcases mem_insert.mp d with rfl|d
    · rfl
    · exact False.elim (free c z (mem_inter.mpr ⟨d,f⟩) eq.symm)
    · exact False.elim (free f y (mem_inter.mpr ⟨ay,c⟩) eq)
    · exact h.separate j (mem_inter.mpr ⟨ay,c⟩) (mem_inter.mpr ⟨d,f⟩) eq
  rw [put_other e]
  exact (h.separate i).sub (inter_subset_inter_right (erase_subset ..))

theorem count_mono (M : Finset (Occ m r)) (sub : A ⊆ D) : count M A ≤ count M D :=
  card_le_card (inter_subset_inter_right sub)

theorem count_insert (M A : Finset (Occ m r)) (x : Occ m r) :
    count M (insert x A) ≤ count M A + 1 := by
  apply le_trans _ (card_insert_le x (A ∩ M))
  apply card_le_card
  intro y hy
  obtain ⟨a,b⟩ := mem_inter.mp hy
  exact mem_insert.mpr ((mem_insert.mp a).imp_right (fun h => mem_inter.mpr ⟨h,b⟩))

theorem pick (se : sep M A)
    (crowd : count M H + 2*count M D < count M A) :
    ∃ X ⊆ A ∩ M, X.card = count M D + 1 ∧
      (∀ x ∈ X, x ∉ H ∧ ok M D x) := by
  classical
  let S := A ∩ M
  let B := S.filter fun x => x.1 ∈ (D ∩ M).image Prod.fst
  have low : B.card ≤ count M D := by
    have eq : (B.image Prod.fst).card = B.card := card_image_of_injOn
      (fun _ hx _ hy h => se (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)
    rw [← eq]
    apply le_trans _ (show ((D ∩ M).image Prod.fst).card ≤ count M D from card_image_le)
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  let G := S \ ((H ∩ M) ∪ B)
  have enough : count M D + 1 ≤ G.card := by
    have h := card_union_le (H ∩ M) B
    have p := card_sdiff_add_card_inter S ((H ∩ M) ∪ B)
    have q := card_le_card (show S ∩ ((H ∩ M) ∪ B) ⊆ (H ∩ M) ∪ B from inter_subset_right)
    change count M H + 2*count M D < S.card at crowd
    change _ ≤ (S \ ((H ∩ M) ∪ B)).card
    unfold count at *
    omega
  obtain ⟨X,sub,size⟩ := exists_subset_card_eq enough
  refine ⟨X,sub.trans sdiff_subset,size,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp (sub hx)
  refine ⟨fun h => b (mem_union_left _ (mem_inter.mpr ⟨h,(mem_inter.mp a).2⟩)),?_⟩
  intro _ y hy eq
  exact b (mem_union_right _ (mem_filter.mpr ⟨a,mem_image.mpr ⟨y,hy,eq⟩⟩))

/-- X and Y are the departing marks and incoming unmarked entries. -/
structure Trade (μ : Finset (Occ m r) → ℕ) (M A D H R Z X Y : Finset (Occ m r)) : Prop where
  send : X ⊆ A ∩ M
  safe : ∀ x ∈ X, x ∉ H ∧ ok M D x
  back : Y ⊆ D
  spent : ∀ y ∈ Y, y ∈ R ∧ y ∉ M ∧ y ∉ Z
  pos : 0 < X.card
  cap : X.card ≤ count M D + 1
  size : X.card = Y.card
  left : μ (((A ∪ Z) \ X) ∪ Y) = r
  right : μ ((D \ Y) ∪ X) = r

theorem trade (law : RowRank m r μ) (se : sep M A) (dis : Disjoint A D)
    (crowd : count M H + 2*count M D < count M A)
    (ca : (A ∪ Z).card = r) (ra : μ (A ∪ Z) = r) (cd : D.card = r) (rd : μ D = r)
    (az : Disjoint A Z) (protect : ∀ y ∈ D, y ∉ M → y ∉ R → y ∈ cl μ ((A ∪ Z) ∩ H)) :
    ∃ X Y, Trade μ M A D H R Z X Y := by
  obtain ⟨S,sub,sz,safe⟩ := pick se crowd
  let U := (A ∪ Z) \ S
  let F := cl μ U ∪ (D ∩ M)
  have base : S ⊆ A := sub.trans inter_subset_left
  have z : Z ⊆ U := fun x hx => mem_sdiff.mpr ⟨mem_union_right _ hx,
    fun h => disjoint_left.mp az (base h) hx⟩
  have fixed : U ⊆ F := (cl_contains _ _).trans subset_union_left
  have f : (A ∪ Z) ∩ H ⊆ U := by
    intro x h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨a,fun u => (safe x u).1 b⟩
  have common : (A ∪ Z) ∩ D ⊆ F := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact fixed (z ((mem_union.mp a).resolve_left fun p => disjoint_left.mp dis p b))
  have cost : μ F < r := by
    have rank := law.sub (cl μ U) (D ∩ M)
    rw [cl_rank law.toRankLaw] at rank
    have su : S.card + U.card = r := by
      rw [add_comm,card_sdiff_add_card_eq_card (base.trans subset_union_left),ca]
    have h := law.bound (D ∩ M)
    have g := law.bound U
    unfold F
    unfold count at sz
    omega
  obtain ⟨X,hx,Y,hy,pos,eq,left,right⟩ := Exclusions.exchange law.toRankLaw
    (fun T => (law.mono (subset_univ T)).trans_eq law.full) ra rd ca cd common cost
  have xs : X ⊆ S := by
    intro x h
    obtain ⟨a,b⟩ := mem_sdiff.mp (hx h)
    exact by_contra (fun hn => b (fixed (mem_sdiff.mpr ⟨a,hn⟩)))
  refine ⟨X,Y,xs.trans sub,fun x h => safe x (xs h),hy.trans sdiff_subset,?_,pos,
    (card_le_card xs).trans_eq sz,eq,left,right⟩
  intro y h
  obtain ⟨a,b⟩ := mem_sdiff.mp (hy h)
  have nm : y ∉ M := fun c => b (mem_union_right _ (mem_inter.mpr ⟨a,c⟩))
  exact ⟨by_contra fun h => b (mem_union_left _ (cl_mono law.toRankLaw f (protect y a nm h))),
    nm,fun h => b (fixed (z h))⟩

theorem Trade.marked (h : Trade μ M A D H R Z X Y) : X ⊆ A := h.send.trans inter_subset_left

theorem Trade.leftMark (h : Trade μ M A D H R Z X Y) :
    ((A \ X) ∪ Y) ∩ M = (A ∩ M) \ X := by
  ext e
  simp only [mem_inter,mem_union,mem_sdiff]
  have := fun hy : e ∈ Y => (h.spent e hy).2.1
  tauto

theorem Trade.rightMark (h : Trade μ M A D H R Z X Y) :
    ((D \ Y) ∪ X) ∩ M = (D ∩ M) ∪ X := by
  ext e
  simp only [mem_inter,mem_union,mem_sdiff]
  have := fun hy : e ∈ Y => (h.spent e hy).2.1
  have := fun hx : e ∈ X => (mem_inter.mp (h.send hx)).2
  tauto

theorem Trade.newSep (h : Trade μ M A D H R Z X Y) (a : sep M A) (d : sep M D) :
    sep M ((A \ X) ∪ Y) ∧ sep M ((D \ Y) ∪ X) := by
  refine ⟨a.sub (h.leftMark ▸ sdiff_subset),?_⟩
  unfold sep; rw [h.rightMark]
  intro x hx y hy eq
  rcases mem_union.mp hx with dx|mx <;> rcases mem_union.mp hy with dy|my
  · exact d dx dy eq
  · exact False.elim ((h.safe y my).2 (mem_inter.mp (h.send my)).2 x dx eq)
  · exact False.elim ((h.safe x mx).2 (mem_inter.mp (h.send mx)).2 y dy eq.symm)
  · exact a (h.send mx) (h.send my) eq

theorem Trade.leftCount (h : Trade μ M A D H R Z X Y) :
    count M ((A \ X) ∪ Y) + X.card = count M A := by
  unfold count; rw [h.leftMark,card_sdiff_add_card_eq_card h.send]

theorem Trade.rightCount (h : Trade μ M A D H R Z X Y) (dis : Disjoint A D) :
    count M ((D \ Y) ∪ X) = count M D + X.card := by
  unfold count; rw [h.rightMark,card_union_of_disjoint]
  exact dis.symm.mono inter_subset_left h.marked

theorem Trade.newCard (h : Trade μ M A D H R Z X Y) (dis : Disjoint A D) :
    ((A \ X) ∪ Y).card = A.card ∧ ((D \ Y) ∪ X).card = D.card := by
  rw [card_union_of_disjoint (dis.mono sdiff_subset h.back),
    card_union_of_disjoint (dis.symm.mono sdiff_subset h.marked)]
  have := card_sdiff_add_card_eq_card h.marked
  have := card_sdiff_add_card_eq_card h.back
  have := h.size
  omega

theorem Trade.newRank (h : Trade μ M A D H R Z X Y) (az : Disjoint A Z) :
    μ (((A \ X) ∪ Y) ∪ Z) = r := by
  have eq : ((A \ X) ∪ Y) ∪ Z = ((A ∪ Z) \ X) ∪ Y := by
    ext e
    simp only [mem_union,mem_sdiff]
    have := fun hx : e ∈ X => disjoint_left.mp az (h.marked hx)
    tauto
  rw [eq,h.left]

def move (Q : Board m r) (b j : Fin m) (X Y : Finset (Occ m r)) (i : Fin m) :=
  if i = b then (Q b \ X) ∪ Y else if i = j then (Q j \ Y) ∪ X else Q i

theorem Fit.dis (h : Fit M μ Q) (ne : b ≠ j) : Disjoint (Q b) (Q j) :=
  disjoint_left.mpr fun _ hb hj => ne (h.unique hb hj)

theorem Fit.move (h : Fit M μ Q) (law : RowRank m r μ) (ne : b ≠ j)
    (u : Trade μ M (Q b) (Q j) H R Z X Y) (az : Disjoint (Q b) Z)
    (sz : (Q b ∪ Z).card = r) (cd : (Q j).card = r) :
    Fit M μ (Marked.move Q b j X Y) ∧ used (Marked.move Q b j X Y) = used Q ∧
    ∀ i, (Marked.move Q b j X Y i).card = (Q i).card := by
  let B := Marked.move Q b j X Y
  have dis := h.dis ne
  have mb : B b = (Q b \ X) ∪ Y := by simp [B,Marked.move]
  have mj : B j = (Q j \ Y) ∪ X := by simp [B,Marked.move,ne.symm]
  have other (i : Fin m) (a : i ≠ b) (c : i ≠ j) : B i = Q i := by simp [B,Marked.move,a,c]
  have size (i : Fin m) : (B i).card = (Q i).card := by
    by_cases a : i = b
    · subst i; rw [mb,(u.newCard dis).1]
    by_cases c : i = j
    · subst i; rw [mj,(u.newCard dis).2]
    rw [other i a c]
  have spec (i : Fin m) (e : Occ m r) : e ∈ B i ↔
      (e ∈ X ∧ i = j) ∨ (e ∈ Y ∧ i = b) ∨ (e ∈ Q i ∧ e ∉ X ∧ e ∉ Y) := by
    by_cases a : i = b
    · subst i
      rw [mb]
      simp only [mem_union,mem_sdiff,ne]
      tauto
    by_cases c : i = j
    · subst i
      rw [mj]
      simp only [mem_union,mem_sdiff,ne.symm]
      tauto
    have hx := fun (hi : e ∈ Q i) (he : e ∈ X) => a (h.unique hi (u.marked he))
    have hy := fun (hi : e ∈ Q i) (he : e ∈ Y) => c (h.unique hi (u.back he))
    rw [other i a c]
    tauto
  have unique : ∀ {e i k}, e ∈ B i → e ∈ B k → i = k := by
    intro e i k hi hk
    rw [spec] at hi hk
    have d : e ∈ X → e ∉ Y := fun h => disjoint_left.mp (dis.mono u.marked u.back) h
    rcases hi with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,c,g⟩ <;>
      rcases hk with ⟨a',rfl⟩|⟨a',rfl⟩|⟨a',c',g'⟩
    all_goals first | rfl | exact h.unique a a' | tauto
  have cover : used B = used Q := by
    ext e
    rw [mem_used,mem_used]
    constructor
    · rintro ⟨i,hi⟩
      rcases (spec i e).mp hi with l|l|l
      · exact ⟨b,u.marked l.1⟩
      · exact ⟨j,u.back l.1⟩
      · exact ⟨i,l.1⟩
    rintro ⟨i,hi⟩
    by_cases a : e ∈ X
    · exact ⟨j,(spec j e).mpr (Or.inl ⟨a,rfl⟩)⟩
    by_cases c : e ∈ Y
    · exact ⟨b,(spec b e).mpr (Or.inr (Or.inl ⟨c,rfl⟩))⟩
    exact ⟨i,(spec i e).mpr (Or.inr (Or.inr ⟨hi,a,c⟩))⟩
  refine ⟨⟨⟨?_,?_,unique⟩,?_⟩,cover,size⟩
  · intro i
    change μ (B i) = (B i).card
    rw [size]
    by_cases a : i = b
    · subst i
      have low : μ (B b ∪ Z) = r := by rw [mb,u.newRank az]
      have bound : (B b ∪ Z).card ≤ r := (card_union_le ..).trans_eq
        (by rw [size,← card_union_of_disjoint az,sz])
      have eq := indepSubset law.toRankLaw (low.trans (le_antisymm ((low.symm.trans_le (law.bound _))) bound))
        (show B b ⊆ B b ∪ Z from subset_union_left)
      rw [eq,size]
    by_cases c : i = j
    · subst i; rw [mj,u.right,cd]
    rw [other i a c,h.ind]
  · intro i t
    exact (card_le_card inter_subset_left).trans ((size i).trans_le (h.size law i))
  · intro i
    change sep M (B i)
    have both := u.newSep (h.separate b) (h.separate j)
    by_cases a : i = b
    · subst i; rw [mb]; exact both.1
    by_cases c : i = j
    · subst i; rw [mj]; exact both.2
    rw [other i a c]; exact h.separate i

theorem Fit.total (h : Fit M μ Q) :
    ∑ j, count M (Q j) ≤ M.card := by
  have part : Partition (used Q ∩ M) (fun j => Q j ∩ M) := by
    refine ⟨fun j e he => mem_inter.mpr ⟨mem_used.mpr ⟨j,(mem_inter.mp he).1⟩,
      (mem_inter.mp he).2⟩,?_⟩
    intro y hy
    obtain ⟨j,hj⟩ := mem_used.mp (mem_inter.mp hy).1
    exact ⟨j,mem_inter.mpr ⟨hj,(mem_inter.mp hy).2⟩,fun i a => h.unique (mem_inter.mp a).1 hj⟩
  exact part.sum_card.trans_le (card_le_card inter_subset_right)

theorem totalMarks (small : ∀ i : Fin m, count M (row r i) ≤ k) : M.card ≤ m*k := by
  have part : Partition M (fun i => row r i ∩ M) := by
    refine ⟨fun _ => inter_subset_right,fun x h => ⟨x.1,mem_inter.mpr ⟨mem_row.mpr rfl,h⟩,?_⟩⟩
    exact fun i g => (mem_row.mp (mem_inter.mp g).1).symm
  rw [← part.sum_card]
  exact (sum_le_sum (s:=univ) (fun i _ => small i)).trans_eq (by simp)

theorem Fit.full (h : Fit M μ Q) (law : RowRank m r μ) (all : used Q = univ)
    (j : Fin m) : (Q j).card = r := by
  have sum : ∑ i, (Q i).card = ∑ _ : Fin m, r := by
    rw [h.part.sum_card,all]; simp [Occ]
  by_contra bad
  exact (sum_lt_sum (fun i _ => h.size law i)
    ⟨j,mem_univ _,(h.size law j).lt_of_ne bad⟩).ne sum

theorem balance (law : RowRank m r μ) (fit : Fit M μ P) (all : used P = univ)
    (small : ∀ i : Fin m, count M (row r i) ≤ k) (pos : 1 ≤ k) :
    ∃ Q, Fit M μ Q ∧ used Q = univ ∧ ∀ j, count M (Q j) ≤ 2*k-1 := by
  classical
  let S := univ.filter (fun Q : Board m r => Fit M μ Q ∧ used Q = univ)
  let g (Q : Board m r) (i : Fin m) := min (count M (Q i)) (2*k-1)
  obtain ⟨Q,mem,best⟩ := exists_max_image S (fun Q => ∑ i, g Q i)
    ⟨P,mem_filter.mpr ⟨mem_univ _,fit,all⟩⟩
  obtain ⟨h,cov⟩ := (mem_filter.mp mem).2
  refine ⟨Q,h,cov,?_⟩
  intro b
  by_contra! heavy
  have ex : ∃ j, count M (Q j) < k := by
    by_contra! bad
    have more := sum_lt_sum (s:=univ) (f:=fun _ : Fin m => k) (g:=fun i => count M (Q i))
      (fun i _ => bad i) ⟨b,mem_univ _,by omega⟩
    have lim := h.total.trans (totalMarks small)
    simp at more
    omega
  obtain ⟨j,light⟩ := ex
  have ne : b ≠ j := by rintro rfl; omega
  have sz := h.full law cov
  have rk (i : Fin m) := (h.ind i).trans (sz i)
  obtain ⟨X,Y,u⟩ := trade (Z:=∅) (H:=∅) (R:=univ) law (h.separate b) (h.dis ne)
    (by simp [count]; unfold count at heavy light; omega)
    (by simpa using sz b) (by simpa using rk b) (sz j) (rk j) (by simp) (by simp)
  obtain ⟨h',used',_⟩ := h.move law ne u (by simp) (by simpa using sz b) (sz j)
  let V := move Q b j X Y
  have worse := best V (mem_filter.mpr ⟨mem_univ _,h',used'.trans cov⟩)
  have a : count M (V b) + X.card = count M (Q b) := by simpa [V,move] using u.leftCount
  have d : count M (V j) = count M (Q j) + X.card := by
    simpa [V,move,ne.symm] using u.rightCount (h.dis ne)
  have gain : g Q b + g Q j < g V b + g V j := by
    unfold g
    have := u.pos
    have := u.cap
    omega
  let T := (univ : Finset (Fin m)).erase b
  have sum (W : Board m r) : ∑ i, g W i = (∑ i ∈ T.erase j, g W i) + g W j + g W b := by
    rw [sum_erase_add _ _ (show j ∈ T by simp [T,ne.symm]),sum_erase_add _ _ (mem_univ _)]
  have eq : ∑ i ∈ T.erase j, g Q i = ∑ i ∈ T.erase j, g V i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ij,it⟩ := mem_erase.mp hi
    have ib := (mem_erase.mp it).1
    simp [g,V,move,ib,ij]
  change ∑ i, g V i ≤ ∑ i, g Q i at worse
  rw [sum V,sum Q,eq] at worse
  omega

end RotaHighGirth.Marked
