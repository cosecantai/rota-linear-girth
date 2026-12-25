module
public import RotaHighGirth.MarkedTransfer

/-! A maximal family of witnesses. Unmarked occurrences are unrestricted
by the row constraint, so maximality first rules out an unmarked exit
and then certifies that any new crowded destination is protected. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}

def Visits (k : ℕ) (μ : Finset (Occ m r) → ℕ) (M : Finset (Occ m r)) (P : Board m r)
    (L : Finset (Fin m)) (R : Finset (Occ m r)) (f : Occ m r → Fin m) : Prop :=
  ∀ j (H : Finset (Occ m r) → Prop),
    (∀ T, μ T = r → H T) →
    (∀ T x Q, Node k μ M P L R f j Q → x ∉ cl μ (Q j ∪ T) →
       H (insert x T) → H T) → H (P j \ R)

theorem Setup.start (s : Setup k μ M P L) (short : (P b).card + 1 = r)
    (full : ∀ i, i ≠ b → (P i).card = r) : Visits k μ M P L ∅ Prod.fst := by
  intro j H base step
  rw [sdiff_empty]
  by_cases e : j = b
  · subst j
    have light (i : Fin m) : count M (P i) ≤ limit m k := by
      have := s.homeBound i
      have := s.wide
      unfold limit; omega
    have w : Node k μ M P L ∅ Prod.fst b P :=
      ⟨⟨s.fit,rfl,full,short,fun _ => sdiff_subset,fun _ _ h _ => Or.inr (Or.inl h),
        fun i => (light i).trans (Nat.le_succ _),fun i _ high => False.elim (high.not_ge (light i))⟩,
        light b⟩
    have ex : ∃ x, x ∉ cl μ (P b) := by
      by_contra! all
      have a := cl_rank s.law.toRankLaw (P b)
      rw [eq_univ_of_forall all,s.law.full,s.fit.ind] at a
      omega
    obtain ⟨x,hx⟩ := ex
    apply step _ x P w (by simpa using hx)
    apply base
    have h := (s.law.mono (subset_insert x (P b))).lt_of_ne (Ne.symm (mt mem_cl.mpr hx))
    rw [s.fit.ind] at h
    exact le_antisymm ((s.law.mono (subset_univ _)).trans_eq s.law.full) (by omega)
  exact base _ ((s.fit.ind j).trans (full j e))

theorem Visits.more (hist : Visits k μ M P L R f) (s : Setup k μ M P L)
    (hx : x ∈ P j) (new : x ∉ R) (w : Node k μ M P L R f b Q)
    (free : ok M (Q b) x) (inc : x ∉ cl μ (Q b))
    (sat : x ∈ M → ∀ i, ∀ e ∉ R, e ∉ M → e ∈ cl μ (P i \ R)) :
    Visits k μ M P L (insert x R) (Function.update f x b) := by
  intro i H base step
  have old := hist i H base (fun T y V u => step T y V (u.persist new))
  by_cases eq : i = j
  · subst i
    obtain ⟨V,v,out⟩ := w.transfer s hx new free inc sat
    apply step _ x V v
    · rw [union_eq_left.mpr (v.home j)]
      exact out
    have e : insert x (P j \ insert x R) = P j \ R := by
      ext y
      by_cases hy : y = x <;> simp [hy,hx,new]
    rwa [e]
  have h : x ∉ P i := fun hi => eq (s.fit.unique hi hx)
  have e : P i \ insert x R = P i \ R := by
    ext y
    by_cases hy : y = x <;> simp [hy,h]
  rwa [e]

theorem Visits.expose (s : Visits k μ M P L R f) (law : RowRank m r μ)
    (j : Fin m) (e : Occ m r) (out : e ∉ cl μ (P j \ R)) :
    ∃ Q, Node k μ M P L R f j Q ∧ e ∉ cl μ (Q j) := by
  apply s j (fun T => e ∉ cl μ T → ∃ Q, Node k μ M P L R f j Q ∧ e ∉ cl μ (Q j)) _ _ out
  · intro T full absent
    have := (law.mono (subset_univ (insert e T))).trans_eq law.full
    have hi := (law.mono (subset_insert e T)).lt_of_ne (Ne.symm (mt mem_cl.mpr absent))
    omega
  intro L a Q w outside ih absent
  by_cases old : e ∈ cl μ (insert a L)
  · refine ⟨Q,w,fun inside => ?_⟩
    have ha : a ∉ cl μ (insert e L) := by
      intro h
      have u := cl_mono law.toRankLaw
        (show insert e L ⊆ cl μ (Q j ∪ L) from insert_subset
          (cl_mono law.toRankLaw subset_union_left inside)
          (subset_union_right.trans (cl_contains μ _))) h
      rw [cl_idem law.toRankLaw] at u
      exact outside u
    have hi := (law.mono (subset_insert e L)).lt_of_ne (Ne.symm (mt mem_cl.mpr absent))
    have hj := (law.mono (subset_insert a (insert e L))).lt_of_ne (Ne.symm (mt mem_cl.mpr ha))
    rw [insert_comm,mem_cl.mp old] at hj
    have h := law.sub {a} L
    rw [singleton_union,law.loopless] at h
    omega
  exact ih old

theorem Setup.closed (s : Setup k μ M P L) (short : (P b).card + 1 = r)
    (full : ∀ i, i ≠ b → (P i).card = r)
    (bad : ¬∃ V, Fit M μ V ∧ used P ⊂ used V) :
    ∃ R f, R ⊆ used P ∧ Visits k μ M P L R f ∧
      ∀ j Q, Node k μ M P L R f j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j) := by
  classical
  let S := univ.filter fun R => R ⊆ used P ∧ ∃ f, Visits k μ M P L R f
  obtain ⟨R,hR,maximal⟩ := exists_max_image S card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_subset _,_,s.start short full⟩⟩
  obtain ⟨sub,f,h⟩ := (mem_filter.mp hR).2
  refine ⟨R,f,sub,h,?_⟩
  have stop (j Q) (w : Node k μ M P L R f j Q)
      (x : Occ m r) (new : x ∉ R) (free : ok M (Q j) x)
      (sat : x ∈ M → ∀ i, ∀ e ∉ R, e ∉ M → e ∈ cl μ (P i \ R)) :
      x ∈ cl μ (Q j) := by
    by_contra out
    by_cases assigned : x ∈ used P
    · obtain ⟨i,hx⟩ := mem_used.mp assigned
      have more := maximal (insert x R) (mem_filter.mpr
        ⟨mem_univ _,insert_subset assigned sub,_,h.more s hx new w free out sat⟩)
      rw [card_insert_of_notMem new] at more
      omega
    exact bad ⟨put Q j x,w.fit.put s.law free out,
      by rw [used_put,w.cover]; exact ssubset_insert assigned⟩
  have prior (i : Fin m) (e : Occ m r) (new : e ∉ R) (um : e ∉ M) :
      e ∈ cl μ (P i \ R) := by
    by_contra out
    obtain ⟨V,v,exc⟩ := h.expose s.law i e out
    exact exc (stop i V v e new (fun g => (um g).elim) (fun g => (um g).elim))
  exact fun j Q w x new free => stop j Q w x new free (fun _ => prior)

theorem Visits.plenty (hist : Visits k μ M P L R f) (s : Setup k μ M P L)
    (stop : ∀ j Q, Node k μ M P L R f j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j))
    (i : Fin m) :
    limit m k ≤ (univ.filter fun j => row r i \ R ⊆ cl μ (P j \ R)).card := by
  classical
  have owner : ∀ x : Occ m r, ∃ j, ∀ a, x ∈ P a → j = a := by
    intro x
    by_cases h : x ∈ used P
    · obtain ⟨j,hj⟩ := mem_used.mp h
      exact ⟨j,fun a g => s.fit.unique hj g⟩
    exact ⟨i,fun a g => False.elim (h (mem_used.mpr ⟨a,g⟩))⟩
  choose g hg using owner
  let D := row r i ∩ M
  let B := L ∪ D.image g ∪ D.image f
  have bound : B.card ≤ 7*k := by
    have lim : D.card ≤ k := s.small i
    have := card_union_le (L ∪ D.image g) (D.image f)
    have := card_union_le L (D.image g)
    have := card_image_le (s:=D) (f:=g)
    have := card_image_le (s:=D) (f:=f)
    have := s.reserve
    unfold B; omega
  have enough : limit m k ≤ Bᶜ.card := by
    rw [card_compl,Fintype.card_fin]; exact Nat.sub_le_sub_left bound _
  apply enough.trans
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro e he
  obtain ⟨ei,new⟩ := mem_sdiff.mp he
  by_contra out
  obtain ⟨Q,w,exc⟩ := hist.expose s.law j e out
  apply exc (stop j Q w e new _)
  intro _ x hx first
  obtain ⟨a,b⟩ := mem_inter.mp hx
  have xd : x ∈ D := mem_inter.mpr ⟨mem_row.mpr (first.trans (mem_row.mp ei)),b⟩
  apply (mem_compl.mp hj)
  rcases w.place j x a b with l|home|dest
  · exact mem_union_left _ (mem_union_left _ l)
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,xd,hg x j home⟩))
  exact mem_union_right _ (mem_image.mpr ⟨x,xd,dest.2⟩)

theorem Visits.pivot (hist : Visits k μ M P L R f) (s : Setup k μ M P L)
    (stop : ∀ j Q, Node k μ M P L R f j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j))
    (T F : Finset (Occ m r)) (w : Node k μ M P L R f j Q)
    (out : x ∉ cl μ (Q j ∪ T)) :
    (∑ i : Fin m, if x ∈ cl μ (T ∪ (row r i \ R)) then wt μ F (row r i \ R) else 0) ≤
    ∑ k, if x ∈ cl μ (T ∪ (P k \ R)) then wt μ F (P k \ R) else 0 := by
  have law := s.law
  let U (i : Fin m) := row r i \ R
  let W (k : Fin m) := P k \ R
  let I := univ.filter fun i => x ∈ cl μ (T ∪ U i)
  let J := univ.filter fun k => x ∈ cl μ (T ∪ W k)
  rw [← sum_filter, ← sum_filter]
  change ∑ i ∈ I, wt μ F (U i) ≤ ∑ k ∈ J, wt μ F (W k)
  have rows : I ⊆ (Q j ∩ M).image Prod.fst := by
    intro i hi
    by_contra absent
    have sub : U i ⊆ cl μ (Q j) := by
      intro y hy
      obtain ⟨e,h⟩ := mem_sdiff.mp hy
      exact stop j Q w y h (fun _ z hz eq => absent
        (mem_image.mpr ⟨z,hz,eq.trans (mem_row.mp e)⟩))
    have big := cl_mono law.toRankLaw
      (show T ∪ U i ⊆ cl μ (Q j ∪ T) from union_subset
        (subset_union_right.trans (cl_contains _ _))
        (sub.trans (cl_mono law.toRankLaw subset_union_left))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact out big
  have size : I.card ≤ limit m k := (card_le_card rows).trans (card_image_le.trans w.lean)
  rcases I.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty]
    exact sum_nonneg fun k _ => wt_nonneg _ _ _
  obtain ⟨i,hi,hm⟩ := exists_max_image I (fun i => wt μ F (U i)) hne
  let K := univ.filter fun k => U i ⊆ cl μ (W k)
  have sub : K ⊆ J := by
    intro k hk
    have inc : U i ⊆ cl μ (W k) := (mem_filter.mp hk).2
    have big := cl_mono law.toRankLaw
      (show T ∪ U i ⊆ cl μ (T ∪ W k) from union_subset
        (subset_union_left.trans (cl_contains _ _))
        (inc.trans (cl_mono law.toRankLaw subset_union_right))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact mem_filter.mpr ⟨mem_univ _,big⟩
  have le : I.card ≤ K.card := size.trans (hist.plenty s stop i)
  calc
    _ ≤ ∑ _i ∈ I, wt μ F (U i) := sum_le_sum hm
    _ ≤ ∑ _k ∈ K, wt μ F (U i) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (wt_nonneg _ _ _)
    _ ≤ ∑ k ∈ K, wt μ F (W k) := sum_le_sum fun k hk =>
      wt_le law.toRankLaw (mem_filter.mp hk).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => wt_nonneg _ _ _

theorem Visits.compare (hist : Visits k μ M P L R f) (s : Setup k μ M P L)
    (stop : ∀ j Q, Node k μ M P L R f j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j)) :
    (univ \ R).card ≤ (used P \ R).card := by
  classical
  have law := s.law
  have hP := s.fit.toGood
  let U (i : Fin m) := row r i \ R
  let W (j : Fin m) := P j \ R
  rw [← (row_part R).sum_card,← (hP.sdiff_part R).sum_card]
  change ∑ i, (U i).card ≤ ∑ j, (W j).card
  by_cases m0 : m = 0
  · subst m; simp
  have : NeZero m := ⟨m0⟩
  obtain ⟨j,_,low⟩ := exists_min_image (univ : Finset (Fin m)) (fun k => μ (W k)) univ_nonempty
  let F := W j
  let H (L : Finset (Occ m r)) := (∑ i, cost μ F L (U i)) ≤ ∑ k, cost μ F L (W k)
  have final : H F := by
    apply hist j H
    · intro T ht
      have z (A : Finset (Occ m r)) : cost μ F T A = 0 := by
        have le := (law.mono (subset_univ (T ∪ A))).trans_eq law.full
        change μ T = r at ht
        unfold Capacity.cost Capacity.rise; simp [ht,Nat.sub_eq_zero_of_le le]
      simp [H,z]
    · intro L x Q w out ih
      have no := mt (show x ∈ cl μ L → x ∈ cl μ (Q j ∪ L) from fun h =>
        cl_mono law.toRankLaw subset_union_right h) out
      unfold H at ih ⊢
      simp only [cost_step law no, sum_add_distrib]
      exact add_le_add ih (hist.pivot s stop L F w out)
  unfold H at final
  simp only [cost_end law.toRankLaw] at final
  have le : (∑ i, (μ (U i) - μ F)) ≤ ∑ k, (μ (W k) - μ F) := by exact_mod_cast final
  have indU (i : Fin m) : μ (U i) = (U i).card :=
    indepSubset law.toRankLaw ((law.rows i).trans (row_card r i).symm) sdiff_subset
  have indW (j : Fin m) : μ (W j) = (W j).card :=
    indepSubset law.toRankLaw (hP.ind j) sdiff_subset
  calc
    _ ≤ ∑ i, ((μ (U i) - μ F) + μ F) := sum_le_sum fun i _ => by rw [indU]; omega
    _ ≤ ∑ j, ((μ (W j) - μ F) + μ F) := by
      rw [sum_add_distrib, sum_add_distrib]; exact Nat.add_le_add_right le _
    _ = _ := sum_congr rfl fun k _ => by
      rw [Nat.sub_add_cancel (show μ F ≤ μ (W k) from low k (mem_univ k)),indW]

theorem Setup.fill (s : Setup k μ M P L) (short : (P b).card + 1 = r)
    (full : ∀ i, i ≠ b → (P i).card = r) (unfinished : used P ≠ univ) :
    ∃ V, Fit M μ V ∧ used P ⊂ used V := by
  by_contra bad
  obtain ⟨R,f,reached,hist,stop⟩ := s.closed short full bad
  have less := hist.compare s stop
  have left := card_sdiff_add_card_eq_card (subset_univ R)
  have right := card_sdiff_add_card_eq_card reached
  exact unfinished (eq_of_subset_of_card_le (subset_univ _) (by omega))

end RotaHighGirth.Marked
