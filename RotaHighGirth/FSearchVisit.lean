module
public import RotaHighGirth.FSearchTracked

/-! The one-vacancy search with a fixed block of exceptional marks.
Every receiving column already has one mark of each locked row, so
no fixed entry is a legal departure. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q G : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}

variable {Z : Board m r}

def Holds (Z P : Board m r) := ∀ i, Z i ⊆ P i

def Bolted (Z : Board m r) (M : Finset (Occ m r)) :=
  (∀ i, Z i ⊆ M) ∧ ∀ i, ∀ x ∈ used Z, ∃ y ∈ Z i, y.1 = x.1

theorem Bolted.blocked (locked : Bolted Z M) (holds : Holds Z P)
    (h : ok M (P j) x) : x ∉ used Z := by
  intro hx
  obtain ⟨i,hi⟩ := mem_used.mp hx
  obtain ⟨y,hy,e⟩ := locked.2 j x hx
  exact h (locked.1 i hi) y (mem_inter.mpr ⟨holds j hy,locked.1 j hy⟩) e

theorem Holds.track (h : Holds Z P) (dis : Disjoint R (used Z))
    (w : Tracked k μ M P L R f G j Q) : Holds Z Q :=
  fun i _ hx => w.home i (mem_sdiff.mpr ⟨h i hx,fun a => disjoint_left.mp dis a
    (mem_used.mpr ⟨i,hx⟩)⟩)

def Visits (k : ℕ) (μ : Finset (Occ m r) → ℕ) (M : Finset (Occ m r)) (P : Board m r)
    (L : Finset (Fin m)) (R : Finset (Occ m r)) (f : Occ m r → Fin m) (G : Board m r) : Prop :=
  ∀ j (H : Finset (Occ m r) → Prop),
    (∀ T, μ T = r → H T) →
    (∀ T x Q, Tracked k μ M P L R f G j Q → x ∉ cl μ (Q j ∪ T) →
       H (insert x T) → H T) → H (P j \ R)

theorem Setup.start (s : Setup k μ M P L) (short : (P b).card + 1 = r)
    (full : ∀ i, i ≠ b → (P i).card = r) : Visits k μ M P L ∅ Prod.fst (fun _ => ∅) := by
  intro j H base step
  rw [sdiff_empty]
  by_cases e : j = b
  · subst j
    have light (i : Fin m) : count M (P i) ≤ limit m k := by
      have := s.homeBound i
      have := s.wide
      unfold limit; omega
    have w : Tracked k μ M P L ∅ Prod.fst (fun _ => ∅) b P :=
      ⟨⟨⟨s.fit,rfl,full,short,fun _ => sdiff_subset,fun _ _ h _ => Or.inr (Or.inl h),
        fun i => (light i).trans (Nat.le_succ _),fun i _ high => False.elim (high.not_ge (light i))⟩,
        light b⟩,fun _ => by simp,fun _ _ => by simp⟩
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

theorem Visits.more (bd : Bounded P G R) (hist : Visits k μ M P L R f G) (s : Setup k μ M P L)
    (hx : x ∈ P j) (new : x ∉ R) (w : Tracked k μ M P L R f G b Q)
    (free : ok M (Q b) x) (inc : x ∉ cl μ (Q b))
    (sat : x ∈ M → ∀ i, ∀ e ∉ R, e ∉ M → e ∈ cl μ (P i \ R)) :
    ∃ G', Bounded P G' (insert x R) ∧
      Visits k μ M P L (insert x R) (Function.update f x b) G' := by
  obtain ⟨G',V,mono,bound,v,out⟩ := w.advance s bd hx new free inc sat
  refine ⟨G',bound,?_⟩
  intro i H base step
  have old := hist i H base (fun T y V u => step T y V (u.persist new mono))
  by_cases eq : i = j
  · subst i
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

theorem Visits.expose (s : Visits k μ M P L R f G) (law : RowRank m r μ)
    (j : Fin m) (e : Occ m r) (out : e ∉ cl μ (P j \ R)) :
    ∃ Q, Tracked k μ M P L R f G j Q ∧ e ∉ cl μ (Q j) := by
  apply s j (fun T => e ∉ cl μ T → ∃ Q, Tracked k μ M P L R f G j Q ∧ e ∉ cl μ (Q j)) _ _ out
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

theorem Setup.closed (locked : Bolted Z M) (holds : Holds Z P) (s : Setup k μ M P L) (short : (P b).card + 1 = r)
    (full : ∀ i, i ≠ b → (P i).card = r)
    (bad : ¬∃ V, Fit M μ V ∧ Holds Z V ∧ used P ⊂ used V) :
    ∃ R f G, R ⊆ used P ∧ Disjoint R (used Z) ∧ Bounded P G R ∧ Visits k μ M P L R f G ∧
      ∀ j Q, Tracked k μ M P L R f G j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j) := by
  classical
  let S := univ.filter fun R => R ⊆ used P ∧ Disjoint R (used Z) ∧ ∃ f G, Bounded P G R ∧ Visits k μ M P L R f G
  obtain ⟨R,hR,maximal⟩ := exists_max_image S card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_subset _,by simp,_,fun _ => ∅,by intro; simp,s.start short full⟩⟩
  obtain ⟨sub,dis,f,G,bd,h⟩ := (mem_filter.mp hR).2
  refine ⟨R,f,G,sub,dis,bd,h,?_⟩
  have stop (j Q) (w : Tracked k μ M P L R f G j Q)
      (x : Occ m r) (new : x ∉ R) (free : ok M (Q j) x)
      (sat : x ∈ M → ∀ i, ∀ e ∉ R, e ∉ M → e ∈ cl μ (P i \ R)) :
      x ∈ cl μ (Q j) := by
    by_contra out
    have same := holds.track dis w
    have outside := locked.blocked same free
    by_cases assigned : x ∈ used P
    · obtain ⟨i,hx⟩ := mem_used.mp assigned
      obtain ⟨G',bound,vis⟩ := h.more bd s hx new w free out sat
      have more := maximal (insert x R) (mem_filter.mpr
        ⟨mem_univ _,insert_subset assigned sub,disjoint_insert_left.mpr ⟨outside,dis⟩,_,G',bound,vis⟩)
      rw [card_insert_of_notMem new] at more
      omega
    exact bad ⟨put Q j x,w.fit.put s.law free out,
      fun a y hy => mem_put.mpr (Or.inr ⟨fun e => outside (e ▸ mem_used.mpr ⟨a,hy⟩),same a hy⟩),
      by rw [used_put,w.cover]; exact ssubset_insert assigned⟩
  have prior (i : Fin m) (e : Occ m r) (new : e ∉ R) (um : e ∉ M) :
      e ∈ cl μ (P i \ R) := by
    by_contra out
    obtain ⟨V,v,exc⟩ := h.expose s.law i e out
    exact exc (stop i V v e new (fun g => (um g).elim) (fun g => (um g).elim))
  exact fun j Q w x new free => stop j Q w x new free (fun _ => prior)

theorem Visits.plenty (hist : Visits k μ M P L R f G) (s : Setup k μ M P L)
    (stop : ∀ j Q, Tracked k μ M P L R f G j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j))
    (i : Fin m) (small : count M (row r i) ≤ k) :
    m-22*k ≤ (univ.filter fun j => row r i \ R ⊆ cl μ (P j \ R)).card := by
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
  have bound : B.card ≤ 22*k := by
    have lim : D.card ≤ k := small
    have := card_union_le (L ∪ D.image g) (D.image f)
    have := card_union_le L (D.image g)
    have := card_image_le (s:=D) (f:=g)
    have := card_image_le (s:=D) (f:=f)
    have := s.reserve
    unfold B; omega
  have enough : m-22*k ≤ Bᶜ.card := by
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


end RotaHighGirth.Fixed
