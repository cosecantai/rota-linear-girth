module
public import RotaHighGirth.Marked

/-! Prioritize unmarked departures before opening a new marked destination.
A crowded column carries a certificate that every unreached unmarked
occurrence is spanned by retained home entries. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}

def limit (m _k : ℕ) := m/3

structure Setup (k : ℕ) (μ : Finset (Occ m r) → ℕ) (M : Finset (Occ m r))
    (P : Board m r) (L : Finset (Fin m)) : Prop where
  law : RowRank m r μ
  fit : Fit M μ P
  reserve : L.card = 20*k
  pos : 1 ≤ k
  wide : 1000*k ≤ m
  total : M.card ≤ m*(2*k)
  homeBound : ∀ i, count M (P i) ≤ 4*k

structure Raw (k : ℕ) (μ : Finset (Occ m r) → ℕ) (M : Finset (Occ m r))
    (P : Board m r) (L : Finset (Fin m)) (R : Finset (Occ m r)) (f : Occ m r → Fin m)
    (j : Fin m) (Q : Board m r) : Prop where
  fit : Fit M μ Q
  cover : used Q = used P
  full : ∀ i, i ≠ j → (Q i).card = r
  short : (Q j).card + 1 = r
  home : ∀ i, P i \ R ⊆ Q i
  place : ∀ i, ∀ e ∈ Q i, e ∈ M → i ∈ L ∨ e ∈ P i ∨ (e ∈ R ∧ f e = i)
  cap : ∀ i, count M (Q i) ≤ limit m k + 1
  protect : ∀ i, i ≠ j → limit m k < count M (Q i) →
    ∀ e ∉ R, e ∉ M → e ∈ cl μ (Q i ∩ P i)

structure Node (k : ℕ) (μ : Finset (Occ m r) → ℕ) (M : Finset (Occ m r))
    (P : Board m r) (L : Finset (Fin m)) (R : Finset (Occ m r)) (f : Occ m r → Fin m)
    (j : Fin m) (Q : Board m r) : Prop extends Raw k μ M P L R f j Q where
  lean : count M (Q j) ≤ limit m k

theorem Setup.light (s : Setup k μ M P L) (h : Fit M μ Q) :
    ∃ i ∈ L, 10*count M (Q i) ≤ m := by
  by_contra! bad
  have pos : 0 < L.card := by rw [s.reserve]; have := s.pos; omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  have less := sum_lt_sum (s:=L) (f:=fun _ => m) (g:=fun i => 10*count M (Q i))
    (fun i hi => (bad i hi).le) ⟨a,ha,bad a ha⟩
  rw [sum_const,Nat.nsmul_eq_mul,s.reserve,← mul_sum] at less
  have upper := (sum_le_univ_sum_of_nonneg (s:=L)
    (f:=fun i => count M (Q i)) (fun _ => Nat.zero_le _)).trans (h.total.trans s.total)
  nlinarith

theorem Raw.lighten (w : Raw k μ M P L R f j Q) (s : Setup k μ M P L)
    (restore : μ (Q j ∪ {x}) = r)
    (shield : limit m k < count M (Q j) → ∀ e ∉ R, e ∉ M → e ∈ cl μ ((Q j ∪ {x}) ∩ P j)) :
    ∃ V, Node k μ M P L R f j V ∧ x ∉ cl μ (V j) ∧ (count M (Q j) ≤ limit m k → V = Q) := by
  have law := s.law
  have rank : μ (insert x (Q j)) = r := by simpa [union_comm,singleton_union] using restore
  have short := w.short
  have fresh : x ∉ Q j := by
    intro h
    rw [insert_eq_of_mem h,w.fit.ind] at rank
    omega
  by_cases light : count M (Q j) ≤ limit m k
  · refine ⟨Q,⟨w,light⟩,(fun h => ?_),fun _ => rfl⟩
    rw [mem_cl.mp h,w.fit.ind] at rank
    omega
  obtain ⟨b,hb,low⟩ := s.light w.fit
  have high := s.homeBound j
  have wide := s.wide
  have room : 2*count M (Q b)+1 ≤ limit m k := by unfold limit; have := s.pos; omega
  have ne : j ≠ b := by rintro rfl; omega
  have heavy : count M (P j) + 2*count M (Q b) < count M (Q j) := by
    unfold limit at *; omega
  have a : Disjoint (Q j) {x} := by simp [fresh]
  have sz : (Q j ∪ {x}).card = r := by rw [card_union_of_disjoint a,card_singleton,short]
  have bc := w.full b ne.symm
  obtain ⟨X,Y,u⟩ := trade (H:=P j) (Z:={x}) (R:=R) law (w.fit.separate j)
    (w.fit.dis ne) heavy sz restore bc ((w.fit.ind b).trans bc) a
    (fun e _ hm hr => shield (by omega) e hr hm)
  obtain ⟨fit,cov,size⟩ := w.fit.move law ne u a sz bc
  let V := move Q j b X Y
  have l : V j = (Q j \ X) ∪ Y := by simp [V,move]
  have d : V b = (Q b \ Y) ∪ X := by simp [V,move,ne.symm]
  have oth (i : Fin m) (ij : i ≠ j) (ib : i ≠ b) : V i = Q i := by simp [V,move,ij,ib]
  have lc : count M (V j) ≤ limit m k := by
    rw [l]; have := u.leftCount; have := u.pos; have := w.cap j; omega
  have dc : count M (V b) ≤ limit m k := by
    rw [d,u.rightCount (w.fit.dis ne)]; have := u.cap; omega
  refine ⟨V,⟨⟨fit,cov.trans w.cover,fun i h => (size i).trans (w.full i h),
    by rw [show (V j).card = (Q j).card from size j,short],?_,?_,?_,?_⟩,lc⟩,?_,fun h => (light h).elim⟩
  · intro i e he
    by_cases ij : i = j
    · subst i; rw [l]
      exact mem_union_left _ (mem_sdiff.mpr ⟨w.home _ he,
        fun u' => (u.safe _ u').1 (mem_sdiff.mp he).1⟩)
    by_cases ib : i = b
    · subst i; rw [d]
      exact mem_union_left _ (mem_sdiff.mpr ⟨w.home _ he,
        fun hy => (mem_sdiff.mp he).2 (u.spent _ hy).1⟩)
    rw [oth i ij ib]; exact w.home _ he
  · intro i e he mark
    by_cases ib : i = b
    · subst i; exact Or.inl hb
    by_cases ij : i = j
    · subst i; rw [l] at he
      exact w.place j e (mem_sdiff.mp ((mem_union.mp he).resolve_right
        (fun hy => (u.spent _ hy).2.1 mark))).1 mark
    rw [oth i ij ib] at he; exact w.place i e he mark
  · intro i
    by_cases ij : i = j
    · subst i; omega
    by_cases ib : i = b
    · subst i; omega
    rw [oth i ij ib]; exact w.cap i
  · intro i ij
    by_cases ib : i = b
    · subst i; intro h; omega
    rw [oth i ij ib]; exact w.protect i ij
  intro hin
  have rise : μ (V j ∪ {x}) = r := by rw [l,u.newRank a]
  rw [union_comm,singleton_union,mem_cl.mp hin,fit.ind,size] at rise
  omega

theorem Node.persist (w : Node k μ M P L R f j Q) (new : x ∉ R) :
    Node k μ M P L (insert x R) (Function.update f x b) j Q := by
  refine ⟨⟨w.fit,w.cover,w.full,w.short,?_,?_,w.cap,?_⟩,w.lean⟩
  · intro i e he
    exact w.home i (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun g =>
      (mem_sdiff.mp he).2 (mem_insert_of_mem g)⟩)
  · intro i e he hm
    rcases w.place i e he hm with h|h|⟨hr,hf⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    have ne : e ≠ x := fun eq => new (eq ▸ hr)
    exact Or.inr (Or.inr ⟨mem_insert_of_mem hr,by rw [Function.update_of_ne ne,hf]⟩)
  exact fun i ne high e hr => w.protect i ne high e (fun h => hr (mem_insert_of_mem h))

theorem Node.transfer (s : Setup k μ M P L)
    (w : Node k μ M P L R f b Q) (hx : x ∈ P j) (new : x ∉ R)
    (free : ok M (Q b) x) (inc : x ∉ cl μ (Q b))
    (sat : x ∈ M → ∀ i, ∀ e ∉ R, e ∉ M → e ∈ cl μ (P i \ R)) :
    ∃ V, Node k μ M P L (insert x R) (Function.update f x b) j V ∧ x ∉ cl μ (V j) ∧
      (count M (Q j) ≤ limit m k → V = put Q b x) := by
  have atj := w.home j (mem_sdiff.mpr ⟨hx,new⟩)
  have ne : j ≠ b := by rintro rfl; exact inc (cl_contains _ _ atj)
  have fresh : x ∉ Q b := fun h => inc (cl_contains _ _ h)
  have old := w.persist (b:=b) new
  let V := put Q b x
  have away (i : Fin m) (ij : i ≠ j) (ib : i ≠ b) : V i = Q i := by
    unfold V
    rw [put_other ib,erase_eq_of_notMem (fun h => ij (w.fit.unique h atj))]
  have here : V b = insert x (Q b) := put_self
  have there : V j = (Q j).erase x := put_other ne
  have high : count M (V b) ≤ limit m k + 1 :=
    here ▸ (count_insert M (Q b) x).trans (Nat.add_le_add_right w.lean 1)
  have raw : Raw k μ M P L (insert x R) (Function.update f x b) j V := by
    refine ⟨w.fit.put s.law free inc,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold V; rw [used_put,w.cover,insert_eq_of_mem (mem_used.mpr ⟨j,hx⟩)]
    · intro i ij
      by_cases ib : i = b
      · subst i; rw [here,card_insert_of_notMem fresh,w.short]
      rw [away i ij ib,w.full i ib]
    · rw [there,card_erase_add_one atj,w.full j ne]
    · intro i e he
      exact mem_put.mpr (Or.inr ⟨fun eq => (mem_sdiff.mp he).2 (eq.symm ▸ mem_insert_self ..),
        old.home i he⟩)
    · intro i e he mark
      rcases mem_put.mp he with ⟨rfl,rfl⟩|⟨_,h⟩
      · exact Or.inr (Or.inr ⟨mem_insert_self ..,Function.update_self ..⟩)
      exact old.place i e h mark
    · intro i
      by_cases ib : i = b
      · subst i; exact high
      unfold V; rw [put_other ib]; exact (count_mono M (erase_subset ..)).trans (w.cap _)
    intro i ij
    by_cases ib : i = b
    · subst i
      intro large e hr hm
      have mark : x ∈ M := by
        by_contra notm
        have le : V b ∩ M ⊆ Q b ∩ M := by
          rw [here]
          intro y hy
          obtain ⟨a,c⟩ := mem_inter.mp hy
          exact mem_inter.mpr ⟨(mem_insert.mp a).resolve_left (fun eq => notm (eq ▸ c)),c⟩
        exact large.not_ge ((card_le_card le).trans w.lean)
      apply cl_mono s.law.toRankLaw _ (sat mark b e (fun h => hr (mem_insert_of_mem h)) hm)
      intro y hy
      rw [here]
      exact mem_inter.mpr ⟨mem_insert_of_mem (w.home b hy),(mem_sdiff.mp hy).1⟩
    rw [away i ij ib]
    exact old.protect i ib
  have eq : V j ∪ {x} = Q j := by rw [there,union_comm,singleton_union,insert_erase atj]
  obtain ⟨W,ww,out,pure⟩ := raw.lighten s (x:=x) (by rw [eq,w.fit.ind,w.full j ne]) (by
    rw [eq,there]
    intro lim e hr
    exact w.protect j ne (lim.trans_le (count_mono M (erase_subset ..))) e
      (fun h => hr (mem_insert_of_mem h)))
  exact ⟨W,ww,out,fun small => pure (by rw [there]; exact (count_mono M (erase_subset ..)).trans small)⟩

end RotaHighGirth.Fixed
