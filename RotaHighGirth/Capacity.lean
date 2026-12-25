module

public import RotaRectangular.Greedy
public import RotaRectangular.Core

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Part C. Capped rainbow assignments. The vacancy moves and rank weights
adapt the rectangular development. Here a witness carries an actual finite
sequence of legal transfers. The row bound counts the original occupants
and the destinations of moved entries separately. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation
namespace RotaRectangular.Capacity

variable {m r c : ℕ}

abbrev Board (m r : ℕ) := Fin m → Finset (Occ m r)

variable {μ : Finset (Occ m r) → ℕ} {P Q : Board m r} {j k : Fin m} {x : Occ m r}

def used (P : Board m r) := univ.biUnion P

@[simp] theorem mem_used : x ∈ used P ↔ ∃ j, x ∈ P j := by
  simp [used]

def row (r : ℕ) (i : Fin m) := univ.image (fun k : Fin r => (i,k))

@[simp] theorem mem_row {i : Fin m} : x ∈ row r i ↔ x.1 = i := by
  rcases x with ⟨a,c⟩
  simp [row,eq_comm]

@[simp] theorem row_card (r : ℕ) (i : Fin m) : (row r i).card = r := by
  rw [row,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

theorem row_part (R : Finset (Occ m r)) :
    Partition (univ \ R) (fun i => row r i \ R) := by
  refine ⟨fun i e he => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩,?_⟩
  intro e he
  exact ⟨e.1,mem_sdiff.mpr ⟨mem_row.mpr rfl,(mem_sdiff.mp he).2⟩,
    fun i hi => (mem_row.mp (mem_sdiff.mp hi).1).symm⟩

def load (A : Finset (Occ m r)) (i : Fin m) := (A ∩ row r i).card

structure Good (c : ℕ) (μ : Finset (Occ m r) → ℕ) (Q : Board m r) : Prop where
  ind : ∀ j, μ (Q j) = (Q j).card
  cap : ∀ j i, load (Q j) i ≤ c
  unique : ∀ {x j k}, x ∈ Q j → x ∈ Q k → j = k

theorem Good.part (h : Good c μ Q) : Partition (used Q) Q := by
  refine ⟨fun j e he => mem_used.mpr ⟨j,he⟩,fun e he => ?_⟩
  obtain ⟨j,hj⟩ := mem_used.mp he
  exact ⟨j,hj,fun k hk => h.unique hk hj⟩

theorem Good.size (h : Good c μ Q) (law : RowRank m r μ) (j : Fin m) :
    (Q j).card ≤ r := by
  rw [← h.ind, ← law.full]
  exact law.mono (subset_univ _)

theorem Good.sdiff_part (h : Good c μ P) (R : Finset (Occ m r)) :
    Partition (used P \ R) (fun j => P j \ R) := by
  refine ⟨fun j e he => mem_sdiff.mpr
    ⟨mem_used.mpr ⟨j,(mem_sdiff.mp he).1⟩,(mem_sdiff.mp he).2⟩,?_⟩
  intro e he
  obtain ⟨j,hj⟩ := mem_used.mp (mem_sdiff.mp he).1
  exact ⟨j,mem_sdiff.mpr ⟨hj,(mem_sdiff.mp he).2⟩,
    fun k hk => h.unique (mem_sdiff.mp hk).1 hj⟩

/-- The same operation covers inserting an unused token and moving a used one. -/
def put (Q : Board m r) (j : Fin m) (x : Occ m r) (k : Fin m) :=
  if k = j then insert x (Q k) else (Q k).erase x

@[simp] theorem put_self : put Q j x j = insert x (Q j) := by simp [put]

theorem put_other (h : k ≠ j) : put Q j x k = (Q k).erase x := by simp [put,h]

theorem mem_put {e : Occ m r} : e ∈ put Q j x k ↔
    (e = x ∧ k = j) ∨ (e ≠ x ∧ e ∈ Q k) := by
  by_cases hk : k = j
  · subst k
    by_cases he : e = x <;> simp [he]
  · simp [put_other hk,hk]

theorem used_put : used (put Q j x) = insert x (used Q) := by
  ext e
  by_cases he : e = x
  · subst e
    exact iff_of_true (mem_used.mpr ⟨j,by simp⟩) (mem_insert_self ..)
  · simp [mem_put,he]

theorem Good.put (h : Good c μ Q) (law : RowRank m r μ)
    (free : load (Q j) x.1 < c) (inc : x ∉ cl μ (Q j)) :
    Good c μ (Capacity.put Q j x) := by
  constructor
  · intro k
    by_cases hk : k = j
    · subst k
      have fresh := mt (@cl_contains _ _ _ μ (Q j) x) inc
      have hi := (law.mono (subset_insert x (Q j))).lt_of_ne
        (Ne.symm (mt mem_cl.mpr inc))
      rw [put_self,card_insert_of_notMem fresh]
      have lim := law.bound (insert x (Q j))
      rw [card_insert_of_notMem fresh] at lim
      have := h.ind j
      omega
    · rw [put_other hk]
      exact indepSubset law.toRankLaw (h.ind k) (erase_subset ..)
  · intro k
    by_cases hk : k = j
    · subst k
      rw [put_self]
      intro i
      unfold load
      by_cases hi : x.1 = i
      · subst i
        have sub : insert x (Q j) ∩ row r x.1 ⊆ insert x (Q j ∩ row r x.1) := by
          intro y hy
          obtain ⟨h,h'⟩ := mem_inter.mp hy
          exact mem_insert.mpr ((mem_insert.mp h).imp_right fun z => mem_inter.mpr ⟨z,h'⟩)
        exact (card_le_card sub).trans ((card_insert_le ..).trans free)
      · have sub : insert x (Q j) ∩ row r i ⊆ Q j ∩ row r i := by
          intro y hy
          obtain ⟨h,h'⟩ := mem_inter.mp hy
          exact mem_inter.mpr ⟨(mem_insert.mp h).resolve_left (fun e => hi (e ▸ mem_row.mp h')),h'⟩
        exact (card_le_card sub).trans (h.cap _ _)
    · rw [put_other hk]
      exact fun i => (card_le_card (inter_subset_inter_right (erase_subset ..))).trans (h.cap k i)
  · intro e a b ha hb
    rcases mem_put.mp ha with ⟨rfl,rfl⟩|⟨ne,ha⟩
    · exact (mem_put.mp hb).elim (fun h => h.2.symm)
        (fun h => False.elim (h.1 rfl))
    · exact h.unique ha ((mem_put.mp hb).resolve_left (fun h => ne h.1)).2

variable {R : Finset (Occ m r)} {f : Occ m r → Fin m} {b : Fin m}

/-- A legal sequence of moves. Each transfer moves an original entry
from its home into a column with room for its row and an increase of rank. -/
inductive Path (c : ℕ) (μ : Finset (Occ m r) → ℕ) (P : Board m r) :
    Fin m → Board m r → Prop
  | start (j : Fin m) : Path c μ P j P
  | move {j b : Fin m} {Q : Board m r} {x : Occ m r} :
    Path c μ P b Q → x ∈ P j → x ∈ Q j → load (Q b) x.1 < c →
    x ∉ cl μ (Q b) → Path c μ P j (put Q b x)

structure Witness (c : ℕ) (μ : Finset (Occ m r) → ℕ) (P : Board m r)
    (R : Finset (Occ m r)) (f : Occ m r → Fin m) (j : Fin m) (Q : Board m r) : Prop where
  good : Good c μ Q
  cover : used Q = used P
  home : ∀ k, P k \ R ⊆ Q k
  place : ∀ k, ∀ e ∈ Q k, e ∈ P k ∨ (e ∈ R ∧ f e = k)
  path : Path c μ P j Q

theorem Witness.persist (w : Witness c μ P R f j Q) (new : x ∉ R) :
    Witness c μ P (insert x R) (Function.update f x b) j Q := by
  refine ⟨w.good,w.cover,fun k => ?_,?_,w.path⟩
  · exact fun _ h => w.home k (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
      fun h' => (mem_sdiff.mp h).2 (mem_insert_of_mem h')⟩)
  intro k e he
  rcases w.place k e he with h|⟨hr,hf⟩
  · exact Or.inl h
  · have ne : e ≠ x := fun eq => new (eq ▸ hr)
    exact Or.inr ⟨mem_insert_of_mem hr,by rw [Function.update_of_ne ne,hf]⟩

theorem Witness.transfer (law : RowRank m r μ) (hx : x ∈ P j)
    (new : x ∉ R) (w : Witness c μ P R f b Q)
    (free : load (Q b) x.1 < c) (inc : x ∉ cl μ (Q b)) :
    Witness c μ P (insert x R) (Function.update f x b) j (put Q b x) := by
  have old := w.persist (b := b) new
  refine ⟨w.good.put law free inc,?_,?_,?_,
    w.path.move hx (w.home j (mem_sdiff.mpr ⟨hx,new⟩)) free inc⟩
  · rw [used_put,w.cover,insert_eq_of_mem (mem_used.mpr ⟨j,hx⟩)]
  · intro k e he
    exact mem_put.mpr (Or.inr ⟨fun eq => (mem_sdiff.mp he).2 (eq.symm ▸ mem_insert_self ..),
      old.home k he⟩)
  · intro k e he
    rcases mem_put.mp he with ⟨rfl,rfl⟩|⟨_,h⟩
    · exact Or.inr ⟨mem_insert_self ..,Function.update_self ..⟩
    · exact old.place _ _ h

/-- Every lost entry has an assignment in which the lost direction lies
outside the span of all retained entries and the surviving column. -/
def History (c : ℕ) (μ : Finset (Occ m r) → ℕ) (P : Board m r)
    (R : Finset (Occ m r)) (f : Occ m r → Fin m) : Prop :=
  ∀ j (H : Finset (Occ m r) → Prop),
    (∀ T, μ T = r → H T) →
    (∀ L x Q, Witness c μ P R f j Q → x ∉ cl μ (Q j ∪ L) →
       H (insert x L) → H L) → H (P j \ R)

theorem initial (law : RowRank m r μ) (hP : Good c μ P) :
    History c μ P ∅ Prod.fst := by
  intro j H base step
  rw [sdiff_empty]
  have w : Witness c μ P ∅ Prod.fst j P :=
    ⟨hP,rfl,fun _ => sdiff_subset,fun _ _ hx => Or.inl hx,.start j⟩
  suffices aux : ∀ d : ℕ, ∀ L, r ≤ μ L + d → P j ⊆ L → H L by
    exact aux r _ (by omega) Subset.rfl
  intro d
  induction d with
  | zero =>
    intro L le _
    exact base L (le_antisymm ((law.mono (subset_univ _)).trans_eq law.full) (by omega))
  | succ d ih =>
    intro L le sub
    by_cases full : μ L = r
    · exact base L full
    have ex : ∃ x, x ∉ cl μ L := by
      by_contra! hall
      have eq : cl μ L = univ := eq_univ_of_forall hall
      exact full (by rw [← cl_rank law.toRankLaw L,eq,law.full])
    obtain ⟨x,hx⟩ := ex
    refine step L x P w (by rwa [union_eq_right.mpr sub]) (ih _ ?_ (sub.trans (subset_insert _ _)))
    have more := (law.mono (subset_insert x L)).lt_of_ne (Ne.symm (mt mem_cl.mpr hx))
    omega

theorem History.step (s : History c μ P R f) (law : RowRank m r μ)
    (hP : Good c μ P) (hx : x ∈ P j) (new : x ∉ R) (w : Witness c μ P R f b Q)
    (free : load (Q b) x.1 < c) (inc : x ∉ cl μ (Q b)) :
    History c μ P (insert x R) (Function.update f x b) := by
  intro k H base step
  have old := s k H base (fun L y T u => step L y T (u.persist new))
  have residual : P k \ insert x R = (P k \ R).erase x := by
    ext e
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [residual]
  by_cases hk : k = j
  · subst k
    have atj := w.home j (mem_sdiff.mpr ⟨hx,new⟩)
    have ne : j ≠ b := by
      rintro rfl
      exact inc (cl_contains _ _ atj)
    apply step _ x _ (w.transfer law hx new free inc)
    · rw [put_other ne, union_eq_left.mpr (erase_subset_erase x (w.home j))]
      intro hin
      have g := mem_cl.mp hin
      rw [insert_erase atj,w.good.ind] at g
      have := law.bound ((Q j).erase x)
      have := card_erase_add_one atj
      omega
    · rw [insert_erase (show x ∈ P j \ R from mem_sdiff.mpr ⟨hx,new⟩)]
      exact old
  · rw [erase_eq_of_notMem (fun he => hk (hP.unique (mem_sdiff.mp he).1 hx))]
    exact old

theorem History.expose (s : History c μ P R f) (law : RowRank m r μ)
    (j : Fin m) (e : Occ m r) (out : e ∉ cl μ (P j \ R)) :
    ∃ Q, Witness c μ P R f j Q ∧ e ∉ cl μ (Q j) := by
  apply s j (fun T => e ∉ cl μ T → ∃ Q, Witness c μ P R f j Q ∧ e ∉ cl μ (Q j)) _ _ out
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

def Augments (c : ℕ) (μ : Finset (Occ m r) → ℕ) (P : Board m r) : Prop :=
  ∃ j Q x, Path c μ P j Q ∧ x ∉ used P ∧ Good c μ (put Q j x) ∧
    used (put Q j x) = insert x (used P)

theorem terminal (law : RowRank m r μ) (hP : Good c μ P) (bad : ¬Augments c μ P) :
    ∃ R f, R ⊆ used P ∧ History c μ P R f ∧
      ∀ j Q, Witness c μ P R f j Q → ∀ x ∉ R, load (Q j) x.1 < c →
        x ∈ cl μ (Q j) := by
  classical
  let S := univ.filter fun R => R ⊆ used P ∧ ∃ f, History c μ P R f
  obtain ⟨R,hR,maximal⟩ := exists_max_image S card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_subset _,_,initial law hP⟩⟩
  obtain ⟨sub,f,h⟩ := (mem_filter.mp hR).2
  refine ⟨R,f,sub,h,?_⟩
  intro j Q w x new free
  by_contra inc
  by_cases assigned : x ∈ used P
  · obtain ⟨k,hx⟩ := mem_used.mp assigned
    have more := maximal (insert x R) (mem_filter.mpr
      ⟨mem_univ _,insert_subset (mem_used.mpr ⟨k,hx⟩) sub,_,h.step law hP hx new w free inc⟩)
    rw [card_insert_of_notMem new] at more
    omega
  · exact bad ⟨j,Q,x,w.path,assigned,w.good.put law free inc,by rw [used_put,w.cover]⟩

/-- Column visits consume row credits. Each original placement and each
recorded transfer can contribute to only one destination. -/
theorem many (law : RowRank m r μ) (posc : 0 < c)
    (width : (r-1)/c + (2*r-1)/c ≤ m)
    (hP : Good c μ P) (s : History c μ P R f)
    (stop : ∀ j Q, Witness c μ P R f j Q →
      ∀ x ∉ R, load (Q j) x.1 < c → x ∈ cl μ (Q j))
    (i : Fin m) (U : Finset (Occ m r)) (hu : U = row r i \ R) (pos : 0 < U.card) :
    (r-1)/c ≤ (univ.filter (fun j => U ⊆ cl μ (P j \ R))).card := by
  let J := univ.filter fun j => ¬ U ⊆ cl μ (P j \ R)
  let V := row r i ∩ R
  let A (j) := P j ∩ row r i
  let B (j) := V.filter fun e => f e = j
  have credit (j) (hj : j ∈ J) : c ≤ (A j).card + (B j).card := by
    have ex : ∃ x ∈ U, x ∉ cl μ (P j \ R) := by
      by_contra! bad
      exact (mem_filter.mp hj).2 (fun e he => bad e he)
    obtain ⟨x,hx,out⟩ := ex
    obtain ⟨Q,w,fail⟩ := s.expose law j x out
    rw [hu] at hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    have full : c ≤ load (Q j) i := le_of_not_gt (fun low =>
      fail (stop j Q w x b (by rwa [mem_row.mp a])))
    refine full.trans ((card_le_card ?_).trans (card_union_le (A j) (B j)))
    intro y hy
    obtain ⟨h,yi⟩ := mem_inter.mp hy
    rcases w.place j y h with orig|⟨hr,hf⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨orig,yi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨yi,hr⟩,hf⟩)
  have partA : Partition (used P ∩ row r i) A := by
    refine ⟨fun j y hy => mem_inter.mpr ⟨mem_used.mpr ⟨j,(mem_inter.mp hy).1⟩,
      (mem_inter.mp hy).2⟩,?_⟩
    intro y hy
    obtain ⟨j,hj⟩ := mem_used.mp (mem_inter.mp hy).1
    exact ⟨j,mem_inter.mpr ⟨hj,(mem_inter.mp hy).2⟩,
      fun _ h => hP.unique (mem_inter.mp h).1 hj⟩
  have partB : Partition V B := by
    refine ⟨fun j => filter_subset _ _,?_⟩
    exact fun y hy => ⟨f y,mem_filter.mpr ⟨hy,rfl⟩,fun j hj => (mem_filter.mp hj).2.symm⟩
  have lim : J.card ≤ (2*r-1)/c := by
    apply (Nat.le_div_iff_mul_le posc).mpr
    calc
      _ = ∑ _j ∈ J, c := by simp
      _ ≤ ∑ j ∈ J, ((A j).card + (B j).card) := sum_le_sum credit
      _ ≤ ∑ j, ((A j).card + (B j).card) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ _ := by
        rw [sum_add_distrib,partA.sum_card,partB.sum_card]
        have orig := card_le_card (show used P ∩ row r i ⊆ row r i from inter_subset_right)
        have eq : U.card + V.card = r := by rw [hu]; exact (card_sdiff_add_card_inter ..).trans (row_card ..)
        rw [row_card] at orig
        omega
  have eq : (univ.filter (fun j => U ⊆ cl μ (P j \ R))).card + J.card = m := by
    simpa [J] using card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun j => U ⊆ cl μ (P j \ R))
  omega

theorem capacityCount (Q : Finset (Occ m r)) (I : Finset (Fin m))
    (posc : 0 < c) (full : ∀ i ∈ I, c ≤ load Q i) :
    I.card ≤ Q.card / c := by
  have part : Partition Q (fun i => Q ∩ row r i) := by
    refine ⟨fun _ => inter_subset_left,?_⟩
    exact fun x hx => ⟨x.1,mem_inter.mpr ⟨hx,mem_row.mpr rfl⟩,
      fun j hj => (mem_row.mp (mem_inter.mp hj).2).symm⟩
  rw [Nat.le_div_iff_mul_le posc]
  calc
    _ = ∑ _i ∈ I, c := by simp
    _ ≤ ∑ i ∈ I, load Q i := sum_le_sum full
    _ ≤ ∑ i, load Q i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := part.sum_card

section Weights
variable (μ : Finset (Occ m r) → ℕ) (F : Finset (Occ m r))

def rise (T A : Finset (Occ m r)) : ℕ := μ (T ∪ A) - μ T
def wt (A : Finset (Occ m r)) : ℝ := ((μ A - μ F : ℕ) : ℝ) / (rise μ F A : ℝ)
def cost (L A : Finset (Occ m r)) : ℝ := wt μ F A * (rise μ L A : ℝ)

variable {μ F} {A B L : Finset (Occ m r)}
theorem cost_end (law : RankLaw μ) (F A : Finset (Occ m r)) :
    cost μ F F A = ↑(μ A - μ F : ℕ) := by
  unfold cost wt
  by_cases h : rise μ F A = 0
  · have := law.mono (show A ⊆ F ∪ A from subset_union_right)
    unfold rise at h
    rw [Nat.sub_eq_zero_of_le (show μ A ≤ μ F by omega)]
    simp
  · exact div_mul_cancel₀ _ (by exact_mod_cast h)

theorem wt_nonneg (μ : Finset (Occ m r) → ℕ) (F A : Finset (Occ m r)) :
    0 ≤ wt μ F A := by unfold wt; positivity

theorem wt_le (law : RankLaw μ) (h : A ⊆ cl μ B) : wt μ F A ≤ wt μ F B := by
  by_cases pos : μ F < μ A
  · have ab := (law.mono h).trans_eq (cl_rank law B)
    have a := law.mono (show A ⊆ F ∪ A from subset_union_right)
    have b := law.mono (show B ⊆ F ∪ B from subset_union_right)
    have sub := law.sub (F ∪ A) (cl μ B)
    rw [cl_rank law] at sub
    have meet := law.mono (show A ⊆ (F ∪ A) ∩ cl μ B from subset_inter subset_union_right h)
    have join := law.mono (show F ∪ B ⊆ (F ∪ A) ∪ cl μ B from
      union_subset_union subset_union_left (cl_contains _ _))
    have pa : 0 < rise μ F A := by unfold rise; omega
    have pb : 0 < rise μ F B := by unfold rise; omega
    unfold wt
    rw [div_le_div_iff₀ (by exact_mod_cast pa) (by exact_mod_cast pb)]
    exact_mod_cast (show (μ A - μ F) * rise μ F B ≤ (μ B - μ F) * rise μ F A from by
      have eA : rise μ F A = (μ A - μ F) + (μ (F ∪ A) - μ A) := by unfold rise; omega
      have eB : rise μ F B = (μ B - μ F) + (μ (F ∪ B) - μ B) := by unfold rise; omega
      rw [eA,eB,Nat.mul_add,Nat.mul_add,Nat.mul_comm (μ A - μ F) (μ B - μ F)]
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)
  · unfold wt
    rw [Nat.sub_eq_zero_of_le (not_lt.mp pos)]
    simp only [Nat.cast_zero,zero_div]
    exact wt_nonneg _ _ _

theorem cost_step (law : RowRank m r μ) (out : x ∉ cl μ L) (A F : Finset (Occ m r)) :
    cost μ F L A = cost μ F (insert x L) A +
      if x ∈ cl μ (L ∪ A) then wt μ F A else 0 := by
  have inc (T : Finset (Occ m r)) (h : x ∉ cl μ T) : μ (insert x T) = μ T + 1 := by
    have hi := (law.mono (subset_insert x T)).lt_of_ne (Ne.symm (mt mem_cl.mpr h))
    have sub := law.sub {x} T
    rw [law.loopless, singleton_union] at sub
    omega
  have a := inc L out
  have b := law.mono (subset_union_left (s₁ := L) (s₂ := A))
  unfold cost rise
  rw [insert_union]
  split
  next h =>
    have c := law.mono (show insert x L ⊆ insert x (L ∪ A) from insert_subset_insert x subset_union_left)
    rw [mem_cl.mp h] at c ⊢
    have eq : μ (L ∪ A) - μ L = μ (L ∪ A) - μ (insert x L) + 1 := by omega
    rw [eq,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  next h =>
    rw [inc _ h, a,Nat.add_sub_add_right,add_zero]
end Weights

theorem pivot_bound (law : RowRank m r μ) (posc : 0 < c) (width : (r-1)/c + (2*r-1)/c ≤ m)
    (hP : Good c μ P) (s : History c μ P R f)
    (stop : ∀ j Q, Witness c μ P R f j Q →
      ∀ x ∉ R, load (Q j) x.1 < c → x ∈ cl μ (Q j))
    (L F : Finset (Occ m r)) (w : Witness c μ P R f j Q)
    (out : x ∉ cl μ (Q j ∪ L)) :
    (∑ i : Fin m, if x ∈ cl μ (L ∪ (row r i \ R)) then wt μ F (row r i \ R) else 0) ≤
    ∑ k, if x ∈ cl μ (L ∪ (P k \ R)) then wt μ F (P k \ R) else 0 := by
  let U (i : Fin m) := row r i \ R
  let W (k : Fin m) := P k \ R
  let I := univ.filter fun i => x ∈ cl μ (L ∪ U i)
  let J := univ.filter fun k => x ∈ cl μ (L ∪ W k)
  rw [← sum_filter, ← sum_filter]
  change ∑ i ∈ I, wt μ F (U i) ≤ ∑ k ∈ J, wt μ F (W k)
  have rows : ∀ i ∈ I, c ≤ load (Q j) i := by
    intro i hi
    by_contra! absent
    have sub : U i ⊆ cl μ (Q j) := by
      intro y hy
      obtain ⟨e,h⟩ := mem_sdiff.mp hy
      exact stop j Q w y h (by rwa [mem_row.mp e])
    have big := cl_mono law.toRankLaw
      (show L ∪ U i ⊆ cl μ (Q j ∪ L) from union_subset
        (subset_union_right.trans (cl_contains _ _))
        (sub.trans (cl_mono law.toRankLaw subset_union_left))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact out big
  have size : I.card ≤ (r-1)/c := by
    apply (capacityCount (Q j) I posc rows).trans
    apply Nat.div_le_div_right
    have le := law.mono (show Q j ⊆ Q j ∪ L from subset_union_left)
    rw [w.good.ind j] at le
    have b := (law.mono (subset_insert x (Q j ∪ L))).lt_of_ne (Ne.symm (mt mem_cl.mpr out))
    have c := (law.mono (subset_univ (insert x (Q j ∪ L)))).trans_eq law.full
    omega
  rcases I.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty]
    exact sum_nonneg fun k _ => wt_nonneg _ _ _
  obtain ⟨i,hi,hm⟩ := exists_max_image I (fun i => wt μ F (U i)) hne
  let K := univ.filter fun k => U i ⊆ cl μ (W k)
  have sub : K ⊆ J := by
    intro k hk
    have inc : U i ⊆ cl μ (W k) := (mem_filter.mp hk).2
    have big := cl_mono law.toRankLaw
      (show L ∪ U i ⊆ cl μ (L ∪ W k) from union_subset
        (subset_union_left.trans (cl_contains _ _))
        (inc.trans (cl_mono law.toRankLaw subset_union_right))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact mem_filter.mpr ⟨mem_univ _,big⟩
  have pos : 0 < (U i).card := by
    by_contra! bad
    have h : x ∈ cl μ (L ∪ U i) := (mem_filter.mp hi).2
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero bad),union_empty] at h
    exact out (cl_mono law.toRankLaw subset_union_right h)
  have le : I.card ≤ K.card := size.trans (many law posc width hP s stop i (U i) rfl pos)
  calc
    _ ≤ ∑ _i ∈ I, wt μ F (U i) := sum_le_sum hm
    _ ≤ ∑ _k ∈ K, wt μ F (U i) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (wt_nonneg _ _ _)
    _ ≤ ∑ k ∈ K, wt μ F (W k) := sum_le_sum fun k hk =>
      wt_le law.toRankLaw (mem_filter.mp hk).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => wt_nonneg _ _ _

theorem compareFlag (law : RowRank m r μ) (posc : 0 < c) (width : (r-1)/c + (2*r-1)/c ≤ m)
    (hP : Good c μ P) (s : History c μ P R f)
    (stop : ∀ j Q, Witness c μ P R f j Q →
      ∀ x ∉ R, load (Q j) x.1 < c → x ∈ cl μ (Q j)) :
    (univ \ R).card ≤ (used P \ R).card := by
  classical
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
    apply s j H
    · intro T ht
      have z (A : Finset (Occ m r)) : cost μ F T A = 0 := by
        have le := (law.mono (subset_univ (T ∪ A))).trans_eq law.full
        change μ T = r at ht
        simp [cost,rise,ht,Nat.sub_eq_zero_of_le le]
      simp [H,z]
    · intro L x Q w out ih
      have no := mt (show x ∈ cl μ L → x ∈ cl μ (Q j ∪ L) from fun h =>
        cl_mono law.toRankLaw subset_union_right h) out
      unfold H at ih ⊢
      simp only [cost_step law no, sum_add_distrib]
      exact add_le_add ih (pivot_bound law posc width hP s stop L F w out)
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

/-- Any unfinished independent assignment satisfying the cell capacity
admits a finite sequence of transfers followed by one new insertion. -/
theorem augment (law : RowRank m r μ) (posc : 0 < c)
    (width : (r-1)/c + (2*r-1)/c ≤ m)
    (hP : Good c μ P) (unfinished : used P ≠ univ) : Augments c μ P := by
  by_contra bad
  obtain ⟨R,f,reached,hist,stop⟩ := terminal law hP bad
  have less := compareFlag law posc width hP hist stop
  have left := card_sdiff_add_card_eq_card (subset_univ R)
  have right := card_sdiff_add_card_eq_card reached
  exact unfinished (eq_of_subset_of_card_le (subset_univ _) (by omega))

theorem partition (law : RowRank m r μ) (posc : 0 < c)
    (width : (r-1)/c + (2*r-1)/c ≤ m) :
    ∃ P : Board m r, Partition univ P ∧ ∀ j, (P j).card = r ∧
      (∀ i, load (P j) i ≤ c) ∧ μ (P j) = r := by
  classical
  let S := univ.filter (Good c μ)
  have empty : Good c μ (fun _ => ∅) :=
    ⟨fun _ => Nat.eq_zero_of_le_zero (law.bound _),by simp [load],by simp⟩
  obtain ⟨P,mem,opt⟩ := exists_max_image S (fun Q => (used Q).card)
    ⟨_,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  have hP := (mem_filter.mp mem).2
  have full : used P = univ := by
    by_contra fail
    obtain ⟨j,Q,x,_,new,ok,eq⟩ := augment law posc width hP fail
    have more := opt _ (mem_filter.mpr ⟨mem_univ _,ok⟩)
    rw [eq,card_insert_of_notMem new] at more
    omega
  have part := hP.part
  rw [full] at part
  have eq := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => hP.size law j)).mp
    (by rw [part.sum_card]; simp [Occ])
  exact ⟨P,part,fun j => ⟨eq j (mem_univ _),hP.cap j,(hP.ind j).trans (eq j (mem_univ _))⟩⟩

variable {α : Type*} {n : ℕ}

def Capped (M : Matroid α) (π : Occ m r → α) (c : ℕ) (Q : Board m r) : Prop :=
  Partition univ Q ∧ ∀ j, (Q j).card = r ∧ (∀ i, load (Q j) i ≤ c) ∧
    Set.InjOn π ↑(Q j) ∧ M.IsBase (π '' (Q j : Set (Occ m r)))

/-- The indexed capacity theorem for an arbitrary matroid. -/
theorem capped (M : Matroid α) (π : Occ m r → α)
    (posc : 0 < c) (width : (r-1)/c + (2*r-1)/c ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (Set.range fun k => π (i,k))) :
    ∃ Q, Capped M π c Q := by
  by_cases hm : 0 < m
  case neg =>
    have : IsEmpty (Fin m) := ⟨fun i => hm (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    refine ⟨fun _ => ∅, ?_, fun j => isEmptyElim j⟩
    constructor <;> simp [Occ]
  obtain ⟨Q,part,cols⟩ := partition (rankOfRows M π hm rank rows) posc width
  refine ⟨Q,part,fun j => ?_⟩
  obtain ⟨size,cap,ind⟩ := cols j
  have hr : M.eRk (π '' (Q j : Set (Occ m r))) = (Q j).card := by
    rw [← occRank_cast,ind,size]
  have same : (π '' (Q j : Set (Occ m r))).encard = (Q j : Set (Occ m r)).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact M.eRk_le_encard _
  have hfin := (Q j).finite_toSet.image π
  have hind : M.Indep (π '' (Q j : Set (Occ m r))) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨size,cap,(Q j).finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,size])⟩

theorem cappedBases (M : Matroid α) (B : Fin m → Finset α)
    (posc : 0 < c) (width : (r-1)/c + (2*r-1)/c ≤ m) (rank : M.eRank = r)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Occ m r → α, (∀ i, Function.Injective (fun k => π (i,k)) ∧
      Set.range (fun k => π (i,k)) = ↑(B i)) ∧ ∃ Q, Capped M π c Q := by
  have card (i : Fin m) : (B i).card = r := by
    have e := (rows i).encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard,rank] at e
    exact_mod_cast e
  obtain ⟨π,enum⟩ := enumerateRows B card
  refine ⟨π,fun i => ⟨?_,enum i⟩,capped M π posc width rank ?_⟩
  · classical
    have eq : univ.image (fun k => π (i,k)) = B i := by
      apply coe_injective
      rw [coe_image,coe_univ,Set.image_univ,enum]
    have h := (card_image_iff (s := univ) (f := fun k => π (i,k))).mp
      (by rw [eq,card,card_univ,Fintype.card_fin])
    exact fun _ _ e => h (mem_univ _) (mem_univ _) e
  · intro i
    rw [enum]
    exact rows i

theorem countPositive {I : Type*} [Fintype I] (a : I → ℕ)
    (total : ∑ i, a i = r) (bd : ∀ i, a i ≤ c) :
    r ≤ (univ.filter fun i => 0 < a i).card * c := by
  rw [← total]
  calc
    _ = ∑ i ∈ univ.filter (fun i => 0 < a i), a i := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split <;> omega
    _ ≤ ∑ _i ∈ univ.filter (fun i => 0 < a i), c := sum_le_sum fun i _ => bd i
    _ = _ := by simp

theorem Capped.spread {M : Matroid α} {π : Occ m r → α} (h : Capped M π c Q) :
    (∀ i, r ≤ (univ.filter fun j => 0 < load (Q j) i).card * c) ∧
    (∀ j, r ≤ (univ.filter fun i => 0 < load (Q j) i).card * c) := by
  constructor
  · intro i
    have part : Partition (row r i) (fun j => Q j ∩ row r i) := by
      refine ⟨fun _ => inter_subset_right,?_⟩
      intro x hx
      obtain ⟨j,hj,uniq⟩ := h.1.2 x (mem_univ _)
      exact ⟨j,mem_inter.mpr ⟨hj,hx⟩,fun k hk => uniq k (mem_inter.mp hk).1⟩
    exact countPositive (fun j => load (Q j) i) (part.sum_card.trans (row_card ..))
      (fun j => (h.2 j).2.1 i)
  · intro j
    have part : Partition (Q j) (fun i => Q j ∩ row r i) := by
      refine ⟨fun _ => inter_subset_left,?_⟩
      exact fun x hx => ⟨x.1,mem_inter.mpr ⟨hx,mem_row.mpr rfl⟩,
        fun i hi => (mem_row.mp (mem_inter.mp hi).2).symm⟩
    exact countPositive (load (Q j)) (part.sum_card.trans (h.2 j).1) (h.2 j).2.1

/-- Cap three, with no restriction on the rank, overlaps or girth. -/
theorem capThree (M : Matroid α) (B : Fin n → Finset α) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i : Set α)) :
    ∃ π : Occ n n → α, (∀ i, Function.Injective (fun k => π (i,k)) ∧
      Set.range (fun k => π (i,k)) = ↑(B i)) ∧ ∃ Q, Capped M π 3 Q ∧
      (∀ i, n ≤ (univ.filter fun j => 0 < load (Q j) i).card * 3) ∧
      (∀ j, n ≤ (univ.filter fun i => 0 < load (Q j) i).card * 3) := by
  obtain ⟨π,enum,Q,part⟩ := cappedBases M B (c := 3) (by decide) (by omega) rank rows
  exact ⟨π,enum,Q,part,part.spread⟩

end RotaRectangular.Capacity
