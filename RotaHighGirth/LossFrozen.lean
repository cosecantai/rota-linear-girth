module
public import RotaHighGirth.LossStep
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Saturate the dense flats, keeping all columns independent and all rows sparse. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

def Logbook (M : Matroid E) (B : Fin n → Finset E) (k : ℕ) (t : ℝ) (A : Finset E) : Prop :=
  ∃ (l : ℕ) (F : ℕ → Set E) (z : ℕ → E), A.card ≤ k+l ∧
    (∀ i < l, ((misses (univ.biUnion B) (F i)).card : ℝ) ≤ t * (univ.biUnion B).card) ∧
    (∀ i < l, M.closure (F i) = F i) ∧
    (∀ i < l, z i ∈ M.E ∧ z i ∉ F i ∧ z i ∈ A) ∧
    (∀ i j, i < j → j < l → z i ∈ F j)

theorem Logbook.room {A : Finset E} (h : Logbook M B k t A) (d : Data M B k t) :
    A.card < 3*k := by
  obtain ⟨l,F,z,size,dense,closed,out,later⟩ := h
  by_contra! full
  have hi : 2*k ≤ l := by omega
  have hn : 4 ≤ n := by have := d.pos; have := d.width; omega
  exact noLongChain (H:=F) d.rk d.loss d.total hn d.pos d.ht d.tiny d.slow
    (fun i g => dense i (g.trans_le hi)) z (fun i g => closed i (g.trans_le hi))
    (fun i g => ⟨(out i (g.trans_le hi)).1,(out i (g.trans_le hi)).2.1⟩)
    (fun i j a b => later i j a (b.trans_le hi))

theorem Logbook.append {A : Finset E} {x : E} (h : Logbook M B k t A)
    (closed : M.closure H = H) (inside : (↑A : Set E) ⊆ H)
    (dense : ((misses (univ.biUnion B) H).card : ℝ) ≤ t * (univ.biUnion B).card)
    (g : x ∈ M.E) (no : x ∉ H) : Logbook M B k t (insert x A) := by
  obtain ⟨l,F,z,size,small,cl,out,later⟩ := h
  refine ⟨l+1,fun i => if i = l then H else F i,fun i => if i = l then x else z i,
    by have := card_insert_le x A; omega,?_,?_,?_,?_⟩
  · intro i hi
    by_cases e : i = l
    · simpa [e]
    simpa [e] using small i (by omega)
  · intro i hi
    by_cases e : i = l
    · simpa [e]
    simpa [e] using cl i (by omega)
  · intro i hi
    by_cases e : i = l
    · simp [e,g,no]
    obtain ⟨a,b,c⟩ := out i (by omega)
    simp [e,a,b,c]
  intro i j lt lim
  have il : i < l := by omega
  by_cases e : j = l
  · simpa [e,il.ne] using inside (out i il).2.2
  simpa [e,il.ne] using later i j lt (by omega)

theorem Data.freeze (d : Data M B k t) :
    ∃ P, Board M B k P ∧ ∀ j H, M.closure H = H → (↑(P j) : Set E) ⊆ H → ¬ M.E ⊆ H →
      t * (univ.biUnion B).card < ((misses (univ.biUnion B) H).card : ℝ) := by
  let states := (range (3*k*n+1)).filter fun a => ∃ P, Board M B k P ∧
    (∀ j, Logbook M B k t (P j)) ∧ (univ.biUnion P).card = a
  have admissible (P) (p : Board M B k P) (log : ∀ j, Logbook M B k t (P j)) :
      (univ.biUnion P).card ∈ states :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le p.count),P,p,log,rfl⟩
  have init : states.Nonempty := by
    obtain ⟨P,p,sz⟩ := d.start
    refine ⟨_,admissible P p ?_⟩
    intro j
    have hn : 0 < n := by have := d.width; have := d.pos; omega
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B ⟨0,hn⟩).card by rw [d.size]; exact hn)
    exact ⟨0,fun _ => ∅,fun _ => x,sz j,by simp,by simp,by simp,by simp⟩
  obtain ⟨a,ha,maximal⟩ := exists_max_image states id init
  obtain ⟨P,p,log,rfl⟩ := (mem_filter.mp ha).2
  refine ⟨P,p,?_⟩
  intro j H closed inside proper
  by_contra! dense
  obtain ⟨x,g,no,u,_,more⟩ := p.extend d closed inside proper ((log j).room d)
  have next (i) : Logbook M B k t (add P j x i) := by
    by_cases e : i = j
    · subst i
      rw [addSelf]
      exact (log j).append closed inside dense g no
    simpa [add,e] using log i
  exact more.not_ge (maximal _ (admissible _ u next))

def tau (n k : ℕ) : ℝ := min 1 (Real.log n / k) / 100

theorem threshold (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n) :
    0 < tau n k ∧ 100*tau n k ≤ 1 ∧ 100*tau n k*k ≤ Real.log n ∧
    30*(k:ℝ) ≤ tau n k*n := by
  have hn : 4 ≤ n := by nlinarith
  have hk : (1:ℝ) ≤ k := by exact_mod_cast pos
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have lk : (0:ℝ) < k := by linarith
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < n)).mpr
    (by linarith [Real.exp_one_lt_three])
  have val : 100*tau n k = min 1 (Real.log n / k) := by unfold tau; ring
  have largeR : 10^6*(k:ℝ)^2 ≤ n := by exact_mod_cast large
  refine ⟨?_,by rw [val]; exact min_le_left ..,?_,?_⟩
  · have h : 0 < Real.log n := by linarith
    unfold tau
    positivity
  · rw [val,← le_div_iff₀ lk]; exact min_le_right ..
  have h : 1 ≤ 100*tau n k*k := by
    rw [val]
    apply (div_le_iff₀ lk).mp
    exact le_min (by rw [div_le_iff₀ lk,one_mul]; exact hk)
      (div_le_div_of_nonneg_right hlog lk.le)
  have ht : 0 ≤ tau n k := by by_contra! neg; nlinarith
  have a := mul_le_mul_of_nonneg_left largeR ht
  have b := mul_le_mul_of_nonneg_right h lk.le
  linarith

def scale (n k : ℕ) : ℝ := tau n k * n / 10^5

/-- Part G, Section 2. The fixed entries are independent, at most one
per row in each column, and use no occurrence twice. Each proper flat
containing any fixed column misses at least 90000 a n free occurrences. -/
theorem frozenColumns (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n) :
    ∃ P : Fin n → Finset E, (∀ j, P j ⊆ univ.biUnion B) ∧ (∀ j, M.Indep (P j)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ j i, (P j ∩ B i).card ≤ 1) ∧ (∀ j, (P j).card ≤ 3*k) ∧
      (∀ i, 98*n ≤ 100*(B i \ univ.biUnion P).card) ∧
      ∀ j H, M.closure H = H → (↑(P j) : Set E) ⊆ H → ¬ M.E ⊆ H →
        tau n k * n * n < ((misses (univ.biUnion B) H).card : ℝ) ∧
        90000 * scale n k * n ≤ ((misses (univ.biUnion B \ univ.biUnion P) H).card : ℝ) := by
  obtain ⟨ht,tiny,slow,room⟩ := threshold pos large
  have d : Data M B k (tau n k) := ⟨rk,rows,sep,loss,pos,large,ht,tiny,slow⟩
  obtain ⟨P,p,hit⟩ := d.freeze
  refine ⟨P,p.sub,p.ind,p.sep,p.single,p.cap,?_,?_⟩
  · intro i
    have h := card_sdiff_add_card_inter (B i) (univ.biUnion P)
    rw [inter_comm,d.size] at h
    have := p.light i
    have := d.width
    omega
  intro j H closed inside proper
  have total := hit j H closed inside proper
  rw [d.total,Nat.cast_mul,← mul_assoc] at total
  refine ⟨total,?_⟩
  have sub : misses (univ.biUnion B) H ⊆
      misses (univ.biUnion B \ univ.biUnion P) H ∪ univ.biUnion P := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    by_cases e : x ∈ univ.biUnion P
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,e⟩,b⟩)
  have le : ((misses (univ.biUnion B) H).card : ℝ) ≤
      (misses (univ.biUnion B \ univ.biUnion P) H).card + 3*(k:ℝ)*n := by
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le ..).trans (Nat.add_le_add_left p.count _))
  unfold scale
  linarith [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n)]

end RotaHighGirth.Growing.Loss
