module
public import RotaHighGirth.LossGrid

/-! Clearance after a bounded number of changes in a column. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

variable {O D : Fin n → Fin n → E} {a : ℝ} {i : Fin n}

variable {K : Set E} {c : ℕ}

theorem countMiss (g : Fin n → E) (l : List (Fin n)) (nd : l.Nodup)
    (inj : Set.InjOn g ↑l.toFinset) :
    errors K (l.map g) = (misses (l.toFinset.image g) K).card := by
  induction l with
  | nil => simp [errors,misses]
  | cons y l ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    have sub : l.toFinset ⊆ (y::l).toFinset := by simp
    have outside : g y ∉ l.toFinset.image g := by
      intro hy
      obtain ⟨x,hx,e⟩ := mem_image.mp hy
      have eq := inj (sub hx) (by simp) e
      exact no (eq ▸ List.mem_toFinset.mp hx)
    rw [List.map_cons,errors,ih rest (inj.mono (coe_subset.mpr sub)),List.toFinset_cons,image_insert]
    by_cases v : g y ∈ K <;> simp [misses,filter_insert,v,outside]

def control (M : Matroid E) (B P C : Fin n → Finset E) (b : ℕ) (j : Fin n) (c : ℕ) :=
  ∀ K, M.closure K = K → (↑(P j) : Set E) ⊆ K → ¬ M.E ⊆ K →
    (misses (C j) K).card + c ≤ b → ∀ i, 4000*b ≤ (misses (available B P i) K).card

theorem startControl (f : Filled B P O) (r : Owner B row)
    (nonneg : 0 ≤ a) (j : Fin n) (clear : ∀ i K, M.closure K = K →
      (↑(P j) : Set E) ⊆ K → ¬ M.E ⊆ K →
      errors K ((others B P j i).map (O j)) ≤ block a →
      4*a ≤ ((misses (available B P i) K).card : ℝ)) :
    control M B P (whole B P O) (block a) j 0 := by
  intro K cl fixed proper low i
  have sub : (others B P j i).toFinset ⊆ vacant B P j := by
    simpa [others] using erase_subset i (vacant B P j)
  have le : errors K ((others B P j i).map (O j)) ≤ block a := by
    rw [countMiss _ (others B P j i) (Finset.nodup_toList _) ((f.inj r j).mono (coe_subset.mpr sub))]
    exact (card_le_card (filter_subset_filter _
      ((image_subset_image sub).trans (show freeCells B P O j ⊆ whole B P O j from subset_union_right)))).trans low
  have big := clear i K cl fixed proper le
  have cost : (4000:ℝ)*block a ≤ 4*a := by
    unfold block
    linarith [Nat.floor_le (by positivity : 0 ≤ a/1000)]
  exact_mod_cast cost.trans big

theorem control.transfer (old : control M B P C b j c)
    (small : (C j \ Y j).card ≤ L) :
    control M B P Y b j (c+L) := by
  intro K cl sub proper err
  apply old K cl sub proper
  have inc : misses (C j) K ⊆ misses (Y j) K ∪ (C j \ Y j) := by
    intro z hz
    by_cases inY : z ∈ Y j
    · exact mem_union_left _ (mem_filter.mpr ⟨inY,(mem_filter.mp hz).2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hz).1,inY⟩)
  have le := (card_le_card inc).trans (card_union_le ..)
  omega

omit [DecidableEq E] in
theorem properClosure (rk : M.eRank = n) (T : Finset E) (low : rank M T < n) :
    ¬ M.E ⊆ M.closure T := by
  intro sub
  have le := M.eRk_mono sub
  rw [M.eRk_closure_eq,← rankCast] at le
  rw [eRk_ground] at le
  rw [rk,ENat.natCast_le_natCast] at le
  omega


theorem control.escape (h : Arena M U k (available B P) C F row)
    (old : control M B P C b j c) (ok : c ≤ b) (low : rank M (C j) < n)
    (fix : P j ⊆ C j) : ∀ i, 4000*b ≤ (misses (available B P i) (M.closure (C j))).card := by
  have sub := M.subset_closure (C j) ((coe_subset.mpr (h.sub j)).trans h.law.ground)
  apply old _ (M.closure_closure _) ((coe_subset.mpr fix).trans sub)
    (properClosure h.law.rk _ low)
  have eq : misses (C j) (M.closure (C j)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (mem_filter.mp hx).2 (sub (mem_filter.mp hx).1)
  simpa [eq]

theorem ready (h : Arena M U k (available B P) C F row)
    (fixed : ∀ j, C j \ F j = P j) (counts : Fin n → ℕ)
    (old : ∀ j, control M B P C b j (counts j)) (ok : ∀ j, counts j < b) :
    Fresh M (available B P) C F b := by
  intro j y yf _
  have yc := h.free j yf
  have le : rank M ((C j).erase y) < n :=
    (rank_le _ _).trans_lt ((card_erase_lt_of_mem yc).trans_eq (h.size j))
  have sub := M.subset_closure ((C j).erase y)
    ((coe_subset.mpr ((erase_subset y _).trans (h.sub j))).trans h.law.ground)
  have inc : P j ⊆ (C j).erase y := by
    rw [← fixed j]
    intro z hz
    exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hz).2 (eq.symm ▸ yf),(mem_sdiff.mp hz).1⟩
  apply old j _ (M.closure_closure _) ((coe_subset.mpr inc).trans sub)
    (properClosure h.law.rk _ le)
  have ub : misses (C j) (M.closure ((C j).erase y)) ⊆ {y} := by
    intro z hz
    obtain ⟨mem,out⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (by_contra (fun ne => out (sub (mem_erase.mpr ⟨ne,mem⟩))))
  exact (Nat.add_le_add_right ((card_le_card ub).trans_eq (card_singleton y)) _).trans
    (by have := ok j; omega)

end RotaHighGirth.Growing.Loss
