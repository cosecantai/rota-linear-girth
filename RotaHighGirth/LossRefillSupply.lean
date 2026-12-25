module
public import RotaHighGirth.LossRestricted

/-! Unreshuffled columns preserve enough of their initial joint supply for all tests after local changes. -/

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
variable {Q V : Finset (Fin n)} {K : Set E}

theorem Filled.injectCells (f : Filled B P D) (r : Owner B row) (V : Finset (Fin n)) :
    Set.InjOn (fun p : Fin n × Fin n => D p.2 p.1) ↑(cells B P V) := by
  rintro ⟨i,j⟩ hj ⟨l,u⟩ hu eq
  have v := (mem_filter.mp (mem_inter.mp ((memCells _).mp hj)).2).2
  have w := (mem_filter.mp (mem_inter.mp ((memCells _).mp hu)).2).2
  change D j i = D u l at eq
  have il := (f.index r v).symm.trans ((congrArg row eq).trans (f.index r w))
  subst l
  have ju := (f i).1 (mem_inter.mp ((memCells _).mp hj)).2
    (mem_inter.mp ((memCells _).mp hu)).2 eq
  exact Prod.ext rfl ju

theorem jointSupply (r : Owner B row)
    (initial : Filled B P D) (supply : Abundant M B P D a b) (f : Filled B P O)
    (sub : V ⊆ Q) (size : V.card = 4*b)
    (many : ∀ i, 3*b ≤ (V ∩ columns B P i).card)
    (changes : ∀ j ∈ V, (whole B P D j \ whole B P O j).card ≤ b)
    (j) (cl : M.closure K = K) (inc : (↑(P j):Set E) ⊆ K) (pr : ¬ M.E ⊆ K) :
    100000*a*b ≤ ((misses (univ.biUnion (restricted B P O Q)) K).card:ℝ) + 4*b*(b:ℝ) := by
  let T := (cells B P V).filter fun p => D p.2 p.1 ∉ K
  let H (j) := whole B P D j \ whole B P O j
  have cap : (V.biUnion H).card ≤ 4*b*b := by
    have le := sum_le_sum changes
    rw [sum_const,smul_eq_mul,size] at le
    exact card_biUnion_le.trans le
  have cover : T.image (fun p => D p.2 p.1) ⊆
      misses (univ.biUnion (restricted B P O Q)) K ∪ V.biUnion H := by
    intro x hx
    obtain ⟨⟨i,l⟩,mem,rfl⟩ := mem_image.mp hx
    obtain ⟨cell,out⟩ := mem_filter.mp mem
    obtain ⟨lv,col⟩ := mem_inter.mp ((memCells _).mp cell)
    have old : D l i ∈ freeCells B P D l := mem_image_of_mem _ (mem_filter.mp col).2
    by_cases now : D l i ∈ whole B P O l
    · have free := (mem_union.mp now).resolve_left (disjoint_right.mp (initial.outside l l) old)
      obtain ⟨u,hu,eq⟩ := mem_image.mp free
      have ok := (f.memPool Q hu).mpr (sub lv)
      rw [eq] at ok
      exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,mem_univ _,ok⟩,out⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,lv,mem_sdiff.mpr ⟨mem_union_right _ old,now⟩⟩)
  have le := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left cap _))
  rw [card_image_of_injOn ((initial.injectCells r V).mono (coe_subset.mpr (filter_subset _ _)))] at le
  apply (supply V many j K cl inc pr).trans
  exact_mod_cast le

theorem refillSupply (h : Frozen M B P k a) (bounds : Bounds n k a b)
    (params : Params M (restricted B P O Q) (5*b) k b a) (j i : Fin n)
    (high : 100000*a*b ≤ ((misses (univ.biUnion (restricted B P O Q)) K).card:ℝ) + 4*b*(b:ℝ)) :
    9000*a*(5*b:ℕ) ≤ ((misses (combined ((others B P j i).map (restricted B P O Q))) K).card:ℝ) := by
  let T := (others B P j i).toFinset
  let Z := restricted B P O Q
  have exc : Tᶜ.card ≤ 3*k+1 := by
    have le := h.len bounds j i
    rw [card_compl,Fintype.card_fin,show T = (others B P j i).toFinset from rfl,
      List.toFinset_card_of_nodup (show (others B P j i).Nodup from nodup_toList _)]
    omega
  have few : (Tᶜ.biUnion Z).card ≤ (3*k+1)*(5*b) := by
    apply card_biUnion_le.trans
    have le := sum_le_sum (s:=Tᶜ) (fun i _ => (params.size i).2)
    rw [sum_const,smul_eq_mul] at le
    exact le.trans (Nat.mul_le_mul_right _ exc)
  have inc : misses (univ.biUnion Z) K ⊆ misses (T.biUnion Z) K ∪ Tᶜ.biUnion Z := by
    intro x hx
    obtain ⟨g,e⟩ := mem_filter.mp hx
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp g
    by_cases v : u ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,v,hu⟩,e⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_compl.mpr v,hu⟩)
  have le : ((misses (univ.biUnion Z) K).card:ℝ) ≤
      (misses (T.biUnion Z) K).card + (3*(k:ℝ)+1)*(5*b) := by
    exact_mod_cast (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left few _))
  rw [combinedMap]
  have cheap : (3*(k:ℝ)+1)*5 + 4*b ≤ 55000*a := by
    linarith [bounds.log,bounds.big,bounds.cost,Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) k]
  change 100000*a*b ≤ ((misses (univ.biUnion Z) K).card:ℝ) + 4*b*(b:ℝ) at high
  change _ ≤ ((misses (T.biUnion Z) K).card:ℝ)
  push_cast
  linarith [mul_le_mul_of_nonneg_right cheap (Nat.cast_nonneg b)]

end RotaHighGirth.Growing.Loss
