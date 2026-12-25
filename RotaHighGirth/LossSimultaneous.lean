module
public import RotaHighGirth.LossUniform

/-! Simultaneous clearance under row permutations. Each test is indexed
by a column and a distinguished row. The same row permutations are
used throughout, with no independence assumption between tests. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {m s : ℕ} {a : ℝ} {D : Fin n → Finset E}

structure Params (M : Matroid E) (D : Fin n → Finset E) (m k s : ℕ) (a : ℝ) : Prop where
  rank : M.eRank = n
  large : 100 ≤ n
  pos : 0 < m
  width : m ≤ n
  scale : 1 ≤ a
  small : 10000*a ≤ n
  cost : 500*((k:ℝ)+s) ≤ a
  size : ∀ i, m ≤ 2*(D i).card ∧ (D i).card ≤ m
  sep : ∀ i j, i ≠ j → Disjoint (D i) (D j)

structure Test (M : Matroid E) (D : Fin n → Finset E) (m k : ℕ) (a : ℝ) where
  U : Finset E
  G : Set E
  L : List (Fin n)
  b : Fin n → E
  big : 98*n ≤ 100*U.card
  len : 99*n ≤ 100*L.length
  nodup : L.Nodup
  init : ∀ i ∈ L, b i ∈ D i
  dis : Disjoint U (combined (L.map D))
  loss : ∀ A ⊆ U ∪ combined (L.map D), A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A
  supply : ∀ K, M.closure K = K → G ⊆ K → ¬ M.E ⊆ K →
      9000*a*m ≤ ((misses (combined (L.map D)) K).card : ℝ)

def Test.Clear (T : Test M D m k a) (s : ℕ) (σ : Actions D) :=
  ∀ K : Set E, M.closure K = K → T.G ⊆ K → ¬ M.E ⊆ K →
    errors K (T.L.map (permute D T.b σ)) ≤ s → 4*a ≤ ((misses T.U K).card:ℝ)

omit [DecidableEq E] in
theorem volumePos {Ds : List (Finset E)} (h : ∀ A ∈ Ds, A.Nonempty) : 0 < volume Ds := by
  induction Ds with
  | nil => exact zero_lt_one
  | cons D Ds ih =>
    exact mul_pos (by exact_mod_cast card_pos.mpr (h D (by simp)) : (0:ℝ) < D.card)
      (ih (fun A ha => h A (List.mem_cons_of_mem _ ha)))

theorem Test.rare (h : Params M D m k s a) (T : Test M D m k a) :
    (∑ σ : Actions D, if T.Clear s σ then (0:ℝ) else 1) ≤
      Fintype.card (Actions D) * ((n:ℝ)^2 * exp (-900*a)) := by
  let Ds := T.L.map D
  let f := fun ys => if Failure M T.G T.U Ds s a ys then (1:ℝ) else 0
  have sz (A) (ha : A ∈ Ds) : m ≤ 2*A.card ∧ A.card ≤ m := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact h.size i
  have vol : 0 < volume Ds :=
    volumePos (fun A ha => card_pos.mp (by have := (sz A ha).1; have := h.pos; omega))
  have nd : Ds.Pairwise Disjoint :=
    List.pairwise_map.mpr (T.nodup.imp (fun {i j} ne => h.sep i j ne))
  have length : Ds.length ≤ n := by
    rw [show Ds = T.L.map D from rfl,List.length_map]
    simpa using T.nodup.length_le_card
  have upper := clearance h.rank T.loss h.large h.pos h.width h.scale h.small h.cost
    (by simpa [Ds] using T.len) length T.big T.dis nd sz T.G T.supply
  have u := uniformPerm D T.L T.b T.init
  have cmp (σ : Actions D) : (if T.Clear s σ then (0:ℝ) else 1) ≤
      f (T.L.map (permute D T.b σ)) := by
    split
    · unfold f; split <;> norm_num
    next bad =>
      unfold Test.Clear at bad
      push Not at bad
      obtain ⟨K,cl,g,pr,err,low⟩ := bad
      have valid : List.Forall₂ (fun e A => e ∈ A)
          (T.L.map (permute D T.b σ)) Ds := by
        suffices aux : ∀ L : List (Fin n), (∀ i ∈ L, permute D T.b σ i ∈ D i) →
            List.Forall₂ (fun e A => e ∈ A) (L.map (permute D T.b σ)) (L.map D) from
          aux T.L (u.1 σ)
        intro L
        induction L with
        | nil => exact fun _ => .nil
        | cons i L ih =>
          intro r
          exact .cons (r i (by simp)) (ih (fun j hj => r j (List.mem_cons_of_mem _ hj)))
      have fl : Failure M T.G T.U Ds s a (T.L.map (permute D T.b σ)) :=
        ⟨valid,K,cl,g,pr,err,low.le⟩
      simp [f,fl]
  apply le_of_mul_le_mul_right _ vol
  apply (mul_le_mul_of_nonneg_right (sum_le_sum (fun σ _ => cmp σ)) vol.le).trans
  rw [show Ds = T.L.map D from rfl,sumMarginal _ _ u T.nodup f]
  apply (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (Fintype.card (Actions D)))).trans
  exact le_of_eq (by ring)

theorem simultaneous {J : Type*} [Fintype J] (h : Params M D m k s a)
    (tests : J → Test M D m k a)
    (rare : (Fintype.card J:ℝ) * ((n:ℝ)^2 * exp (-900*a)) < 1) :
    ∃ σ : Actions D, ∀ j, (tests j).Clear s σ := by
  by_contra! bad
  let c (σ : Actions D) (j : J) := if (tests j).Clear s σ then (0:ℝ) else 1
  have lower (σ : Actions D) : 1 ≤ ∑ j, c σ j := by
    obtain ⟨j,hj⟩ := bad σ
    have nn (i : J) (_ : i ∈ (univ : Finset J)) : 0 ≤ c σ i := by unfold c; split <;> norm_num
    exact (by simp [c,hj] : 1 ≤ c σ j).trans (single_le_sum nn (mem_univ _))
  have p : (0:ℝ) < Fintype.card (Actions D) := by exact_mod_cast Fintype.card_pos
  have contradiction : (Fintype.card (Actions D):ℝ) < Fintype.card (Actions D) := by
    calc
      _ = ∑ _σ : Actions D, (1:ℝ) := by simp
      _ ≤ ∑ σ, ∑ j, c σ j := sum_le_sum fun σ _ => lower σ
      _ = ∑ j, ∑ σ, c σ j := sum_comm
      _ ≤ ∑ _j : J, Fintype.card (Actions D)*((n:ℝ)^2*exp (-900*a)) :=
        sum_le_sum fun j _ => (tests j).rare h
      _ = Fintype.card (Actions D) * (Fintype.card J * ((n:ℝ)^2*exp (-900*a))) := by
        rw [sum_const,card_univ,nsmul_eq_mul]; ring
      _ < _ := mul_lt_of_lt_one_right p rare
  exact lt_irrefl _ contradiction

end RotaHighGirth.Growing.Loss
