module

public import RotaHighGirth.GrowingRecolour
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Grouping columns before assigning high-demand labels

Use the integer potential corresponding to the conditional union bound.
A witness consists of a set of columns and a single group. An undecided
column contributes a factor two. A decided one contributes G if it agrees
with the witness and zero otherwise. Since at least half the groups remain
available at any step, the sum of the witness weights need never increase.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset

variable {C E : Type*} [DecidableEq C] {G U k n M p : ℕ}

private def factor (A : Finset C) (g : C → Fin G) (a : Fin G) (j : C) : ℕ :=
  if j ∈ A then if a = g j then G else 0 else 2

private def weight (A : Finset C) (g : C → Fin G) (z : Finset C × Fin G) : ℕ :=
  ∏ j ∈ z.1, factor A g z.2 j

private theorem weight_step {A : Finset C} {j : C} (hj : j ∉ A) (g : C → Fin G)
    (z : Finset C × Fin G) (W : Finset (Fin G)) (many : G ≤ 2 * W.card) :
    ∑ a ∈ W, weight (insert j A) (Function.update g j a) z ≤
      ∑ _a ∈ W, weight A g z := by
  have old (a : Fin G) (l : C) (h : l ≠ j) :
      factor (insert j A) (Function.update g j a) z.2 l = factor A g z.2 l := by
    simp [factor,h]
  by_cases mem : j ∈ z.1
  · let P := ∏ l ∈ z.1.erase j, factor A g z.2 l
    have oldval : weight A g z = P * 2 := by
      unfold weight
      rw [← prod_erase_mul _ _ mem, show factor A g z.2 j = 2 by simp [factor,hj]]
    have newval (a : Fin G) :
        weight (insert j A) (Function.update g j a) z = if z.2 = a then P * G else 0 := by
      unfold weight
      rw [← prod_erase_mul _ _ mem]
      have same : (∏ l ∈ z.1.erase j, factor (insert j A) (Function.update g j a) z.2 l) = P :=
        prod_congr rfl (fun l hl => old a l (mem_erase.mp hl).1)
      rw [same]
      simp [factor,mul_ite]
    simp only [newval,oldval,sum_const,smul_eq_mul]
    rw [sum_ite_eq]
    split
    · exact (Nat.mul_le_mul_left P many).trans_eq (by ac_rfl)
    · exact Nat.zero_le _
  apply sum_le_sum
  intro a _
  exact le_of_eq (prod_congr rfl (fun l hl => old a l (by rintro rfl; contradiction)))

private theorem goodGroup {A : Finset C} {j : C} (L : C → Finset (Fin n))
    (g : C → Fin G) (T : Finset (Finset C × Fin G)) (hj : j ∉ A)
    (width : A.card < n) (col : (L j).card ≤ k)
    (row : ∀ i, (A.filter fun l => i ∈ L l).card ≤ k)
    (pos : 0 < G) (space : 4 * n ≤ G * U) (conflict : 4 * k ^ 2 ≤ G) :
    ∃ a : Fin G, (A.filter fun l => g l = a).card < U ∧
      (∀ l ∈ A, g l = a → ∀ i ∈ L j, i ∉ L l) ∧
      ∑ z ∈ T, weight (insert j A) (Function.update g j a) z ≤ ∑ z ∈ T, weight A g z := by
  let F := univ.filter fun a => U ≤ (A.filter fun l => g l = a).card
  have full : F.card * U ≤ A.card := by
    calc
      _ = ∑ _a ∈ F, U := by simp
      _ ≤ ∑ a ∈ F, (A.filter fun l => g l = a).card :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2
      _ = ∑ l ∈ A, (F.filter fun a => g l = a).card := countEdges F A (fun a l => g l = a)
      _ ≤ ∑ _l ∈ A, 1 := by
        apply sum_le_sum
        intro l _
        exact card_le_one.mpr fun _ h _ h' => (mem_filter.mp h).2.symm.trans (mem_filter.mp h').2
      _ = _ := by simp
  have fsmall : 4 * F.card ≤ G := by
    have upos : 0 < U := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at space; omega)
    apply Nat.le_of_mul_le_mul_right _ upos
    rw [mul_assoc]
    omega
  let N := (L j).biUnion fun i => A.filter fun l => i ∈ L l
  have nsmall : (N.image g).card ≤ k ^ 2 := by
    calc
      _ ≤ N.card := card_image_le
      _ ≤ ∑ i ∈ L j, (A.filter fun l => i ∈ L l).card := card_biUnion_le
      _ ≤ ∑ _i ∈ L j, k := sum_le_sum fun i _ => row i
      _ = (L j).card * k := by simp
      _ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ col
  let W := univ \ (F ∪ N.image g)
  have many : G ≤ 2 * W.card := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_union_le F (N.image g)
    omega
  have aggregate : ∑ a ∈ W, ∑ z ∈ T, weight (insert j A) (Function.update g j a) z ≤
      ∑ _a ∈ W, ∑ z ∈ T, weight A g z := by
    rw [sum_comm, sum_comm (s := W) (t := T)]
    exact sum_le_sum fun z _ => weight_step hj g z W many
  obtain ⟨a,ha,low⟩ := exists_le_of_sum_le (card_pos.mp (show 0 < W.card by omega)) aggregate
  have good := (mem_sdiff.mp ha).2
  refine ⟨a,?_,?_,low⟩
  · by_contra! fail
    exact good (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fail⟩))
  intro l hl eq i hi hi'
  exact good (mem_union_right _ (mem_image.mpr
    ⟨l,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,hi'⟩⟩,eq⟩))

private theorem assignGroups (D : Finset C) (L : C → Finset (Fin n))
    (T : Finset (Finset C × Fin G)) (size : ∀ z ∈ T, z.1.card = p)
    (width : D.card ≤ n) (col : ∀ j ∈ D, (L j).card ≤ k)
    (row : ∀ i, (D.filter fun j => i ∈ L j).card ≤ k)
    (pos : 0 < G) (space : 4 * n ≤ G * U) (conflict : 4 * k ^ 2 ≤ G) :
    ∃ g : C → Fin G, (∀ a, (D.filter fun j => g j = a).card ≤ U) ∧
      (∀ j ∈ D, ∀ l ∈ D, g j = g l → ∀ i ∈ L j, i ∈ L l → j = l) ∧
      ∑ z ∈ T, weight D g z ≤ T.card * 2 ^ p := by
  induction D using Finset.induction_on with
  | empty =>
    let g : C → Fin G := fun _ => ⟨0,pos⟩
    refine ⟨g,by simp,by simp,?_⟩
    calc
      _ = ∑ _z ∈ T, 2 ^ p := by
        apply sum_congr rfl
        intro z hz
        simp [weight,factor,size z hz]
      _ ≤ T.card * 2 ^ p := by simp
  | @insert j A fresh ih =>
    rw [card_insert_of_notMem fresh] at width
    have rows (i : Fin n) : (A.filter fun l => i ∈ L l).card ≤ k :=
      (card_le_card (filter_subset_filter _ (subset_insert j A))).trans (row i)
    obtain ⟨g,bound,separate,cost⟩ := ih (by omega) (fun l hl => col l (mem_insert_of_mem hl)) rows
    obtain ⟨a,room,avoid,le⟩ := goodGroup L g T fresh width (col j (mem_insert_self ..))
      rows pos space conflict
    let f := Function.update g j a
    have old (l : C) (hl : l ∈ A) : f l = g l :=
      Function.update_of_ne (show l ≠ j by rintro rfl; contradiction) _ _
    have newval : f j = a := Function.update_self ..
    refine ⟨f,?_,?_,le.trans cost⟩
    · intro b
      have oldset : (A.filter fun l => f l = b) = (A.filter fun l => g l = b) :=
        filter_congr fun l hl => by rw [old _ hl]
      rw [filter_insert,oldset,newval]
      split
      · rename_i eq
        subst b
        rw [card_insert_of_notMem (show j ∉ A.filter (fun l => g l = a) from
          fun h => fresh (mem_filter.mp h).1)]
        exact room
      exact bound _
    intro l hl r hr eq i hi hi'
    rcases mem_insert.mp hl with rfl|hla
    · rcases mem_insert.mp hr with rfl|hra
      · rfl
      rw [newval,old _ hra] at eq
      exact (avoid _ hra eq.symm i hi hi').elim
    rcases mem_insert.mp hr with rfl|hra
    · rw [old _ hla,newval] at eq
      exact (avoid _ hla eq i hi' hi).elim
    rw [old _ hla,old _ hra] at eq
    exact separate _ hla _ hra eq i hi hi'

/-- Group columns while preventing a common marked row in two columns of
one group and keeping the number of requests per label per group below p.
All numerical hypotheses use natural numbers. -/
theorem chooseGroupsBelow [DecidableEq E] (D : Finset C) (L : C → Finset (Fin n))
    (O : C → Fin n → E) (width : D.card ≤ n) (col : ∀ j ∈ D, (L j).card ≤ k)
    (row : ∀ i, (D.filter fun j => i ∈ L j).card ≤ k)
    (marks : ∀ e, (requests D L O e).card ≤ M)
    (pos : 0 < G) (space : 4 * n ≤ G * U) (conflict : 4 * k ^ 2 ≤ G)
    (cutoff : 0 < p) (risk : n ^ 2 * G * (2 * M) ^ p < G ^ p) :
    ∃ g : C → Fin G, (∀ j ∈ D, (block D g j).card ≤ U) ∧
      (∀ j ∈ D, ∀ l ∈ D, g j = g l → ∀ i ∈ L j, i ∈ L l → j = l) ∧
      ∀ e, ∀ j ∈ D, (requests D L O e ∩ block D g j).card < p := by
  let V := D.biUnion fun j => (L j).image (O j)
  have vsize : V.card ≤ n ^ 2 := by
    calc
      _ ≤ ∑ j ∈ D, ((L j).image (O j)).card := card_biUnion_le
      _ ≤ ∑ _j ∈ D, n := sum_le_sum fun j _ =>
        card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
      _ = D.card * n := by simp
      _ ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ width
  let P := V.biUnion fun e => (requests D L O e).powersetCard p
  have psize : P.card ≤ n ^ 2 * M ^ p := by
    calc
      _ ≤ ∑ e ∈ V, ((requests D L O e).powersetCard p).card := card_biUnion_le
      _ ≤ ∑ _e ∈ V, M ^ p := by
        apply sum_le_sum
        intro e _
        rw [card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (marks e) p)
      _ = V.card * M ^ p := by simp
      _ ≤ n ^ 2 * M ^ p := Nat.mul_le_mul_right _ vsize
  let T := P ×ˢ (univ : Finset (Fin G))
  have size (z : Finset C × Fin G) (hz : z ∈ T) : z.1.card = p := by
    obtain ⟨e,_,he⟩ := mem_biUnion.mp (mem_product.mp hz).1
    exact (mem_powersetCard.mp he).2
  have small : T.card * 2 ^ p < G ^ p := by
    unfold T
    rw [card_product,card_univ,Fintype.card_fin]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right G psize)) ?_
    rw [mul_pow] at risk
    exact lt_of_eq_of_lt (by ac_rfl) risk
  obtain ⟨g,cap,sep,cost⟩ := assignGroups D L T size width col row pos space conflict
  refine ⟨g,fun j _ => cap (g j),sep,?_⟩
  intro e j _
  by_contra! bad
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq bad
  obtain ⟨l,hl⟩ := card_pos.mp (cutoff.trans_eq card.symm)
  have hv : e ∈ V := by
    obtain ⟨mem,atLabel⟩ := mem_filter.mp (mem_inter.mp (sub hl)).1
    exact mem_biUnion.mpr ⟨l,mem,atLabel⟩
  have listed : (A,g j) ∈ T := mem_product.mpr
    ⟨mem_biUnion.mpr ⟨e,hv,mem_powersetCard.mpr
      ⟨fun _ h => (mem_inter.mp (sub h)).1,card⟩⟩,mem_univ _⟩
  have hit : weight D g (A,g j) = G ^ p := by
    calc
      _ = ∏ _l ∈ A, G := by
        apply prod_congr rfl
        intro y hy
        obtain ⟨mem,eq⟩ := mem_filter.mp (mem_inter.mp (sub hy)).2
        simp [factor,mem,eq]
      _ = G ^ p := by rw [prod_const,card]
  have low := single_le_sum (f := weight D g) (fun _ _ => Nat.zero_le _) listed
  exact small.not_ge (hit.symm.trans_le (low.trans cost))

/-- The grouping lemma with the 96-entry cutoff in the large-spread proof. -/
theorem chooseGroups [DecidableEq E] (D : Finset C) (L : C → Finset (Fin n))
    (O : C → Fin n → E) (width : D.card ≤ n) (col : ∀ j ∈ D, (L j).card ≤ k)
    (row : ∀ i, (D.filter fun j => i ∈ L j).card ≤ k)
    (marks : ∀ e, (requests D L O e).card ≤ M)
    (pos : 0 < G) (space : 4 * n ≤ G * U) (conflict : 4 * k ^ 2 ≤ G)
    (risk : n ^ 2 * G * (2 * M) ^ 96 < G ^ 96) :
    ∃ g : C → Fin G, (∀ j ∈ D, (block D g j).card ≤ U) ∧
      (∀ j ∈ D, ∀ l ∈ D, g j = g l → ∀ i ∈ L j, i ∈ L l → j = l) ∧
      ∀ e, ∀ j ∈ D, (requests D L O e ∩ block D g j).card ≤ 96 := by
  obtain ⟨g,cap,sep,limit⟩ := chooseGroupsBelow D L O width col row marks pos space conflict
    (by decide : 0 < 96) risk
  exact ⟨g,cap,sep,fun e j hj => (limit e j hj).le⟩

end RotaHighGirth.Growing.Request
