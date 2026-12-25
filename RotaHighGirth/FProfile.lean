module
public import RotaHighGirth.FRecovery

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n m t N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}


/-- Passing to a permutation of the rows does not change the grid problem. -/
theorem undoRows (e : Equiv.Perm (Fin n)) (full : Full M (B ∘ e)) : Full M B := by
  obtain ⟨G,h,base⟩ := full
  refine ⟨fun j i => G j (e.symm i),⟨fun j => (h.injective j).comp e.symm.injective,?_⟩,?_⟩
  · intro i
    simpa using h.rows (e.symm i)
  intro j
  have eq : univ.image (fun i => G j (e.symm i)) = cols G j := by
    ext x
    simp only [cols,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,fun ⟨i,hi⟩ => ⟨e i,by simpa using hi⟩⟩
  unfold cols
  rw [eq]
  exact base j

theorem freqPerm (e : Equiv.Perm (Fin n)) (x : E) : freq (B ∘ e) x = freq B x := by
  unfold freq
  apply card_bij (fun i _ => e i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ eq => e.injective eq
  · intro j hj
    exact ⟨e.symm j,by simpa using hj,e.apply_symm_apply j⟩

/-- Move all rows satisfying p to the front. -/
theorem regularFirst (p : Fin n → Prop) [DecidablePred p] :
    ∃ m t : ℕ, m+t=n ∧ t=(univ.filter fun i => ¬ p i).card ∧
      ∃ e : Equiv.Perm (Fin n), ∀ i, p (e i) ↔ i.val < m := by
  let m := Fintype.card {i // p i}
  let t := Fintype.card {i // ¬p i}
  have dim : m+t=n := by
    simpa [m,t,Fintype.card_subtype] using
      (card_filter_add_card_filter_not (s := univ) p)
  let f := (Equiv.sumCongr (Fintype.equivFin {i // p i}).symm
    (Fintype.equivFin {i // ¬p i}).symm).trans (Equiv.sumCompl p)
  let g : Fin (m+t) ≃ Fin n := finSumFinEquiv.symm.trans f
  let e := (finCongr dim.symm).trans g
  refine ⟨m,t,dim,Fintype.card_subtype _,e,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := (finCongr dim).surjective i
  have cast : e (finCongr dim j) = g j := by simp [e]
  rw [cast]
  change p (g j) ↔ j.val < m
  refine Fin.addCases (m := m) (n := t) ?_ ?_ j
  · intro a
    have h : p (f (.inl a)) := ((Fintype.equivFin {i // p i}).symm a).property
    have eq : g (Fin.castAdd t a) = f (.inl a) := by
      exact congrArg f (finSumFinEquiv.symm_apply_apply (Sum.inl a : Fin m ⊕ Fin t))
    rw [eq]
    exact iff_of_true h a.isLt
  intro b
  have h : ¬p (f (.inr b)) := ((Fintype.equivFin {i // ¬p i}).symm b).property
  have eq : g (Fin.natAdd m b) = f (.inr b) := by
    exact congrArg f (finSumFinEquiv.symm_apply_apply (Sum.inr b : Fin m ⊕ Fin t))
  rw [eq]
  exact iff_of_false h (by simp)

theorem missingHeavy (sizes : ∀ i, (B i).card = n) (U : Finset E) (size : U.card = n) :
    n*(U \ U.filter (fun x => n-n/1000 ≤ freq B x)).card ≤
      1000*(∑ i, (B i \ U).card) := by
  let D := U \ U.filter (fun x => n-n/1000 ≤ freq B x)
  have missing (x : E) (hx : x ∈ D) : n ≤ 1000*(n - freq B x) := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    have : ¬n-n/1000 ≤ freq B x := fun h => out (mem_filter.mpr ⟨mem,h⟩)
    omega
  have le := sum_le_sum missing
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm,← mul_sum] at le
  apply le.trans
  apply Nat.mul_le_mul_left
  apply (sum_le_sum_of_subset (s := D) (t := U) (f := fun x => n-freq B x) sdiff_subset).trans
  have h (x : E) (_ : x ∈ U) : n - freq B x + freq B x = n := by
    apply Nat.sub_add_cancel
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have a := sum_congr (s₁ := U) rfl h
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,size] at a
  have add (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      (B i \ U).card + (U ∩ B i).card = n := by
    rw [inter_comm,card_sdiff_add_card_inter,sizes]
  have b := sum_congr (s₁ := univ) rfl add
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,sumFrequency] at b
  omega

variable [Fintype E]

/-- In the concentrated regime only a tiny fraction of rows have too
many nonheavy entries. The threshold accounts for all frequent labels,
including those omitted by the reference set. -/
theorem exceptionalCount (pos : 0 < n) (sizes : ∀ i, (B i).card = n)
    (U : Finset E) (size : U.card = n)
    (cost : 10^25 * (∑ i, (B i \ U).card) ≤ n^2) :
    let H := univ.filter fun x => n-n/1000 ≤ freq B x
    10^10 * (univ.filter (fun i => ¬ (B i \ H).card ≤ n/10^6)).card ≤ n := by
  let H := univ.filter fun x => n-n/1000 ≤ freq B x
  let T := univ.filter (fun i => ¬ (B i \ H).card ≤ n/10^6)
  have gap : n * (U \ H).card ≤ 1000 * ∑ i, (B i \ U).card := by
    have e : U \ H = U \ U.filter (fun x => n-n/1000 ≤ freq B x) := by
      ext x
      simp [H]
      tauto
    rw [e]
    exact missingHeavy sizes U size
  have row (i) (_ : i ∈ (univ : Finset (Fin n))) :
      (B i \ H).card ≤ (B i \ U).card + (U \ H).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,out⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem,h⟩)
  have total := sum_le_sum row
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  have big (i) (hi : i ∈ T) : n ≤ 10^6 * (B i \ H).card := by
    have := (mem_filter.mp hi).2
    omega
  have budget := sum_le_sum big
  rw [sum_const,smul_eq_mul,← mul_sum] at budget
  have le : (∑ i ∈ T, (B i \ H).card) ≤ ∑ i, (B i \ H).card :=
    sum_le_sum_of_subset (subset_univ _)
  change 10^10 * T.card ≤ n
  apply le_of_mul_le_mul_right _ pos
  rw [mul_assoc]
  rw [sq] at cost
  omega

omit [Fintype E] in
theorem splitFreq {A : Fin m → Finset E} {D : Fin t → Finset E}
    (dim : m+t=n) (x : E) :
    freq (fun i => Fin.append A D (Fin.cast dim.symm i)) x = freq A x + freq D x := by
  subst n
  simp only [Fin.cast_refl, id_eq, freq, card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

end RotaHighGirth.Growing
