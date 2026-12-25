module

public import RotaHighGirth.GrowingPrivate
public import RotaHighGirth.GrowingGroups

/-!
# Extending a partial colouring by column label requests

The partial colouring can ask for any label in as many columns as there
are occurrences of the label. Only low-demand marks need a local bound
per row and column. The other marks count against a global budget.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset

variable {C E : Type*} [DecidableEq C] [DecidableEq E]
variable {n k G U M h : ℕ} {B : Fin n → Finset E} {D : Finset C}
variable {L : C → Finset (Fin n)} {O : C → Fin n → E}

omit [DecidableEq C] in
private theorem total_requests (H : Finset E) :
    ∑ e ∈ H, (requests D L O e).card ≤ ∑ j ∈ D, (L j).card := by
  calc
    _ = ∑ e ∈ H, ∑ j ∈ D, if e ∈ (L j).image (O j) then 1 else 0 := by
      simp only [sum_boole,requests,Nat.cast_id]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [sum_boole,Nat.cast_id]
      apply le_trans _ (card_image_le (s := L j) (f := O j))
      exact card_le_card (fun e he => (mem_filter.mp he).2)

/-- Extension with no extra cap on label frequencies. A mark may change
supplying row. All its label and column data are preserved. -/
theorem extend (marks : Marked B D L O)
    (width : D.card ≤ n) (near : n + G*96 ≤ D.card+h)
    (size : ∀ i, (B i).card = D.card) (col : ∀ e, freq B e ≤ D.card)
    (spread : SpreadRows B (8*h+G*96))
    (lightCol : ∀ j ∈ D,
      ((L j).filter fun i => (requests D L O (O j i)).card ≤ M).card ≤ k)
    (lightRow : ∀ i,
      (D.filter fun j => i ∈ L j ∧ (requests D L O (O j i)).card ≤ M).card ≤ k)
    (total : ∑ j ∈ D, (L j).card ≤ k*n)
    (pos : 0 < G) (space : 4*n ≤ G*U) (conflict : 4*k^2 ≤ G)
    (risk : n^2*G*(2*M)^96 < G^96)
    (room : 2*(U*(k+k*n/(M+1))) ≤ M+1)
    (load : U*(k+k*n/(M+1)) ≤ h) :
    ∃ F : C → Fin n → E, (∀ j ∈ D, Function.Injective (F j)) ∧
      (∀ i, D.image (fun j => F j i) = B i) ∧
      ∀ e, ∀ j ∈ D, j ∈ requests D L O e → ∃ i, F j i = e := by
  obtain rfl|⟨j₀,_⟩ := D.eq_empty_or_nonempty
  · exact ⟨O,by simp,fun i => by simp [card_eq_zero.mp (size i)],by simp⟩
  let : Nonempty C := ⟨j₀⟩
  let req := requests D L O
  let H := (D.biUnion fun j => (L j).image (O j)).filter fun e => M < (req e).card
  let I (j : C) := (L j).filter fun i => (req (O j i)).card ≤ M
  have high (e : E) : e ∈ H ↔ M < (req e).card := by
    refine ⟨fun m => (mem_filter.mp m).2,fun m => mem_filter.mpr ⟨?_,m⟩⟩
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le M |>.trans_lt m)
    exact mem_biUnion.mpr ⟨j,mem_filter.mp hj⟩
  have num : H.card ≤ k*n/(M+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < M+1)).mpr
    calc
      _ = ∑ _e ∈ H, (M+1) := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ e ∈ H, (req e).card := sum_le_sum fun e he => (high e).mp he
      _ ≤ _ := (total_requests H).trans total
  have ok : Marked B D I O :=
    ⟨fun j hj i hi => marks.holds j hj i (mem_filter.mp hi).1,
      fun j hj _ hi _ hl => marks.inj j hj (mem_filter.mp hi).1 (mem_filter.mp hl).1,
      fun j hj l hl i hi il => marks.rowInj j hj l hl i
        (mem_filter.mp hi).1 (mem_filter.mp il).1⟩
  have few (i) : (D.filter fun j => i ∈ I j).card ≤ k := by
    apply le_trans _ (lightRow i)
    apply card_le_card
    intro j hj
    obtain ⟨jd,ij⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨jd,mem_filter.mp ij⟩
  have light (e) : requests D I O e = if e ∈ H then ∅ else req e := by
    ext j
    simp only [requests,I,mem_filter,mem_image]
    by_cases he : e ∈ H
    · rw [ite_eq_left he]
      simp only [notMem_empty,iff_false]
      rintro ⟨_,i,⟨_,le⟩,rfl⟩
      exact not_lt_of_ge le ((high _).mp he)
    rw [ite_eq_right he]
    have le := le_of_not_gt (fun lt => he ((high e).mpr lt))
    constructor
    · rintro ⟨jd,i,⟨hi,_⟩,eq⟩
      exact mem_filter.mpr ⟨jd,mem_image.mpr ⟨i,hi,eq⟩⟩
    intro hj
    obtain ⟨jd,m⟩ := mem_filter.mp hj
    obtain ⟨i,hi,eq⟩ := mem_image.mp m
    exact ⟨jd,i,⟨hi,by rw [eq]; exact le⟩,eq⟩
  have cap (e : E) : (requests D I O e).card ≤ M := by
    rw [light e]
    split
    · simp
    rename_i he
    exact le_of_not_gt fun lt => he ((high e).mpr lt)
  obtain ⟨g,small,sep,quota⟩ :=
    chooseGroups D I O width lightCol few cap pos space conflict risk
  have enough (e) (he : e ∈ H) : 2*(U*(k+H.card)) ≤ freq B e :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left U (Nat.add_le_add_left num k))).trans
      (room.trans (le_trans ((high e).mp he) (marks.card_le e)))
  obtain ⟨J,A,legal,separate,bounds,_,other,keep,all⟩ :=
    assignHeavy ok small sep lightCol few H req
      (fun e he => (light e).trans (ite_eq_left he))
      (fun _ _ => filter_subset ..) (fun e _ => marks.card_le e) (fun e _ => col e) enough
  have cost (j) (hj : j ∈ D) : ∑ l ∈ block D g j, (J l).card ≤ h := by
    apply le_trans (sum_le_sum (fun l hl => bounds l (mem_filter.mp hl).1))
    rw [sum_const,Nat.nsmul_eq_mul]
    exact (Nat.mul_le_mul (small j hj) (Nat.add_le_add_left num k)).trans load
  have limit (e) (he : e ∉ H) (j) (hj : j ∈ D) :
      (requests D J A e ∩ block D g j).card ≤ 96 := by
    rw [other e he]
    exact quota e j hj
  obtain ⟨F,inj,rows,served⟩ := extendPrivate legal width
    (by rw [Fintype.card_fin]; exact near) size col
    (by rw [Fintype.card_fin]; exact spread) separate cost H
    (by decide : 1 ≤ 96) all limit
  refine ⟨F,inj,rows,?_⟩
  intro e j hj ask
  apply served e j hj
  by_cases he : e ∈ H
  · exact keep e he ask
  rw [other e he,light e,ite_eq_right he]
  exact ask

end RotaHighGirth.Growing.Request
