module
public import RotaHighGirth.ESides
public import RotaHighGirth.EInstallSpec
public import RotaHighGirth.ExteriorSupply
public import RotaHighGirth.FMain

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid RotaAllocation RotaRectangular RotaRectangular.Capacity Arrange
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h m r q a : ℕ} {B : Fin n → Finset E}
  {ρ : Finset E → ℕ} {F : Finset E}
variable {D : Finset (Fin n)} {V : Fin n → Finset E} {b : ℕ}
variable [Fintype E] {P k c : ℕ} {side : Fin n → Bool}
  {W : Fin n → Finset E} {J : Bool → Finset E}
omit [Fintype E] in
private theorem lineCount {F : Finset (Fin n)} {f : Fin n → E}
    (inj : Set.InjOn f F) (x : E) :
    (if x ∈ F.image f then 1 else 0 : ℕ) =
      (univ.filter fun i => i ∈ F ∧ f i = x).card := by
  by_cases h : x ∈ F.image f
  · rw [ite_eq_left h]
    obtain ⟨i,hi,hx⟩ := mem_image.mp h
    symm
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hj => inj hj.1 hi (hj.2.trans hx.symm),by rintro rfl; exact ⟨hi,hx⟩⟩
  rw [ite_eq_right h]
  exact (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi =>
    h (mem_image.mpr ⟨i,(mem_filter.mp hi).2⟩))).symm

omit [Fintype E] in
theorem bookedCount {G : Grid n E} {L : Fin n → Finset (Fin n)}
    (col : ∀ j, Set.InjOn (G j) (L j))
    (row : ∀ i, Set.InjOn (fun j => G j i) (taken L i))
    (read : ∀ i, (taken L i).image (fun j => G j i) = V i) (x : E) :
    freq (fun j => (L j).image (G j)) x = freq V x := by
  have rr := sum_congr (s₁ := univ) rfl fun i _ => lineCount (row i) x
  simp only [read,mem_taken] at rr
  rw [countEdges univ univ (fun i j => i ∈ L j ∧ G j i = x)] at rr
  have cc := sum_congr (s₁ := univ) rfl fun j _ => lineCount (col j) x
  rw [← cc,← card_filter,← card_filter] at rr
  exact rr.symm

open RotaSmallExcess
variable {M : Matroid E} {d : ℕ}
set_option maxHeartbeats 900000 in
theorem prescribe (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (spread : Request.SpreadRows B (100*d)) (dp : 0 < d) (wide : 100*d ≤ n)
    (hp : 0 < h) (space : n*k + h*k ≤ h*b) (bw : 9*b ≤ n)
    (room : c*n + n*b + 2*(P*n)*k ≤ d*(50*d)) :
    ∃ G L, Prescriptions B G L b h ∧ ∀ j, ∃ F S, ExteriorSupply M B G L k P c j F S := by
  have sizes (i) := baseSize rk (rows i)
  let i₀ : Fin n := ⟨0,by omega⟩
  let : Nonempty E := (card_pos.mp ((show 0 < n by omega).trans_eq (sizes i₀).symm)).to_subtype
    |>.map Subtype.val
  have law : RankLaw (rank M) := by
    have eq : rank M = occRank M id := by funext S; simp [rank,occRank]
    rw [eq]
    exact occRank_law M id
  have ranks (i) : rank M (B i) = n := (rank_indep.mpr (rows i).indep).trans (sizes i)
  have full : rank M univ = n := by
    have up := M.eRk_le_eRank (↑(univ : Finset E) : Set E)
    rw [← rankCast,rk] at up
    exact le_antisymm (ENat.natCast_le_natCast.mp up)
      ((ranks i₀).symm.le.trans (law.mono (subset_univ _)))
  obtain ⟨side,many⟩ := splitRows sizes spread dp wide
  obtain ⟨J,W,s,robust⟩ := stableSides law full ranks side k h P
  have cap := s.hotBound hp space
  choose O K block using fun z => s.selectBlock law full cap bw (by omega) z (many (!z)).1
  let G (j : Fin n) := O (!side j) j
  let L (j : Fin n) := K (!side j) j
  have dom {i j} (ij : i ∈ L j) : side i = side j := by
    simpa using mem_group.mp ((block (!side j)).domain j i ij).1
  have onRow (i) : taken L i = taken (K (!side i)) i := by
    ext j
    simp only [mem_taken]
    constructor
    · intro u; rw [dom u]; exact u
    intro u
    have eq : side j = side i := by simpa using mem_group.mp ((block (!side i)).domain j i u).2
    simpa [L,eq] using u
  have same (i) {j} (hj : j ∈ taken L i) : G j i = O (!side i) j i := by
    rw [dom (mem_taken.mp hj)]
  have row (i) : Set.InjOn (fun j => G j i) (taken L i) := by
    intro j hj l hl eq
    change G j i = G l i at eq
    rw [same i hj,same i hl] at eq
    rw [onRow] at hj hl
    exact (block (!side i)).row i hj hl eq
  have read (i) : (taken L i).image (fun j => G j i) = booked B W h i := by
    rw [image_congr (fun j hj => same i hj),onRow]
    exact (block (!side i)).read i (by simp)
  have used (i j) (ij : i ∈ L j) : G j i ∈ booked B W h i := by
    rw [← read]
    exact mem_image.mpr ⟨j,mem_taken.mpr ij,rfl⟩
  have sub (i) : booked B W h i ⊆ B i := union_subset (s.sub i) inter_subset_left
  have col (j) : Set.InjOn (G j) (L j) := (block (!side j)).col j
  refine ⟨G,L,⟨col,row,fun j i ij => sub i (used i j ij),
    fun j => (block (!side j)).width j,?_,?_⟩,?_⟩
  · intro i
    rw [← card_image_iff.mpr (row i),read]
    have := s.high (!side i)
    have := s.bookedCap i
    omega
  · intro x _
    rw [bookedCount col row read]
    by_cases hx : x ∈ hot W h
    · right
      unfold freq
      congr 1
      ext i
      simp only [mem_filter]
      exact and_congr_right fun _ => ⟨fun u => sub i u,fun u =>
        mem_union_right _ (mem_inter.mpr ⟨u,hx⟩)⟩
    left
    have le : freq W x ≤ h := by simpa [hot] using hx
    simpa [freq,booked,hx] using le
  intro j
  let z := !side j
  refine ⟨J z,available B W h side J z,?_,?_,(block z).span j (by simp [z]),
    robust z,fun U hu => s.abundant cap room z U ((many z).2 U hu)⟩
  · intro i x hx
    unfold available at hx
    split at hx
    · exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩
    simp at hx
  intro i x hx
  unfold available at hx
  split at hx
  · rename_i hi
    refine ⟨fun ij => ?_,fun l il eq => (mem_sdiff.mp (mem_inter.mp hx).1).2
      (eq ▸ used i l il)⟩
    simp [z,dom ij] at hi
  simp at hx

end RotaHighGirth.Growing.ESpread
