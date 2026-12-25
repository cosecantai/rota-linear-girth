module
public import RotaHighGirth.FSearchFrame

/-! Turn the witness forest into the obstruction needed by the
exceptional-row iteration. Only labels are used past this interface. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked RotaHighGirth.Growing
open scoped Classical
variable {E : Type*} [DecidableEq E] {m n t k K : ℕ} {μ : Finset (Occ n n) → ℕ}
  {ρ : Finset E → ℕ} {B : Fin m → Finset E} {T : Fin n → Finset E} {H : Finset E}
  {π : Occ n n → E} {σ : Fin m ↪ Fin n} {Z P : Board n n} {M R : Finset (Occ n n)}

variable [Fintype E] (p : Frame μ ρ B T σ π Z t)
include p

omit [Fintype E] in
theorem Frame.multiplicity {U : Fin m → Finset E} (src : ∀ i, U i ⊆ B i)
    (x : E) : (univ.filter fun i => x ∈ U i).card + (univ.filter fun j => x ∈ T j).card ≤ n := by
  apply le_trans _ (p.freqLimit x)
  apply Nat.add_le_add_right
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,src i (mem_filter.mp hi).2⟩

omit [Fintype E] in
theorem Frame.unreached (dis : Disjoint R (used Z)) :
    (∑ i, ((row n (σ i) \ R).image π).card) + n*t = (univ \ R).card := by
  let D := (univ \ R) \ used Z
  have sub : D ⊆ (used Z)ᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have eq (i) : row n (σ i) \ R = row n (σ i) ∩ D := by
    ext e
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      exact mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,b⟩,
        mem_compl.mp (p.regular.1 i a)⟩⟩
    intro h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨a,(mem_sdiff.mp (mem_sdiff.mp b).1).2⟩
  simp_rw [eq]
  have part := p.special.part.sum_card
  simp_rw [p.size] at part
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at part
  rw [p.foldRows D sub,part]
  exact card_sdiff_add_card_eq_card (fun _ h => mem_sdiff.mpr ⟨mem_univ _,
    fun g => disjoint_left.mp dis g h⟩)

theorem Frame.failed (bad : BadSearch μ Z k M)
    (kp : 0 < K) (tk : t ≤ K) (few : t ≤ k) (smallK : K ≤ 2*k)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card)
    (small : ∀ i, count M (row n (σ i)) ≤ k)
    (safe : ∀ i, ∀ x ∈ row n (σ i), π x ∈ H → x ∉ M)
    (rare : ∀ x ∉ H, freq B x + 30*k ≤ n) : Obstruct ρ B T t K := by
  obtain ⟨N,P,L,R,f,G,ns,hz,missing,reach,dis,s,bd,hist,stop⟩ := bad
  have narrow (i) : count N (row n (σ i)) ≤ k :=
    (card_le_card (inter_subset_inter (Subset.refl _) ns)).trans (small i)
  let Y := fun i => row n (σ i) \ R
  let U := fun i => (Y i).image π
  let W := fun j => (P j \ R).image π
  let F := fun j => cl ρ (W j)
  have wide := s.wide
  have dim := p.dim
  have src (i) : U i ⊆ B i := by
    rw [← p.rowLabels]
    exact image_mono π sdiff_subset
  have sizes (i) : (U i).card = (Y i).card :=
    p.imageCard (indepSubset p.law.toRankLaw (p.regInd i) sdiff_subset)
  have ranks (j) : ρ (F j) = μ (P j \ R) :=
    (cl_rank p.labels _).trans (p.pull _).symm
  have ind (j) : μ (P j \ R) = (P j \ R).card :=
    indepSubset p.law.toRankLaw (s.fit.ind j) sdiff_subset
  have fixed (j) : T j ⊆ F j := by
    rw [← p.fixed]
    apply Subset.trans _ (cl_contains ρ _)
    apply image_mono
    exact fun x hx => mem_sdiff.mpr ⟨hz j hx,fun a => disjoint_left.mp dis a
      (mem_used.mpr ⟨j,hx⟩)⟩
  have fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t := by
    unfold U Y
    rw [p.unreached dis]
    simp_rw [ranks,ind]
    rw [(s.fit.toGood.sdiff_part R).sum_card]
    have a := card_sdiff_add_card_eq_card reach
    have b := card_sdiff_add_card_eq_card (subset_univ R)
    have := card_lt_card (ssubset_univ_iff.mpr missing)
    omega
  have inc (i j) : Y i ⊆ cl μ (P j \ R) → U i ⊆ F j := by
    intro h x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact p.labelsCl.mp (h he)
  have often (x) (hx : x ∈ univ.biUnion U) : (univ.filter fun j => x ∉ F j).card ≤ 22*k := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have h := hist.plenty s stop (σ i) (narrow i)
    let A := univ.filter fun j => Y i ⊆ cl μ (P j \ R)
    have sub : (univ.filter fun j => x ∉ F j) ⊆ Aᶜ := fun j hj => mem_compl.mpr
      (fun a => (mem_filter.mp hj).2 (inc i j (mem_filter.mp a).2 hi))
    apply (card_le_card sub).trans
    rw [card_compl,Fintype.card_fin]
    change n-22*k ≤ A.card at h
    omega
  have compare (a) (_ : ∀ j, a ≤ ρ (F j)) (att : ∃ j, a = ρ (F j)) :
      2*(∑ i, ((U i).card-a)) ≤ ∑ j, (ρ (F j)-a) := by
    obtain ⟨j,rfl⟩ := att
    simp_rw [sizes,ranks]
    exact hist.compare σ narrow s stop j
  have span (j) : W j ⊆ F j ∧ (W j).card = ρ (F j) :=
    ⟨cl_contains _ _,(p.imageCard (ind j)).trans ((ind j).symm.trans (ranks j).symm)⟩
  have low (x) (hx : x ∉ H) : (univ.filter fun j => x ∈ W j).card + 22*k + 4*t ≤ n := by
    have le : (univ.filter fun j => x ∈ W j).card ≤ freq B x + t := by
      apply le_trans _ (p.rare s.fit x)
      exact card_le_card fun j hj => mem_filter.mpr
        ⟨mem_univ _,image_mono π sdiff_subset (mem_filter.mp hj).2⟩
    have := rare x hx
    omega
  have heavy (x) (hx : x ∈ univ.biUnion U) (hot : x ∈ H) (j) : x ∈ F j := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨ei,new⟩ := mem_sdiff.mp he
    apply p.labelsCl.mp
    by_contra out
    obtain ⟨Q,w,exc⟩ := hist.expose p.law j e out
    exact exc (stop j Q w e new (fun mark => (safe i e ei hot (ns mark)).elim))
  have short := noLargeShortfall p.labels dim kp tk girth fail compare span
    (fun j => ⟨fixed j,p.colCard j⟩) low often heavy (p.multiplicity src)
  have near : Near P R := by
    intro j
    have h := short j
    rw [ranks,ind] at h
    have := s.fit.size p.law j
    have := card_sdiff_add_card_inter (P j) R
    omega
  refine ⟨U,F,src,fun x hx => (often x hx).trans (by omega),?_,fixed,fail,fun j => (short j).le⟩
  intro j
  apply (hist.common σ (by omega) s bd near stop j).trans
  exact Nat.mul_le_mul_left 2 (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _,inc i j (mem_filter.mp hi).2⟩)

end RotaHighGirth.Fixed
