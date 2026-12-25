module
public import RotaHighGirth.FSearchBalance

/-! Introduce ordinary marks one at a time, with all exceptional marks
active from the start. A failure records the entire witness family. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q G : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}

variable {Z : Board m r}

def BadSearch (μ : Finset (Occ m r) → ℕ) (Z : Board m r)
    (k : ℕ) (M : Finset (Occ m r)) : Prop :=
  ∃ N P L R f G, N ⊆ M ∧ Holds Z P ∧ used P ≠ univ ∧ R ⊆ used P ∧
    Disjoint R (used Z) ∧ Setup k μ N P L ∧ Bounded P G R ∧ Visits k μ N P L R f G ∧
    ∀ j Q, Tracked k μ N P L R f G j Q → ∀ x ∉ R, ok N (Q j) x → x ∈ cl μ (Q j)

theorem introduce (law : RowRank m r μ) (wide : 1000*k ≤ m) (pos : 1 ≤ k)
    (start : Fit (used Z) μ Q) (fixed : Holds Z Q) (cover : used Q = univ)
    (locked : Bolted Z M) (total : M.card ≤ m*(2*k)) :
    (∃ V, Fit M μ V ∧ Holds Z V ∧ used V = univ ∧ ∀ j, count M (V j) ≤ 4*k) ∨
      BadSearch μ Z k M := by
  have bound (D : Finset (Occ m r)) (i : Fin m) : load D i ≤ r :=
    (card_le_card inter_subset_right).trans_eq (row_card r i)
  induction M using Finset.strongInductionOn with
  | _ T ih =>
    have finish {V} (fit : Fit T μ V) (hz : Holds Z V) (all : used V = univ) :
        ∃ W, Fit T μ W ∧ Holds Z W ∧ used W = univ ∧ ∀ j, count T (W j) ≤ 4*k := by
      obtain ⟨W,w,h,eq,sz⟩ := balance locked hz law fit all total (by omega)
      exact ⟨W,w,h,eq,fun i => by have := sz i;omega⟩
    have sub : used Z ⊆ T := fun x hx => by
      obtain ⟨j,hj⟩ := mem_used.mp hx
      exact locked.1 j hj
    by_cases full : T ⊆ used Z
    · have eq := Subset.antisymm full sub
      subst T
      exact Or.inl (finish start fixed cover)
    obtain ⟨x,hx,out⟩ := not_subset.mp full
    let M := T.erase x
    have fresh : x ∉ M := notMem_erase _ _
    have ins : insert x M = T := insert_erase hx
    have prev : Bolted Z M := by
      refine ⟨fun i y hy => mem_erase.mpr ⟨?_,locked.1 i hy⟩,locked.2⟩
      exact fun e => out (e ▸ mem_used.mpr ⟨i,hy⟩)
    rcases ih M (erase_ssubset hx) prev ((card_le_card (erase_subset ..)).trans total) with
      ⟨Q,fit,hz,all,cap⟩|⟨N,P,L,R,f,G,ns,h⟩
    case inr => exact Or.inr ⟨N,P,L,R,f,G,ns.trans (erase_subset ..),h⟩
    obtain ⟨b,hb⟩ := mem_used.mp (show x ∈ used Q by rw [all]; exact mem_univ _)
    let P := fun i => (Q i).erase x
    have eq (i) : P i ∩ insert x M = Q i ∩ M := by
      ext e
      by_cases hx : e = x <;> simp [P,hx,fresh]
    have fit' : Fit (insert x M) μ P := by
      refine ⟨⟨fun i => indepSubset law.toRankLaw (fit.ind i) (erase_subset ..),
        fun i => bound _,fun h g => fit.unique (mem_of_mem_erase h) (mem_of_mem_erase g)⟩,?_⟩
      intro i
      unfold sep
      rw [eq]
      exact fit.separate i
    obtain ⟨L,_,sz⟩ := exists_subset_card_eq
      (show 20*k ≤ (univ : Finset (Fin m)).card by simp; omega)
    have setup : Setup k μ (insert x M) P L :=
      ⟨law,fit',sz,pos,wide,by rwa [ins],fun i => by unfold count; rw [eq]; exact cap i⟩
    have short : (P b).card + 1 = r := (card_erase_add_one hb).trans (fit.full law all b)
    have full (i) (ne : i ≠ b) : (P i).card = r := by
      unfold P
      rw [erase_eq_of_notMem (fun hi => ne (fit.unique hi hb)),fit.full law all]
    have left : used P = univ.erase x := by
      ext e
      have he : ∃ i, e ∈ Q i := mem_used.mp (all ▸ mem_univ _)
      simp only [mem_used,P,mem_erase,mem_univ,and_true,exists_and_left,he]
    have holds : Holds Z P := fun i y hy => mem_erase.mpr
      ⟨fun e => out (e ▸ mem_used.mpr ⟨i,hy⟩),hz i hy⟩
    rw [ins] at setup
    by_cases okays : ∃ V, Fit T μ V ∧ Holds Z V ∧ used P ⊂ used V
    · obtain ⟨V,v,hv,more⟩ := okays
      apply Or.inl (finish v hv _)
      apply eq_of_subset_of_card_le (subset_univ _)
      have hh := card_lt_card more
      rw [left] at hh
      have := card_erase_add_one (mem_univ x)
      omega
    obtain ⟨R,f,G,reach,d,bd,vis,stop⟩ := setup.closed locked holds short full okays
    exact Or.inr ⟨T,P,L,R,f,G,Subset.refl _,holds,by
      rw [left]; exact fun h => notMem_erase _ _ (h.symm ▸ mem_univ x),
      reach,d,setup,bd,vis,stop⟩

end RotaHighGirth.Fixed
