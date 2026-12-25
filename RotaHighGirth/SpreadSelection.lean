module

public import RotaHighGirth.SpreadRobust
public import RotaHighGirth.LocalFar

/-!
# Find a family with two light endpoints

Choose the third typical column before the first transfer, by applying
spread to the labels of the good partner. Averaging over transfers then
uses only the two-exceptions lemma on this fixed column.
-/
@[expose] public section
open Finset Matroid
open scoped Classical
namespace RotaHighGirth.Reserve

variable {E : Type*} [DecidableEq E] {n h d : ℕ} {B : Fin n → Finset E}
variable {G H : Fin n → Fin n → E} {M : Matroid E} {u v w : Fin n}

theorem typicalChoice (p : Parameters B h) (few : (atypical B h G).card ≤ 2*h)
    (u v : Fin n) (f : Fin n → ℕ) (bound : ∀ i, f i ≤ n) {q : ℕ}
    (large : (q+4*h)*n ≤ ∑ j, f j) :
    ∃ w, w ≠ u ∧ w ≠ v ∧ (heavy B h \ cols G w).card ≤ 5*h ∧ q ≤ f w := by
  let D := insert u (insert v (atypical B h G))
  have hh := p.big
  have hs := p.small
  have sz : D.card ≤ 3*h := by
    have h₁ := card_insert_le v (atypical B h G)
    have h₂ := card_insert_le u (insert v (atypical B h G))
    unfold D;omega
  by_contra! bad
  have h₁ : ∑ j ∈ D, f j ≤ 3*h*n := by
    refine (sum_le_sum (s := D) (fun j _ => bound j)).trans ?_
    simpa using Nat.mul_le_mul_right n sz
  have h₂ : ∑ j ∈ Dᶜ, f j ≤ n*q := by
    have low (j : Fin n) (hj : j ∈ Dᶜ) : f j ≤ q := by
      simp only [D,mem_compl,mem_insert,atypical,mem_filter,mem_univ,true_and,
        not_or,not_lt] at hj
      exact (bad j hj.1 hj.2.1 hj.2.2).le
    have hle : Dᶜ.card ≤ n := by simpa using card_le_univ Dᶜ
    exact (sum_le_sum low).trans (by simpa using Nat.mul_le_mul_right q hle)
  rw [← sum_add_sum_compl D] at large
  have pos : 0 < h*n := Nat.mul_pos (by omega) (by omega)
  nlinarith only [large,h₁,h₂,pos]

theorem manyFan (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (hn : 2 ≤ n) (cheap : Local M B G d) (hd : 2 ≤ d)
    (dep : M.Dep (cols G u)) (large : 3 ≤ away (cols G v) (M.closure (cols G u))) :
    ∃ F : Active M n, Fitted F B G u v d ∧
      away (cols G v) (M.closure (cols G u)) ≤ F.I.card + 1 := by
  obtain ⟨T⟩ := targets cheap.1 rows hg dep (cheap.near rk rows hg hn dep hd) v
  have hact : away (cols G v) (M.closure (cols G u)) ≤ T.J.card + 1 := T.active
  have g := cheap.1.ground rows v
  have base : M.IsBase (cols G v) := by
    apply baseOfSize rk (cheap.1.size v)
    by_contra bad
    have hbad := (not_indep_iff g).mp bad
    have sm := essentialBound hg hbad T.J id (Set.injOn_id _) (fun c hc =>
      (cheap.transfer rk (T.path _ hc) dep (T.ind _ hc) (T.out _ hc) g hd).1 hbad)
    rw [cheap.1.size] at sm
    omega
  obtain ⟨F,fit,sz,_,_⟩ := cheap.fan rk dep base T hd
  exact ⟨F,fit,by omega⟩

/-- At most two hyperplanes contain any given label outside the good
column. The bound is uniform in the fixed typical third column. -/
theorem chooseTransfer (rk : M.eRank = n) (hg : HighGirth M n)
    (F : Active M n) (C : Finset E) (g : (C : Set E) ⊆ M.E)
    (many : 10 ≤ F.I.card) (far : 900*h ≤ (C \ F.B).card) :
    ∃ i ∈ F.I, 500*h ≤ away C (M.closure (F.moved i)) := by
  let P := fun i c => c ∈ M.closure (F.B.erase (F.b i))
  have high (c : E) (hc : c ∈ C \ F.B) : (F.I.filter fun i => P i c).card ≤ 2 := by
    obtain ⟨hcC,out⟩ := mem_sdiff.mp hc
    exact twoExceptions rk hg F.base (g hcC) out _ F.b
      (F.inj.mono (coe_subset.mpr (filter_subset _ _)))
      (fun i hi => (mem_sdiff.mp (F.dst i (mem_filter.mp hi).1)).1)
      (fun _ hi => (mem_filter.mp hi).2)
  by_contra! bad
  have low (i : E) (hi : i ∈ F.I) :
      (C \ F.B).card < 500*h + ((C \ F.B).filter (P i)).card := by
    have h := card_filter_add_card_filter_not (s := C \ F.B) (P i)
    have le : ((C \ F.B).filter fun c => ¬ P i c).card ≤ away C (M.closure (F.moved i)) := by
      rw [Active.moved,coe_insert,closure_insert_eq_of_mem_closure (F.transfer i hi)]
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    have := bad i hi
    omega
  have h := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < F.I.card by omega)) low
  rw [sum_add_distrib, countEdges, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h
  have h' := sum_le_sum high
  rw [sum_const, Nat.nsmul_eq_mul] at h'
  have h₁ := Nat.mul_le_mul_left F.I.card far
  have h₂ := Nat.mul_le_mul_right (C \ F.B).card many
  nlinarith only [h,h',h₁,h₂]

theorem lightSub (size : ∀ i, (B i).card = n)
    (p : Parameters B h) {F : Active M n} (fit : Fitted F B G u v d)
    (many : 500*h ≤ F.I.card+1) (a : (heavy B h \ cols G u).card ≤ 5*h+1)
    (b : (heavy B h \ cols G v).card ≤ 5*h) :
    ∃ F' : Active M n, Fitted F' B G u v d ∧ 100*h ≤ F'.I.card ∧ Light B h F' := by
  let Z := heavy B h
  let R := F.I.filter fun i => F.b i ∈ Z
  let U := (F.I \ R) \ Z
  have sub : U ⊆ F.I := sdiff_subset.trans sdiff_subset
  have r : R.card ≤ 5*h+1 := by
    have hinj := F.inj.mono (coe_subset.mpr (filter_subset (fun i => F.b i ∈ Z) F.I))
    rw [← card_image_iff.mpr hinj]
    apply le_trans _ a
    apply card_le_card
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    rw [← fit.first]
    exact mem_sdiff.mpr ⟨hz,(mem_sdiff.mp (F.dst _ hi)).2⟩
  have l : (Z ∩ (F.I \ R)).card ≤ 5*h := by
    refine le_trans (card_le_card ?_) b
    intro i hi
    rw [← fit.second]
    obtain ⟨hz,h⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hz,(mem_sdiff.mp (F.src (mem_sdiff.mp h).1)).2⟩
  have hlight (i : Fin n) (e : E) (he : e ∈ cols G i) (hne : e ∉ Z) :
      0 < freq B e ∧ freq B e + h ≤ n := by
    have pos : 0 < freq B e := by
      rw [← fit.cheap.1.frequency size e]
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    refine ⟨pos,le_of_not_gt fun h => hne ?_⟩
    obtain ⟨j,hj⟩ := card_pos.mp pos
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_filter.mp hj⟩,h⟩
  refine ⟨_,fit.restrict U sub,?_,?_⟩
  · change 100*h ≤ U.card
    have he := card_le_card_sdiff_add_card (t := R) (s := F.I)
    have hh := p.big
    unfold U
    rw [card_sdiff]
    omega
  · intro i hi
    have him := sub hi
    have hsrc : i ∈ cols G u := fit.first ▸ (mem_sdiff.mp (F.src him)).1
    have hdst : F.b i ∈ cols G v := fit.second ▸ (mem_sdiff.mp (F.dst _ him)).1
    obtain ⟨hir,hiz⟩ := mem_sdiff.mp (show i ∈ U from hi)
    exact ⟨hlight u _ hsrc hiz,hlight v _ hdst
      (fun hz => (mem_sdiff.mp hir).2 (mem_filter.mpr ⟨him,hz⟩))⟩


theorem chooseSecond (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (p : Parameters B h)
    (few : (atypical B h G).card ≤ 2*h) {F : Active M n} (fit : Fitted F B G u v 16)
    (many : 10 ≤ F.I.card)
    (first : (heavy B h \ cols G v).card ≤ 5*h) :
    ∃ H a b, ∃ F' : Active M n, intrusion G H ≤ 2 ∧ Fitted F' B H a b 14 ∧
      100*h ≤ F'.I.card ∧ Light B h F' := by
  have size := fun i => baseSize rk (rows i)
  have hh := p.big
  have hs := p.small
  have far : (900*h+4*h)*n ≤ ∑ j, (cols G j \ F.B).card := by
    have eq (A : Finset E) : (A \ F.B).card = away A ↑F.B := by
      unfold away
      congr 1
      ext; simp
    simp_rw [eq]
    rw [awaySum fit.cheap.1 size]
    simp_rw [← eq]
    refine le_trans (Nat.mul_le_mul_right n (show 900*h + 4*h ≤ 1000*h by omega)) ?_
    exact p.far F.B (baseSize rk F.base)
  obtain ⟨w,wu,wv,hw,dist⟩ := typicalChoice p few u v (fun j => (cols G j \ F.B).card)
    (fun j => (card_le_card sdiff_subset).trans_eq (fit.cheap.1.size j)) far
  obtain ⟨i,hi,exposed⟩ := chooseTransfer rk hg F (cols G w) (fit.cheap.1.ground rows w) many dist
  let H := move G u v (F.P i)
  obtain ⟨cheap,_,hv⟩ := fit.step rk (by decide) hi
  have heq : cols H w = cols G w := by simp only [H,cols,moveOther wu wv]
  have dep : M.Dep (cols H v) := by rw [hv];exact F.movedDep hi
  have exposed' : 500*h ≤ away (cols H w) (M.closure (cols H v)) := by
    rw [heq,hv];exact exposed
  obtain ⟨F',fit',many'⟩ := manyFan rk rows hg (by omega) cheap (by decide)
      dep (v := w) (show 3 ≤ away (cols H w) (M.closure (cols H v)) by omega)
  have hmissing : (heavy B h \ cols H v).card ≤ 5*h+1 := by
    have sub : heavy B h \ cols H v ⊆ insert (F.b i) (heavy B h \ cols G v) := by
      rw [hv,Active.moved,fit.second]
      intro e he
      obtain ⟨hz,hnot⟩ := mem_sdiff.mp he
      by_cases h : e = F.b i
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hz,fun he =>
        hnot (mem_insert_of_mem (mem_erase.mpr ⟨h,he⟩))⟩)
    exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right first 1))
  obtain ⟨F'',fit'',many'',light⟩ := lightSub size p fit' (exposed'.trans many') hmissing
    (by rw [heq];exact hw)
  exact ⟨H,v,w,F'',intrusion_move fit.cheap.1 (fit.path _ hi),fit'',many'',light⟩

end RotaHighGirth.Reserve

namespace RotaHighGirth
open Reserve
variable {E : Type*} [DecidableEq E] {n : ℕ} {B : Fin n → Finset E} {M : Matroid E}

/-- The structural construction required by the spread proof. -/
theorem lightConstruction (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) : LightConstruction M B := by
  intro h p bad
  have hh := p.big
  have hs := p.small
  have hn : 2 ≤ n := by omega
  have size := fun i => baseSize rk (rows i)
  obtain ⟨G,cheap,rob⟩ := robust p size M
  obtain ⟨j,hj⟩ := bad G cheap.1
  have dep := (not_indep_iff (cheap.1.ground rows j)).mp
    (fun hi => hj (baseOfSize rk (cheap.1.size j) hi))
  obtain ⟨H,u,localH,nearH,depH,far⟩ := localFar rk rows hg hn cheap dep p.far
  have few := (rob H localH.1 (by omega)).1
  let f := fun i => away (cols H i) (M.closure (cols H u))
  have low : (300*h+4*h)*n ≤ ∑ i, f i := by
    change 1000*h*n ≤ 3*∑ i, f i at far
    nlinarith only [far,Nat.zero_le (h*n)]
  obtain ⟨v,_,_,hv,large⟩ := typicalChoice p few u u f
    (fun j => (card_le_card (filter_subset _ _)).trans_eq (localH.1.size j)) low
  obtain ⟨F,fit,act⟩ := manyFan rk rows hg hn localH (by decide) depH (v := v)
    (show 3 ≤ f v by omega)
  have many := large.trans act
  obtain ⟨K,a,b,F',nearK,fit',many',light⟩ :=
    chooseSecond rk rows hg p few fit (by omega) hv
  have hk : intrusion G K ≤ 20 := (intrusion_triangle G H K).trans (by omega)
  have joint := (rob K fit'.cheap.1 hk).2 F' light
  obtain ⟨S,fan,grid⟩ := fit'.scene rk rows hg (by decide)
  refine ⟨S,?_⟩
  rw [fan,grid]
  exact ⟨many',joint⟩

end RotaHighGirth
