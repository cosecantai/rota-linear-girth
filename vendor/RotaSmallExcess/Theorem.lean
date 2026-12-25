module
public import RotaSmallExcess.Order
public import RotaSmallExcess.Exchange
public import Mathlib.Combinatorics.Matroid.Map

@[expose] public section
namespace RotaSmallExcess
open Finset Matroid
open scoped Classical

variable {n q N₀ : ℕ} {Z : Type} {E : Type*}

/-- The exceptional-label placement lemma from Section 2. The targets must
be bases with the prescribed frequencies even for the labels not yet placed. -/
def Placement : Prop :=
  ∀ {n : ℕ} {Z : Type} [Fintype Z] (M : Matroid Z) (B : Fin n → Z → Prop),
    0 < n → (∀ i, M.IsBase {l | B i l}) → (∀ i, num (B i) = n) →
    (∀ l, ∃ i, B i l) → ∀ p : Z → Prop, 16 * num p ≤ n →
      ∃ (C : Fin n → Z → Prop) (T : _), (∀ j, M.IsBase {l | C j l}) ∧
        (∀ l, num (fun i => B i l) = num (fun j => C j l)) ∧ Placed B C p T

theorem num_encard [Fintype Z] (p : Z → Prop) : ({l | p l} : Set Z).encard = num p := by
  rw [Set.encard_eq_coe_toFinset_card]
  simp only [Set.toFinset_card]
  exact congrArg Nat.cast (num_subtype p)

/-- Assembling the 2% theorem on labels. -/
theorem labelGrid [Fintype Z] (place : Placement) (external : TriangleThreshold N₀)
    (M : Matroid Z) (B : Fin n → Z → Prop)
    (hn : 0 < n) (large : 2*N₀ ≤ n)
    (base : ∀ i, M.IsBase {l | B i l}) (rows : ∀ i, num (B i) = n)
    (used : ∀ l, ∃ i, B i l) (nz : Fintype.card Z = n+q) (hq : 50*q ≤ n) :
    ∃ f : Fin n → Fin n → Z, (∀ i, Set.range (f i) = {l | B i l}) ∧
      (∀ j, M.IsBase (Set.range (fun i => f i j))) ∧ (∀ i, Function.Injective (f i)) ∧
      (∀ j, Function.Injective (fun i => f i j)) := by
  obtain ⟨e,d,mono,total,hdef⟩ := sortDeficits (Fintype.card_fin _) nz rows
  obtain ⟨k,hk,hk',dk,dd⟩ := twoPercentCutoff hn hq d mono total
  obtain ⟨C,T,targets,freq,init⟩ := place M B hn base rows used (early e (min k (n/16)))
    (by rw [num_early e (by omega)]; omega)
  have cols (j : Fin n) : num (C j) = n := by
    have h := (targets j).encard_eq_encard_of_isBase (base ⟨0,hn⟩)
    rw [num_encard,num_encard,rows] at h
    exact_mod_cast h
  obtain ⟨U,hU⟩ := extendPrefix (Fintype.card_fin _) hq hk' e d mono total hdef freq ⟨T,init⟩
  have high (l : Z) (hl : ¬early e k l) : n ≤ num (fun i => B i l) + d k := by
    have := mono (show k ≤ (e l).val from Nat.le_of_not_gt hl)
    have := hdef l
    omega
  obtain ⟨V,hV⟩ := hU.complete external (Fintype.card_fin _) (Fintype.card_fin _) nz rows cols
    freq (num_early e (by omega)) high hk hk' large dk dd
  obtain ⟨f,hf,hb,hinj,hj⟩ := hV.read (by simp [rows])
  exact ⟨f,hf,fun j => (hb j).symm ▸ targets j,hinj,hj⟩

/-- Replacing every element of a finite basis by a parallel representative
in the ground preserves the basis. -/
theorem replaceParallel {M : Matroid E} {u v : Fin n → E}
    (base : M.IsBase (Set.range u)) (inj : Function.Injective u)
    (ground : ∀ j, v j ∈ M.E)
    (same : ∀ j, M.closure {u j} = M.closure {v j}) :
    M.IsBase (Set.range v) := by
  have sub : Set.range u ⊆ M.closure (Set.range v) := by
    rintro _ ⟨j,rfl⟩
    have h := M.mem_closure_self (u j) (base.subset_ground ⟨j,rfl⟩)
    rw [same j] at h
    exact M.closure_subset_closure (Set.singleton_subset_iff.mpr (show v j ∈ Set.range v from ⟨j,rfl⟩)) h
  have span : M.Spanning (Set.range v) := by
    apply (spanning_iff_ground_subset_closure (by rintro _ ⟨j,rfl⟩; exact ground j)).mpr
    exact base.closure_eq.symm.subset.trans (closure_subset_closure_of_subset_closure sub)
  obtain ⟨A,hA,hsub⟩ := span.exists_isBase_subset
  have hsize : (Set.range v).encard ≤ A.encard := by
    rw [hA.encard_eq_encard_of_isBase base,inj.encard_range,← Set.image_univ]
    exact (Set.encard_image_le _ _).trans_eq (Set.encard_univ _)
  rw [← ((Set.finite_range v).subset hsub).eq_of_subset_of_encard_le hsub hsize]
  exact hA

/-- Distinct members of one basis cannot be parallel. -/
theorem injectiveClasses {M : Matroid E} {u : Fin n → E}
    (base : M.IsBase (Set.range u)) (inj : Function.Injective u) :
    Function.Injective (fun j => M.closure {u j}) := by
  intro i j h
  by_contra he
  have h' := M.mem_closure_self (u i) (base.subset_ground ⟨i,rfl⟩)
  change M.closure {u i} = M.closure {u j} at h
  rw [h] at h'
  exact base.indep.notMem_closure_sdiff_of_mem (show u i ∈ Set.range u from ⟨i,rfl⟩)
    (M.closure_subset_closure (Set.singleton_subset_iff.mpr
      (show u j ∈ Set.range u \ {u i} from ⟨⟨j,rfl⟩,fun hj => he (inj (Eq.symm hj))⟩)) h')

def classes (M : Matroid E) (B : Fin n → Fin n → E) : Set (Set E) :=
  Set.range (fun t : Fin n × Fin n => M.closure {B t.1 t.2})

def GridFromLabels (n q : ℕ) : Prop :=
  ∀ {Z : Type} [Fintype Z] (M : Matroid Z) (B : Fin n → Z → Prop),
    (∀ i, M.IsBase {l | B i l}) → (∀ i, num (B i) = n) →
    (∀ l, ∃ i, B i l) → Fintype.card Z = n+q →
    ∃ f : Fin n → Fin n → Z, (∀ i, Set.range (f i) = {l | B i l}) ∧
      (∀ j, M.IsBase (Set.range (fun i => f i j))) ∧ (∀ i, Function.Injective (f i)) ∧
      (∀ j, Function.Injective (fun i => f i j))

/-- Pass from the labelled problem to original basis listings. -/
theorem liftGrid {a : ℕ} (solve : ∀ q, a*q ≤ n → GridFromLabels n q)
    (M : Matroid E) (B : Fin n → Fin n → E)
    (hn : 0 < n)
    (base : ∀ i, M.IsBase (Set.range (B i))) (inj : ∀ i, Function.Injective (B i))
    (few : a*(classes M B).ncard ≤ (a+1)*n) :
    ∃ σ : Fin n → Equiv.Perm (Fin n),
      ∀ j, M.IsBase (Set.range (fun i => B i (σ i j))) := by
  let L := classes M B
  have hL : L.Finite := Set.finite_range _
  let _ := hL.fintype
  let U := Fin (Fintype.card L)
  let e : U ≃ L := (Fintype.equivFin L).symm
  let z (i j : Fin n) : U := e.symm ⟨M.closure {B i j},(i,j),rfl⟩
  have label (i j : Fin n) : (e (z i j)).val = M.closure {B i j} := by simp [z]
  have used (l : U) : ∃ i j, z i j = l := by
    obtain ⟨⟨i,j⟩,h⟩ := (e l).property
    exact ⟨i,j,e.injective (Subtype.ext ((label i j).trans h))⟩
  have zi (i : Fin n) : Function.Injective (z i) := by
    intro j k h
    apply injectiveClasses (base i) (inj i)
    change M.closure {B i j} = M.closure {B i k}
    rw [←label,←label,h]
  let P (i : Fin n) (l : U) := l ∈ Set.range (z i)
  have rows (i : Fin n) : num (P i) = n := by
    have h : {l | P i l} = Set.range (z i) := rfl
    have ha := num_encard (P i)
    rw [h,(zi i).encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at ha
    exact_mod_cast ha.symm
  have rep (l : U) : ∃ x ∈ M.E, M.closure {x} = (e l).val := by
    obtain ⟨i,j,rfl⟩ := used l
    exact ⟨B i j,(base i).subset_ground ⟨j,rfl⟩,(label i j).symm⟩
  choose r rg rc using rep
  have ri : Function.Injective r := by
    intro i j hij; apply e.injective; apply Subtype.ext; rw [←rc,←rc,hij]
  have all (i : Fin n) : M.IsBase (r '' {l | P i l}) := by
    change M.IsBase (r '' Set.range (z i))
    rw [← Set.range_comp]
    exact replaceParallel (base i) (inj i) (fun _ => rg _) (fun j => (label i j).symm.trans (rc (z i j)).symm)
  have bases (i : Fin n) : (M.comap r).IsBase {l | P i l} := by
    refine comap_isBase_iff.mpr ⟨?_, ri.injOn, fun l _ => rg l⟩
    apply (all i).isBasis_of_subset (Set.image_preimage_subset _ _)
    exact Set.image_mono (fun l _ => rg l)
  have nz : Fintype.card U = (classes M B).ncard := by
    rw [Fintype.card_congr e,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let q := Fintype.card U - n
  let i₀ : Fin n := ⟨0,hn⟩
  have bound := num_bound (P i₀)
  rw [rows] at bound
  have eq : Fintype.card U = n+q := by unfold q; omega
  have low : a*q ≤ n := by
    rw [← nz,eq,mul_add,add_mul,one_mul] at few
    omega
  obtain ⟨f,hf,hb,fi,fj⟩ := solve q low (M.comap r) P bases rows
    (fun l => by obtain ⟨i,j,h⟩ := used l; exact ⟨i,j,h⟩)
    eq
  have back (i j : Fin n) : ∃ k, z i k = f i j := by
    have he : f i j ∈ Set.range (f i) := ⟨j,rfl⟩
    rw [hf] at he
    exact he
  choose g hg using back
  have gi (i : Fin n) : Function.Injective (g i) := by
    intro j k he; apply fi i; rw [← hg,← hg,he]
  refine ⟨fun i => Equiv.ofBijective (g i) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨gi i,rfl⟩),?_⟩
  intro j
  have good := (comap_isBase_iff.mp (hb j)).1.isBase_of_isBase_subset
    (all i₀) (Set.image_mono (fun l _ => rg l))
  rw [← Set.range_comp] at good
  apply replaceParallel good (ri.comp (fj j)) (fun i => (base i).subset_ground ⟨g i j,rfl⟩)
  intro i
  change M.closure {r (f i j)} = M.closure {B i (g i j)}
  rw [rc,←hg,label]

/-- Conditional form of Theorem 1.1 on the original elements. Each row
is specified by a listing without repetition. The conclusion gives the
actual row permutations, with each resulting column a basis of M. -/
theorem smallExcess (place : Placement) (external : TriangleThreshold N₀)
    (M : Matroid E) (B : Fin n → Fin n → E)
    (hn : 0 < n) (large : 2*N₀ ≤ n)
    (base : ∀ i, M.IsBase (Set.range (B i))) (inj : ∀ i, Function.Injective (B i))
    (few : 50*(classes M B).ncard ≤ 51*n) :
    ∃ σ : Fin n → Equiv.Perm (Fin n),
      ∀ j, M.IsBase (Set.range (fun i => B i (σ i j))) := by
  apply liftGrid (a := 50) _ M B hn base inj few
  intro q hq Z _ N P hP size used hz
  exact labelGrid place external N P hn large hP size used hz hq

end RotaSmallExcess
