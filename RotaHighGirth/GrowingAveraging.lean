module

public import RotaHighGirth.GrowingDecoder
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Short certificates for the permission tests

First average the number of changes from a row to the column flats.
Then choose a distinguished column to keep both correction lists short.
All costs are integral, so the two averages incur no rounding losses.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular
variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
variable {ρ : Finset E → ℕ} {P Q : Fin n → Finset E} {V : Finset E}

/-- The row, distinguished column, deletions and additions. -/
abbrev Front (n : ℕ) (E : Type*) :=
  (Fin n × Fin n) × ((Fin n → Finset E) × (Fin n → Finset E))

/-- The two basis deletions and the three occurrence lists Γ, W and O \ W. -/
abbrev Back (E : Type*) :=
  (Finset E × Finset E) × (Finset E × (Finset E × Finset E))

abbrev Code (n : ℕ) (E : Type*) := Front n E × Back E

omit [DecidableEq E] [Fintype E] in
def edits (L : Fin n → Finset E) : ℕ := 3 * ∑ j, (L j).card

omit [DecidableEq E] [Fintype E] in
def frontCost (f : Front n E) : ℕ := 2 + (edits f.2.1 + edits f.2.2)

omit [DecidableEq E] [Fintype E] in
def backCost (r : Back E) : ℕ :=
  (r.1.1.card + r.1.2.card) + (2*r.2.1.card + (2*r.2.2.1.card + 2*r.2.2.2.card))

omit [DecidableEq E] [Fintype E] in
def cost (c : Code n E) := frontCost c.1 + backCost c.2

/-- Both basis lists can be read from small sets. The second list is
drawn from a set of size at most 2n. -/
def backs (Q : Fin n → Finset E) (f : Front n E) : Finset (Back E) :=
  ((Q f.1.1).powerset ×ˢ (Q f.1.1 ∪ f.2.2 f.1.2).powerset) ×ˢ
    (univ ×ˢ (univ ×ˢ univ))

def valid (f : Front n E) : Prop :=
  (f.2.2 f.1.2).card ≤ n

/-- Every possible code for the prescribed rows, independent of permissions. -/
noncomputable def codes (Q : Fin n → Finset E) : Finset (Code n E) := by
  classical
  exact univ.filter fun c => valid c.1 ∧ c.2 ∈ backs Q c.1

/-- Recover the per-column exclusions whose simultaneous avoidance
is necessary for the encoded failure. -/
noncomputable def pattern (ρ : Finset E → ℕ) (β : Finset E → E → E)
    (Q : Fin n → Finset E) (c : Code n E) : Fin n → Finset E :=
  let f := c.1
  let r := c.2
  let sol := unpack ρ β (Q f.1.1) f.1.2 f.2.1 f.2.2 r.1.1 r.2.1
    (r.2.2.1 ∪ r.2.2.2) r.2.2.1 r.1.2
  fun j => sol.1 \ sol.2 j

omit [DecidableEq E] [Fintype E] in
def volume (X : Fin n → Finset E) := ∑ j, (X j).card

private theorem rowSum (part : Partition univ Q) (X : Finset E) :
    (∑ i, (Q i ∩ X).card) = X.card := by
  apply Partition.sum_card
  refine ⟨fun _ => inter_subset_right,?_⟩
  intro e he
  obtain ⟨i,hi,unique⟩ := part.2 e (mem_univ _)
  exact ⟨i,mem_inter.mpr ⟨hi,he⟩,fun j hj => unique j (mem_inter.mp hj).1⟩

/-- Count the two types of changes to one column, over all input rows. -/
private theorem oneColumn (part : Partition univ Q) (V F : Finset E)
    (D I : Fin n → Finset E) (r : ℕ) (del : ∀ i, D i = (Q i ∩ V) \ F)
    (size : ∀ i, ((Q i ∩ V) \ D i).card + (I i).card = r) :
    (∑ i, (D i).card) = (V \ F).card ∧
    (∑ i, (I i).card) + (V ∩ F).card = n*r := by
  have cut (i : Fin n) : D i = Q i ∩ (V \ F) := by
    rw [del]
    ext
    simp [and_assoc]
  have left (i : Fin n) : (Q i ∩ V) \ D i = Q i ∩ (V ∩ F) := by
    rw [del]
    ext
    simp only [mem_sdiff,mem_inter]
    tauto
  constructor
  · simp_rw [cut]
    exact rowSum part _
  rw [← rowSum part (V ∩ F), add_comm, ← sum_add_distrib,
    sum_const_nat (fun i _ => by rw [← left]; exact size i),card_univ,Fintype.card_fin]

/-- Sum the rank shortfall over all columns. -/
private theorem deficit (h : Violation ρ P V) (law : RankLaw ρ)
    (F : Fin n → Finset E) (flat : ∀ j, F j = cl ρ (V ∩ P j)) (g : Fin n → ℕ)
    (size : ∀ j, g j + (V ∩ F j).card = n*ρ (F j)) :
    (∑ j, g j) + n ≤ ∑ j, (V \ F j).card := by
  have per (j : Fin n) : g j + V.card = n*ρ (V ∩ P j) + (V \ F j).card := by
    have eq := size j
    rw [show ρ (F j) = ρ (V ∩ P j) by rw [flat,cl_rank law]] at eq
    have count := card_sdiff_add_card_eq_card (inter_subset_left : V ∩ F j ⊆ V)
    have same : V \ (V ∩ F j) = V \ F j := by ext; simp
    rw [same] at count
    omega
  have eq := sum_congr (s₁ := univ) rfl (fun j _ => per j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul,← mul_sum] at eq
  have := Nat.mul_le_mul_left n (show (∑ j, ρ (V ∩ P j)) + 1 ≤ V.card from h.bad)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

/-- Some term of an n-term sum does not exceed its average. -/
private theorem average (hn : 0 < n) (f : Fin n → ℕ) : ∃ i, n*f i ≤ ∑ j, f j := by
  obtain ⟨i,_,le⟩ := univ.exists_min_image f ⟨⟨0,hn⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  simpa using sum_le_sum le

/-- Arithmetic of the two averages. The three-unit saving absorbs the
cost of choices made in the later union bound. -/
private theorem combine {a d u v g o C : ℕ} (hn : 2 ≤ n) (av : n*a+n ≤ 2*C)
    (fav : n*(u+2*g+3*o) ≤ v+5*C-2*n) (few : v ≤ a) (enough : n ≤ C)
    (cost : d ≤ 2+3*a+(u+2*g+3*o)) : n*(d+3) ≤ 12*C := by
  have small : a ≤ C := by
    have := Nat.mul_le_mul_right a hn
    omega
  have upper : n*(d+3) ≤ n*5+3*(n*a)+n*(u+2*g+3*o) := by
    calc
      _ ≤ n*(5+3*a+(u+2*g+3*o)) := Nat.mul_le_mul_left n (by omega)
      _ = _ := by rw [Nat.mul_add,Nat.mul_add n 5,mul_left_comm n 3]
  rw [mul_comm n 5] at upper
  omega

/-- Average a row for the D,I lists and a column for the correction lists.
The code recovers exactly the exclusions of the original violation. -/
theorem Violation.short (h : Violation ρ P V) (hn : 2 ≤ n) (law : RankLaw ρ)
    (part : Partition univ Q) (rows : ∀ i, ρ (Q i) = (Q i).card)
    (full : ∀ i, ρ (Q i) = n) (rank : ρ univ = n)
    {β : Finset E → E → E} (maps : Coordinates ρ n β) :
    ∃ c ∈ codes Q, pattern ρ β Q c = (fun j => V \ cl ρ (V ∩ P j)) ∧
      n*(cost c+3) ≤ 12*volume (pattern ρ β Q c) := by
  classical
  let F := fun j => cl ρ (V ∩ P j)
  let D := fun i j => (Q i ∩ V) \ F j
  let o := fun j => (V \ F j).card
  choose I data recovers using fun i =>
    h.record law maps (Q i) (rows i) ((full i).trans rank.symm)
  let g := fun j => ∑ i, (I i j).card
  have col (j : Fin n) : (∑ i, (D i j).card) = o j ∧
      g j + (V ∩ F j).card = n*ρ (F j) :=
    oneColumn part V (F j) (fun i => D i j) (fun i => I i j) _ (fun _ => rfl)
      (fun i => (data i j).2.2)
  have deficitSum : (∑ j, g j) + n ≤ ∑ j, o j :=
    deficit h law F (fun _ => rfl) g (fun j => (col j).2)
  have changes : (∑ i, ∑ j, (D i j).card) = ∑ j, o j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (col j).1
  have pos : 0 < n := by omega
  obtain ⟨i,price⟩ := average pos
    (fun i => (∑ j, (D i j).card) + ∑ j, (I i j).card)
  rw [sum_add_distrib, changes, sum_comm (f := fun i j => (I i j).card)] at price
  change _ ≤ (∑ j, o j) + ∑ j, g j at price
  obtain ⟨ell,repair⟩ := average pos (fun j => (I i j).card + 2*g j + 3*o j)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at repair
  obtain ⟨Z₀,z₀,z₀cost,Γ,holes,W,w,Z,z,zcost,correct⟩ := recovers i ell
  let O := V \ F ell
  let f : Front n E := ((i,ell),D i,I i)
  let r : Back E := ((Z₀,Z),Γ,W,O \ W)
  let c : Code n E := (f,r)
  have compressed : Γ.card = g ell := by
    have := (col ell).2
    change Γ.card + (V ∩ F ell).card = n*ρ (F ell) at holes
    omega
  have recovered : pattern ρ β Q c = fun j => V \ F j := by
    have eq : unpack ρ β (Q i) ell (D i) (I i) Z₀ Γ O W Z = (V,F) := correct
    change (fun j => (unpack ρ β (Q i) ell (D i) (I i) Z₀ Γ (W ∪ O \ W) W Z).1 \
      (unpack ρ β (Q i) ell (D i) (I i) Z₀ Γ (W ∪ O \ W) W Z).2 j) = _
    rw [union_sdiff_of_subset w,eq]
  have validF : valid f := by
    have bound := law.mono (subset_univ (F ell))
    have size := (data i ell).2.2
    change _ + (I i ell).card = ρ (F ell) at size
    change (I i ell).card ≤ n
    omega
  have validR : r ∈ backs Q f := by
    have sub : Z ⊆ Q i ∪ I i ell := z.trans (union_subset_union sdiff_subset Subset.rfl)
    simp [backs,r,f,sub,z₀]
  refine ⟨c,mem_filter.mpr ⟨mem_univ _,validF,validR⟩,recovered,?_⟩
  rw [recovered]
  change n*(cost c+3) ≤ 12*∑ j, o j
  have cap : W.card + (O \ W).card = o ell := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card w
  apply combine (a := (∑ j, (D i j).card) + ∑ j, (I i j).card)
    (u := (I i ell).card) (v := ∑ j, (I i j).card) (g := g ell) (o := o ell) hn
  · omega
  · omega
  · omega
  · omega
  · simp only [cost,c,frontCost,backCost,r,f,edits]
    omega

end RotaHighGirth.Growing.Permission
