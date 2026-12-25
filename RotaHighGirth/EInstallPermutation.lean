module
public import RotaHighGirth.EInstallSpec
public import RotaHighGirth.GrowingSwaps

/-! Permute the columns to avoid excessive overlap of the selected cells
with the original positions of any label. Minimize an exponential potential
and compare with all transpositions. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {T : Type*}

def collisions (a : Fin n → Fin n → Prop) (π : Equiv.Perm (Fin n)) :=
  (univ.filter fun i => a i (π i)).card

theorem transposeCost (a : Fin n → Fin n → Prop) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    2*2^collisions a ((Equiv.swap i j).trans π) +
      (if a i (π i) then 1 else 0)*2^collisions a π ≤
    2*2^collisions a π +
      ((if a i (π j) then 1 else 0) + (if a j (π i) then 1 else 0))*(8*2^collisions a π) := by
  let p := (Equiv.swap i j).trans π
  let A := univ.filter fun k => a k (p k)
  let B := univ.filter fun k => a k (π k)
  have same k (hk : k ∈ A) (ni : k ≠ i) (nj : k ≠ j) : k ∈ B := by
    have h := (mem_filter.mp hk).2
    simp only [p,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ni nj] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  have sub : A ⊆ insert i (insert j B) := by
    intro k hk
    simp only [mem_insert]
    exact or_iff_not_imp_left.mpr fun m => or_iff_not_imp_left.mpr (same k hk m)
  have cost : 2^A.card ≤ 4*2^B.card := by
    have h := card_le_card sub
    have u := card_insert_le i (insert j B)
    have v := card_insert_le j B
    rw [show 4*2^B.card = 2^(B.card+2) by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold collisions
  change 2*2^A.card + _*2^B.card ≤ 2*2^B.card + _*(8*2^B.card)
  by_cases h : a i (π j)
  · rw [ite_eq_left h]; split_ifs <;> omega
  rw [ite_eq_right h]
  by_cases g : a j (π i)
  · rw [ite_eq_left g]; split_ifs <;> omega
  rw [ite_eq_right g]
  have ni : i ∉ A := by
    intro m
    exact h (by simpa [p] using (mem_filter.mp m).2)
  have nj : j ∉ A := by
    intro m
    exact g (by simpa [p] using (mem_filter.mp m).2)
  have inc : A ⊆ B := fun k hk => same k hk (by rintro rfl; exact ni hk)
    (by rintro rfl; exact nj hk)
  by_cases hit : a i (π i)
  · have hlt := card_le_card (insert_subset (show i ∈ B from
      mem_filter.mpr ⟨mem_univ _,hit⟩) inc)
    rw [card_insert_of_notMem ni] at hlt
    have bd := Nat.pow_le_pow_right (show 0 < 2 by decide) hlt
    rw [pow_succ] at bd
    rw [ite_eq_left hit]
    omega
  rw [ite_eq_right hit]
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (card_le_card inc)
  omega

theorem transposeTotal (a : Fin n → Fin n → Prop) (π : Equiv.Perm (Fin n))
    (bound : ∀ i, (univ.filter fun j => a i j).card ≤ b) :
    (∑ i, ∑ j, 2*2^collisions a ((Equiv.swap i j).trans π)) + n*(collisions a π * 2^collisions a π) ≤
      n*(n*(2*2^collisions a π)) + n*(16*b*2^collisions a π) := by
  let v i j : ℕ := if a i (π j) then 1 else 0
  have cap : (∑ i, ∑ j, v i j) ≤ n*b := by
    have each i : (∑ j, v i j) ≤ b := by
      rw [← card_filter]
      apply le_trans _ (bound i)
      apply card_le_card_of_injOn π
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
      exact π.injective.injOn
    simpa using sum_le_sum (s:=univ) (fun i _ => each i)
  have out := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => transposeCost a π i j))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum,← sum_mul] at out
  have eq : (∑ i, v i i) = collisions a π := by simp only [collisions,card_filter,v]
  have rev : (∑ i, ∑ j, v j i) = (∑ i, ∑ j, v i j) := sum_comm
  unfold v at eq rev cap
  rw [eq,rev] at out
  simp only [← mul_sum]
  refine out.trans (Nat.add_le_add_left ?_ _)
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add cap cap)).trans_eq (by ring)

theorem avoidCollisions (S : Finset T) (a : T → Fin n → Fin n → Prop)
    (pos : 0 < n) (sparse : 64*b ≤ h) (size : 16*S.card*n < 2^(h/2))
    (bound : ∀ x ∈ S, ∀ i, (univ.filter fun j => a x i j).card ≤ b) :
    ∃ π : Equiv.Perm (Fin n), ∀ x ∈ S, collisions (a x) π ≤ h := by
  let w π := ∑ x ∈ S, 2*2^collisions (a x) π
  obtain ⟨π,_,minim⟩ := exists_min_image univ w univ_nonempty
  have lower : n*(n*w π) ≤ ∑ i, ∑ j, w ((Equiv.swap i j).trans π) := by
    simpa using sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
      (fun j _ => minim ((Equiv.swap i j).trans π) (mem_univ _)))
  let g x := collisions (a x) π
  have tot : ∑ x ∈ S, g x * 2^g x ≤ ∑ x ∈ S, 16*b*2^g x := by
    have out := sum_le_sum (s:=S) (fun x hx => transposeTotal (a x) π (bound x hx))
    simp only [sum_add_distrib,← mul_sum] at out
    have rev (f : T → Fin n → Fin n → ℕ) :
        (∑ x ∈ S, ∑ i, ∑ j, f x i j) = (∑ i, ∑ j, ∑ x ∈ S, f x i j) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    unfold w at lower
    rw [← rev] at lower
    simp only [← mul_sum] at lower
    unfold g
    simp only [← mul_sum]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left
      ((Nat.add_le_add_right lower _).trans out)) pos
  refine ⟨π,fun x hx => ?_⟩
  let s := 16*b*2^(h/2)
  have one (y : T) : 16*b*2^g y ≤ (g y - 16*b)*2^g y + s := by
    by_cases high : 32*b ≤ g y
    · exact (Nat.mul_le_mul_right _ (show 16*b ≤ g y - 16*b by omega)).trans
        (Nat.le_add_right _ _)
    exact le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (show g y ≤ h/2 by omega)))
  have aux (y : T) : 16*b*2^g y + (g y - 16*b)*2^g y ≤ g y*2^g y + s := by
    by_cases high : 16*b ≤ g y
    · rw [← add_mul,Nat.add_sub_of_le high]
      exact Nat.le_add_right _ _
    have := one y
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge high),zero_mul] at this ⊢
    omega
  have t := sum_le_sum (s:=S) (fun y _ => aux y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at t
  have u := Nat.le_of_add_le_add_left (t.trans (Nat.add_le_add_right tot _))
  by_contra! bad
  change h < g x at bad
  have v := (single_le_sum (f:=fun y => (g y - 16*b)*2^g y) (fun _ _ => Nat.zero_le _) hx).trans u
  have e : h ≤ n := by
    have hgn : g x ≤ n := by
      unfold g collisions
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have z : 2^h ≤ S.card*s := (Nat.pow_le_pow_right (by decide) bad.le).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < g x - 16*b)).trans v)
  have less : S.card*s < 2^h := calc
    _ = 16*S.card*b*2^(h/2) := by unfold s; ring
    _ < 2^(h/2)*2^(h/2) := Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : b ≤ n)) size) (by positivity)
    _ ≤ 2^h := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact less.not_ge z

theorem rowOne (row : ∀ i, univ.image (fun j => G j i) = B i)
    (bases : ∀ i, (B i).card = n) (i : Fin n) : Function.Injective (fun j => G j i) := by
  have inj := card_image_iff.mp
    (show (univ.image (fun j => G j i)).card = univ.card by rw [row,bases,card_univ,Fintype.card_fin])
  exact fun _ _ e => inj (mem_univ _) (mem_univ _) e

theorem samePredicate {p : Fin n → Prop} {d : DecidablePred p} {u : DecidablePred p} :
    (@Finset.filter _ p d univ).card ≤ (@Finset.filter _ p u univ).card := by
  rw [Subsingleton.elim d u]

theorem permutedGrid (bases : ∀ i, (B i).card = n) (init : Initial B G h l h l) (width : ∀ j, (L j).card ≤ b)
    (pos : 0 < n) (sparse : 64*b ≤ h) (size : 16*n^3 < 2^(h/2)) :
    ∃ V, Initial B V h l h l ∧ ∀ x, freq (fun j => (L j).image (V j)) x ≤ h := by
  let S := univ.biUnion (cols G)
  have small : S.card ≤ n*n := by
    exact card_biUnion_le.trans (by simp [init.proper.size])
  let a (x : E) (i j) := x ∈ (L i).image (G j)
  have bound (x : E) (_ : x ∈ S) (i) : (univ.filter fun j => a x i j).card ≤ b := by
    have sub : univ.filter (fun j => a x i j) ⊆
        (L i).biUnion fun r => univ.filter fun j => G j r = x := by
      intro j hj
      obtain ⟨r,hr,eq⟩ := mem_image.mp (mem_filter.mp hj).2
      exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    have one r : (univ.filter fun j => G j r = x).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      exact rowOne init.proper.rows bases r ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    simpa using (sum_le_sum (s:=L i) (fun r _ => one r)).trans
      (show ∑ _r ∈ L i, 1 ≤ b by simpa using width i)
  have sz : 16*S.card*n < 2^(h/2) :=
    lt_of_le_of_lt ((Nat.mul_le_mul_right n (Nat.mul_le_mul_left 16 small)).trans_eq
      (show 16*(n*n)*n = 16*n^3 by ring)) size
  obtain ⟨π,p⟩ := avoidCollisions S a pos sparse sz (by
    intro x hx i
    apply le_trans _ (bound x hx i)
    exact samePredicate)
  have perm (C : Finset (Fin n)) : (C.image π).card = C.card :=
    card_image_of_injective _ π.injective
  have onto : univ.image π = univ := image_univ_of_surjective π.surjective
  refine ⟨fun j => G (π j),⟨⟨fun j => init.proper.injective _,?_⟩,?_,?_⟩,?_⟩
  · intro i
    rw [← init.proper.rows i]
    have eq : (univ.image π).image (fun j => G j i) = univ.image (fun j => G (π j) i) := image_image
    rwa [onto,eq_comm] at eq
  · intro i x y hx hy
    refine (init.reserve i x y hx hy).trans ?_
    nth_rw 2 [← perm (univ.filter _)]
    apply card_le_card
    intro k hk
    obtain ⟨j,rfl⟩ := π.surjective k
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩,rfl⟩
  · intro R C r c
    have := init.mixing R (C.image π) r (c.trans_eq (perm C).symm)
    rwa [sum_image π.injective.injOn] at this
  intro x
  by_cases hx : x ∈ S
  · apply le_trans _ (p x hx)
    exact samePredicate
  have empty : (univ.filter fun j => a x j (π j)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨r,_,eq⟩ := mem_image.mp (mem_filter.mp hj).2
    exact hx (mem_biUnion.mpr ⟨π j,mem_univ _,mem_image.mpr ⟨r,mem_univ _,eq⟩⟩)
  apply le_trans _ (show (univ.filter fun j => a x j (π j)).card ≤ h by simp [empty])
  exact samePredicate

end RotaHighGirth.Growing.ESpread
