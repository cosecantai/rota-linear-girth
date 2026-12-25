module

public import RotaHighGirth.GrowingLocal
public import RotaHighGirth.GrowingDistance

/-!
# Balancing heavy memberships without disturbing reserved columns or locks

A path exchange transports one heavy membership. At most two columns'
worth of locks spoil candidate paths. The remaining exchanges yield
a balanced reference grid. The distance from this grid then controls
the number of atypical columns.
-/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset
variable {E : Type*} [DecidableEq E] {n k h R : ℕ} {B : Fin n → Finset E}
variable {G G₀ : Fin n → Fin n → E} {u v : Fin n} {L : Fin n → Finset (Fin n)}
variable {S : Finset (Fin n)} {H : Finset E}

/-- A surplus larger than the lock budget forces a usable path carrying
a heavy label towards a column that misses it. -/
theorem heavyPath (pg : Proper B G) (lock : ∀ j, (L j).card ≤ k)
    (gap : (H \ cols G u).card + 2*k < (H \ cols G v).card) :
    ∃ x y P, Path (G u) (G v) P x y ∧ Disjoint P (L u ∪ L v) ∧ x ∈ H ∧ y ∉ H := by
  obtain ⟨f,P,path,inj,disj⟩ := paths (pg.injective u) (pg.injective v)
  let I := (H \ cols G v).filter fun x => x ∈ cols G u
  let J := I.filter fun x => Disjoint (P x) (L u ∪ L v)
  have sub : I ⊆ cols G u \ cols G v := by
    intro x hx
    obtain ⟨hs,hu⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hu,(mem_sdiff.mp hs).2⟩
  have dj : (I : Set E).PairwiseDisjoint P := fun _ a _ b ne => disj (sub a) (sub b) ne
  have count : I.card ≤ J.card + (L u ∪ L v).card := unlockedCount dj _
  by_contra! no
  have image : J.image f ⊆ (H \ cols G u).filter (fun y => y ∈ cols G v) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,ok⟩ := mem_filter.mp hx
    have p := path x (sub hi)
    have heavy := (mem_sdiff.mp (mem_filter.mp hi).1).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨no _ _ _ p ok heavy,p.right⟩,
      (mem_sdiff.mp p.symm.mem).1⟩
  have jcount := card_le_card image
  rw [card_image_iff.mpr (inj.mono (coe_subset.mpr ((filter_subset _ _).trans sub)))] at jcount
  have eq : ((H \ cols G v).filter fun x => x ∉ cols G u) =
      ((H \ cols G u).filter fun x => x ∉ cols G v) := by
    ext x
    simp [and_assoc,and_comm,and_left_comm]
  have whole := card_filter_add_card_filter_not (s := H \ cols G v) (fun x => x ∈ cols G u)
  rw [eq] at whole
  have part := card_filter_add_card_filter_not (s := H \ cols G u) (fun x => x ∈ cols G v)
  have := card_union_le (L u) (L v)
  have := lock u
  have := lock v
  change J.card ≤ _ at jcount
  unfold I at count
  omega

/-- Minimize squared omissions among the grids preserving both types of
fixed cells. The omission counts differ by at most 2k+1 outside S. -/
theorem balanceLocked (pg : Proper B G) (lock : ∀ j, (L j).card ≤ k)
    (S : Finset (Fin n)) (H : Finset E) :
    ∃ G₀, Proper B G₀ ∧ Keeps L G G₀ ∧ (∀ j ∈ S, G₀ j = G j) ∧
      ∀ u ∉ S, ∀ v ∉ S, (H \ cols G₀ v).card ≤ (H \ cols G₀ u).card + 2*k+1 := by
  classical
  let f := fun (X : Fin n → Fin n → E) j => (H \ cols X j).card
  let score := fun X => ∑ j, (f X j)^2
  have ex : ∃ a : ℕ, ∃ X, Proper B X ∧ Keeps L G X ∧
      (∀ j ∈ S, X j = G j) ∧ score X = a :=
    ⟨_,G,pg,fun _ _ _ => rfl,fun _ _ => rfl,rfl⟩
  obtain ⟨X,px,keep,fixed,low⟩ := Nat.find_spec ex
  refine ⟨X,px,keep,fixed,fun u hu v hv => ?_⟩
  by_contra! bad
  obtain ⟨x,y,P,path,free,hx,hy⟩ := heavyPath px lock (H := H) (u := u) (v := v) (by omega)
  let Y := move X u v P
  have optimal : score X ≤ score Y := by
    rw [low]
    refine Nat.find_min' ex ⟨Y,px.afterMove path,?_,?_,rfl⟩
    · intro j i hi
      refine Eq.trans ?_ (keep j hi)
      by_cases h : j = u ∨ j = v
      · apply moveOff free j
        rcases h with rfl|rfl
        · exact mem_union_left _ hi
        · exact mem_union_right _ hi
      rw [not_or] at h
      exact congrFun (moveOther h.1 h.2) i
    intro j hj
    exact (moveOther (fun h : j = u => hu (h ▸ hj)) (fun h : j = v => hv (h ▸ hj))).trans
      (fixed j hj)
  have a : f Y u = f X u + 1 := by
    have hin : x ∈ cols X u := (mem_sdiff.mp path.mem).1
    have eq : H \ cols Y u = insert x (H \ cols X u) := by
      rw [show cols Y u = _ from px.moveFirst path]
      ext z
      by_cases h : z = x
      · subst z
        simp [hx,show x ≠ y by rintro rfl; contradiction]
      by_cases h' : z = y
      · subst z
        simp [hy,h]
      simp [h,h']
    unfold f
    rw [eq,card_insert_of_notMem (by simp [hin])]
  have b : f X v = f Y v + 1 := by
    have hin : x ∉ cols X v := path.left
    have eq : H \ cols X v = insert x (H \ cols Y v) := by
      rw [show cols Y v = _ from px.moveSecond path]
      ext z
      by_cases h : z = x
      · subst z
        simp [hx,hin]
      by_cases h' : z = y
      · subst z
        simp [hy,h]
      simp [h,h']
    unfold f
    rw [eq,card_insert_of_notMem (by rw [show cols Y v = _ from px.moveSecond path]; simp)]
  let other := fun Z => ∑ j ∈ (univ.erase u).erase v, (f Z j)^2
  have split (Z) : score Z = other Z + (f Z v)^2 + (f Z u)^2 := by
    unfold other score
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨path.distinct.symm,mem_univ _⟩),
      sum_erase_add _ _ (mem_univ _)]
  have same : other Y = other X := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
    dsimp [f,cols,Y]
    rw [moveOther (mem_erase.mp h₂).1 h₁]
  rw [split,split,same,a,b] at optimal
  have sep : f X u + 1 < f X v := by unfold f; omega
  nlinarith

/-- A set of labels each present in at least n−h input rows contributes
at most 2nh omissions, in any proper rearrangement of the rows. -/
theorem totalHeavyMisses (pg : Proper B G) (size : ∀ i, (B i).card = n)
    (heavy : ∀ e ∈ H, n ≤ freq B e + h) (small : 2*h ≤ n) (pos : 0 < n) :
    ∑ j, (H \ cols G j).card ≤ 2*n*h := by
  have cnt : H.card ≤ 2*n := by
    apply Nat.le_of_mul_le_mul_right _ pos
    have low : H.card*n ≤ 2 * ∑ e ∈ H, freq B e := by
      rw [mul_sum,← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro e he
      have := heavy e he
      omega
    have high : ∑ e ∈ H, freq B e ≤ n*n := by
      unfold freq
      rw [countEdges]
      have le (i : Fin n) : (H.filter fun e => e ∈ B i).card ≤ n := by
        rw [filter_mem_eq_inter,← size i]
        exact card_le_card inter_subset_right
      simpa using sum_le_sum (s := univ) (fun i _ => le i)
    rw [mul_assoc]
    exact low.trans (Nat.mul_le_mul_left _ high)
  have heq (j : Fin n) : H \ cols G j = H.filter (fun e => e ∉ cols G j) := by
    ext
    simp
  simp_rw [heq]
  rw [countEdges]
  have le (e : E) (he : e ∈ H) :
      (univ.filter fun j => e ∉ cols G j).card ≤ h := by
    have ht := card_filter_add_card_filter_not (s := univ) (fun j => e ∈ cols G j)
    rw [card_univ,Fintype.card_fin] at ht
    have hm := pg.frequency size e
    have hf := heavy e he
    unfold freq at hm hf
    omega
  exact (sum_le_sum le).trans (by simpa using Nat.mul_le_mul_right h cnt)

/-- A reference grid for the large-spread local search. It keeps every
reserved column and every locked cell, and misses at most 4h heavy labels
in each of its other columns. -/
theorem balanceHeavy (pg : Proper B G) (size : ∀ i, (B i).card = n)
    (lock : ∀ j, (L j).card ≤ k) (S : Finset (Fin n)) (H : Finset E)
    (heavy : ∀ e ∈ H, n ≤ freq B e + h) (small : 2*h ≤ n)
    (few : 4*S.card ≤ n) (slack : 2*k+1 ≤ h) :
    ∃ G₀, Proper B G₀ ∧ Keeps L G G₀ ∧ (∀ j ∈ S, G₀ j = G j) ∧
      ∀ j ∉ S, (H \ cols G₀ j).card ≤ 4*h := by
  obtain ⟨X,px,frozen,fixed,gap⟩ := balanceLocked pg lock S H
  refine ⟨X,px,frozen,fixed,fun j hj => ?_⟩
  by_contra! bad
  have lo : (n-S.card)*(3*h) ≤ 2*n*h := by
    have eq : Sᶜ.card = n-S.card := by rw [card_compl,Fintype.card_fin]
    rw [← eq,← Nat.nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ l ∈ Sᶜ, (H \ cols X l).card) ?_
      ((sum_le_sum_of_subset (subset_univ _)).trans (totalHeavyMisses px size heavy small (by omega)))
    apply sum_le_sum
    intro l hl
    have := gap l (mem_compl.mp hl) j hj
    omega
  rw [← mul_assoc] at lo
  have gt : 2*n < (n-S.card)*3 := by omega
  exact lo.not_gt (Nat.mul_lt_mul_of_pos_right gt (by omega))

/-- Outside the reserved set every atypical column has gained more than
6h new memberships. This follows by exchanging the two differences of
the equally sized columns. -/
theorem atypicalBound (pg₀ : Proper B G₀) (pg : Proper B G)
    (good : ∀ j ∉ S, (H \ cols G₀ j).card ≤ 4*h) (pos : 0 < h) :
    (univ.filter fun j => 10*h < (H \ cols G j).card).card ≤
      S.card + distance G₀ G / (6*h) := by
  let A := univ.filter fun j => 10*h < (H \ cols G j).card
  have low (j : Fin n) (hj : j ∈ A \ S) :
      6*h ≤ (cols G j \ cols G₀ j).card := by
    obtain ⟨bad,out⟩ := mem_sdiff.mp hj
    have inc : H \ cols G j ⊆ (H \ cols G₀ j) ∪ (cols G₀ j \ cols G j) := by
      intro x hx
      obtain ⟨hh,absent⟩ := mem_sdiff.mp hx
      by_cases h₀ : x ∈ cols G₀ j
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h₀,absent⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hh,h₀⟩)
    have le := (card_le_card inc).trans (card_union_le _ _)
    rw [card_sdiff_comm ((pg₀.size j).trans (pg.size j).symm)] at le
    have := good j out
    have := (mem_filter.mp bad).2
    omega
  have cnt : (A \ S).card ≤ distance G₀ G / (6*h) := by
    rw [Nat.le_div_iff_mul_le (by omega),← Nat.nsmul_eq_mul,← sum_const]
    exact (sum_le_sum low).trans (sum_le_sum_of_subset (subset_univ _))
  have le := card_le_card_sdiff_add_card (s := A) (t := S)
  change A.card ≤ _
  omega

/-- The large-spread numerical hypotheses put fewer than R/100 columns
above the typicality threshold. -/
theorem atypicalFew (pg₀ : Proper B G₀) (pg : Proper B G)
    (good : ∀ j ∉ S, (H \ cols G₀ j).card ≤ 4*h)
    (close : distance G₀ G ≤ 50*k*n)
    (few : S.card ≤ h) (pos : 0 < h) (lo : 1000*h ≤ R) (hi : R ≤ 2000*h)
    (scale : 100000000*k*n ≤ R^2) :
    100*(univ.filter fun j => 10*h < (H \ cols G j).card).card < R := by
  have sqle : R^2 ≤ 4000000*(h*h) := by
    exact (Nat.pow_le_pow_left hi 2).trans_eq (by rw [mul_pow,sq h]; rfl)
  have upper : distance G₀ G ≤ h*(6*h) := by
    have step := scale.trans sqle
    rw [mul_assoc] at step close
    rw [show h*(6*h) = 6*(h*h) by ac_rfl]
    omega
  have bound : distance G₀ G / (6*h) ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 6*h)
    exact (Nat.div_mul_le_self _ _).trans upper
  have := atypicalBound pg₀ pg good pos
  omega

end RotaHighGirth.Growing
