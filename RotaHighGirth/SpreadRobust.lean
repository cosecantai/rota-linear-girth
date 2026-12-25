module

public import RotaHighGirth.SpreadBalance
public import RotaHighGirth.Neighborhood

/-!
# Preserve the reservations through local optimization

Use a weighted objective to find a grid admitting no cost improvement
within twenty new column memberships. The weight bounds all subsequent
losses, including those in experiments made at such a grid.
-/
@[expose] public section
open Finset Matroid
open scoped Classical
namespace RotaHighGirth.Reserve

variable {E : Type*} [DecidableEq E] {n h : ℕ} {B : Fin n → Finset E}
variable {G H : Fin n → Fin n → E} {D : Finset (Fin n)} {M : Matroid E}

theorem optimize (M : Matroid E) (pg : Proper B G) :
    ∃ H, Local M B H 20 ∧ intrusion G H ≤ 105*n := by
  let obj := fun H => 21 * cost M H + intrusion G H
  have ex : ∃ k, ∃ H, Proper B H ∧ obj H = k := ⟨_,G,pg,rfl⟩
  obtain ⟨H,ph,hobj⟩ := Nat.find_spec ex
  have hmin (K) (pk : Proper B K) : obj H ≤ obj K :=
    hobj.trans_le (Nat.find_min' ex ⟨_,pk,rfl⟩)
  refine ⟨H,⟨ph,?_⟩,?_⟩
  · intro K pk hk
    have bound := hk.intrusion_le ph
    have := hmin K pk
    have htri := intrusion_triangle G H K
    unfold obj at *
    omega
  · have eq : intrusion G G = 0 := by simp [intrusion]
    have h := hmin G pg
    have bound : cost M G ≤ n*5 := by
      have hb (j : Fin n) (_ : j ∈ univ) : price M (cols G j) ≤ 5 := by
        unfold price
        split_ifs <;> decide
      simpa [cost] using sum_le_sum hb
    unfold obj at h
    omega

def atypical (B : Fin n → Finset E) (h : ℕ) (G : Fin n → Fin n → E) :=
  univ.filter fun j => 5*h < (heavy B h \ cols G j).card

theorem few_atypical (p : Parameters B h) (pg : Proper B G) (ph : Proper B H)
    (hD : D.card = h)
    (bal : ∀ j ∉ D, (heavy B h \ cols G j).card ≤ 4*h)
    (hd : intrusion G H ≤ 120*n) : (atypical B h H).card ≤ 2*h := by
  let T := atypical B h H \ D
  have loss (j : Fin n) (hj : j ∈ T) : h ≤ (cols H j \ cols G j).card := by
    obtain ⟨hj,hout⟩ := mem_sdiff.mp hj
    have bad := (mem_filter.mp hj).2
    have old := bal j hout
    have sub : heavy B h \ cols H j ⊆ (heavy B h \ cols G j) ∪ (cols G j \ cols H j) := by
      intro e he
      obtain ⟨he,hne⟩ := mem_sdiff.mp he
      by_cases hm : e ∈ cols G j
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hm,hne⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    have eq : (cols G j \ cols H j).card = (cols H j \ cols G j).card := by
      rw [card_sdiff,card_sdiff,pg.size,ph.size,inter_comm]
    omega
  have hm : T.card * h ≤ 120*n := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact (sum_le_sum loss).trans ((sum_le_sum_of_subset (subset_univ _)).trans hd)
  have hh := p.big
  have hs := p.small
  have hsq : 120*n ≤ h*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < h by omega)
    have hn := Nat.mul_le_mul_left n (show h ≤ n by omega)
    nlinarith only [cube p,hn,Nat.zero_le (n^2)]
  have le := Nat.le_of_mul_le_mul_right (hm.trans hsq) (show 0 < h by omega)
  have hsub : atypical B h H ⊆ T ∪ D := by
    intro j hj
    by_cases h : j ∈ D
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem Active_loss (F : Active M n) (A C : Finset E) :
    (F.missing A).card ≤ (F.missing C).card + (C \ A).card := by
  let T := F.missing A \ F.missing C
  let f := fun i => if i ∈ C then i else F.b i
  have pair (i : E) (hi : i ∈ T) : i ∈ F.I :=
    (mem_filter.mp (mem_sdiff.mp hi).1).1
  have hinj : Set.InjOn f T := by
    intro i hi j hj
    have h1 := pair i hi
    have h2 := pair j hj
    unfold f
    split <;> split
    · exact id
    · intro h
      exact False.elim ((mem_sdiff.mp (F.dst j h2)).2 (h ▸ (mem_sdiff.mp (F.src h1)).1))
    · intro h
      exact False.elim ((mem_sdiff.mp (F.dst i h1)).2 (h.symm ▸ (mem_sdiff.mp (F.src h2)).1))
    · exact F.inj h1 h2
  have hsub : T.image f ⊆ C \ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hi
    obtain ⟨hi,hia,hba⟩ := mem_filter.mp ha
    unfold f
    split
    · rename_i h;exact mem_sdiff.mpr ⟨h,hia⟩
    rename_i h
    exact mem_sdiff.mpr ⟨by_contra fun hn => hc (mem_filter.mpr ⟨hi,h,hn⟩),hba⟩
  have le := (card_image_iff.mpr hinj).symm.trans_le (card_le_card hsub)
  have hcover : F.missing A ⊆ F.missing C ∪ T := by
    intro x hx
    by_cases hm : x ∈ F.missing C
    · exact mem_union_left _ hm
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hm⟩)
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left le _))

def Light (B : Fin n → Finset E) (h : ℕ) (F : Active M n) :=
  ∀ x ∈ F.I, (0 < freq B x ∧ freq B x + h ≤ n) ∧
    (0 < freq B (F.b x) ∧ freq B (F.b x) + h ≤ n)

def Robust (M : Matroid E) (B : Fin n → Finset E) (h : ℕ) (G : Fin n → Fin n → E) : Prop :=
  ∀ H, Proper B H → intrusion G H ≤ 20 →
    (atypical B h H).card ≤ 2*h ∧
    ∀ F : Active M n, Light B h F →
      h^3 * F.I.card ≤ 32*n^2 * ((∑ j, (F.missing (cols H j)).card) + 120*n)

theorem robust (p : Parameters B h) (size : ∀ i, (B i).card = n) (M : Matroid E) :
    ∃ G, Local M B G 20 ∧ Robust M B h G := by
  obtain ⟨G,D,pg,hD,bal,joint⟩ := prepare p size
  obtain ⟨K,lk,hk⟩ := optimize M pg
  refine ⟨K,lk,fun H ph hkh => ?_⟩
  have hd : intrusion G H ≤ 120*n := by
    have := intrusion_triangle G K H
    have := p.small
    have := p.big
    omega
  refine ⟨few_atypical p pg ph hD bal hd,fun F light => ?_⟩
  have start : h^3 * F.I.card ≤ 32*n^2 * ∑ j, (F.missing (cols G j)).card := by
    unfold Active.missing
    rw [countEdges,mul_sum,mul_comm (h^3),← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨⟨p₁,h₁⟩,p₂,h₂⟩ := light i hi
    exact joint _ _ p₁ p₂ h₁ h₂
  apply start.trans
  apply Nat.mul_le_mul_left
  have rel := sum_le_sum (s := univ) (fun j _ => Active_loss F (cols G j) (cols H j))
  rw [sum_add_distrib] at rel
  exact rel.trans (Nat.add_le_add_left hd _)

end RotaHighGirth.Reserve
