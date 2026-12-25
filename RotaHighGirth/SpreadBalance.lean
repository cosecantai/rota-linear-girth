module

public import RotaHighGirth.SpreadReserve
public import RotaHighGirth.Moves

/-! Balance the omissions of heavy labels outside the reserved columns. -/
@[expose] public section
open Finset
open scoped Classical
namespace RotaHighGirth.Reserve

variable {E : Type*} [DecidableEq E] {n h : ℕ} {B : Fin n → Finset E}
variable {G : Fin n → Fin n → E} {D : Finset (Fin n)}

def heavy (B : Fin n → Finset E) (h : ℕ) :=
  (univ.biUnion B).filter fun e => n < freq B e + h

theorem heavy_count (p : Parameters B h) (size : ∀ i, (B i).card = n) :
    (heavy B h).card ≤ 2*n := by
  let Z := heavy B h
  have hh := p.big
  have hs := p.small
  have hn : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_right _ hn
  have low : Z.card*n ≤ 2 * ∑ e ∈ Z, freq B e := by
    rw [mul_sum,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e he
    have := (mem_filter.mp he).2
    omega
  have high : ∑ e ∈ Z, freq B e ≤ n*n := by
    unfold freq
    rw [countEdges]
    have le (i : Fin n) : (Z.filter fun e => e ∈ B i).card ≤ n := by
      rw [filter_mem_eq_inter,← size i]
      exact card_le_card inter_subset_right
    simpa using sum_le_sum (s := univ) (fun i _ => le i)
  rw [mul_assoc]
  exact low.trans (Nat.mul_le_mul_left _ high)

theorem total_missed (p : Parameters B h) (size : ∀ i, (B i).card = n) (pg : Proper B G) :
    ∑ j, (heavy B h \ cols G j).card ≤ 2*n*h := by
  let Z := heavy B h
  have heq (j : Fin n) : heavy B h \ cols G j = Z.filter (fun e => e ∉ cols G j) := by
    ext; simp [Z]
  simp_rw [heq]
  rw [countEdges]
  have le (e : E) (he : e ∈ Z) :
      (univ.filter fun j => e ∉ cols G j).card ≤ h := by
    have ht := card_filter_add_card_filter_not (s := univ) (fun j => e ∈ cols G j)
    rw [card_univ,Fintype.card_fin] at ht
    have hm := pg.frequency size e
    unfold freq at hm
    have : n < freq B e + h := (mem_filter.mp he).2
    unfold freq at this
    omega
  exact (sum_le_sum le).trans (by simpa using Nat.mul_le_mul_right h (heavy_count p size))

/-- A heavy surplus forces an alternating path with a heavy source
and a non-heavy destination. -/
theorem exchange (pg : Proper B G) (Z : Finset E) {u v : Fin n}
    (hs : (Z \ cols G u).card < (Z \ cols G v).card) :
    ∃ x y S, Path (G u) (G v) S x y ∧ x ∈ Z ∧ y ∉ Z := by
  obtain ⟨f,P,path,inj,_⟩ := paths (pg.injective u) (pg.injective v)
  by_contra! no
  let A := cols G u
  let C := cols G v
  let g := fun x => if x ∈ A then f x else x
  have hinj : Set.InjOn g (Z \ C : Finset E) := by
    intro x hx y hy
    have hx' := (mem_sdiff.mp hx).2
    have hy' := (mem_sdiff.mp hy).2
    unfold g
    split <;> split
    · rename_i a b; exact inj (mem_sdiff.mpr ⟨a,hx'⟩) (mem_sdiff.mpr ⟨b,hy'⟩)
    · rename_i a _
      intro h
      exact False.elim (hy' (h ▸ (mem_sdiff.mp (path x (mem_sdiff.mpr ⟨a,hx'⟩)).symm.mem).1))
    · rename_i _ b
      intro h
      exact False.elim (hx' (h.symm ▸ (mem_sdiff.mp (path y (mem_sdiff.mpr ⟨b,hy'⟩)).symm.mem).1))
    · exact id
  have hsub : (Z \ C).image g ⊆ Z \ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hz,hc⟩ := mem_sdiff.mp hx
    unfold g
    split
    · rename_i a
      have hp := path x (mem_sdiff.mpr ⟨a,hc⟩)
      exact mem_sdiff.mpr ⟨no _ _ _ hp hz,hp.right⟩
    · rename_i a;exact mem_sdiff.mpr ⟨hz,a⟩
  exact hs.not_ge ((card_image_iff.mpr hinj).symm.trans_le (card_le_card hsub))

theorem balance (pg : Proper B G) (D : Finset (Fin n)) (Z : Finset E) :
    ∃ H, Proper B H ∧ (∀ j ∈ D, H j = G j) ∧
      ∀ u ∉ D, ∀ v ∉ D, (Z \ cols H v).card ≤ (Z \ cols H u).card + 1 := by
  let f := fun (H : Fin n → Fin n → E) j => (Z \ cols H j).card
  let cost' := fun H => ∑ j, (f H j)^2
  have ex : ∃ k : ℕ, ∃ H, Proper B H ∧ (∀ j ∈ D, H j = G j) ∧ cost' H = k :=
    ⟨_,G,pg,fun _ _ => rfl,rfl⟩
  obtain ⟨H,ph,hD,hmin⟩ := Nat.find_spec ex
  refine ⟨H,ph,hD,fun u hu v hv => ?_⟩
  by_contra! bad
  obtain ⟨x,y,S,p,hx,hy⟩ := exchange ph Z (u := u) (v := v) (by omega)
  let K := move H u v S
  have hk : cost' H ≤ cost' K := by
    rw [hmin]
    refine Nat.find_min' ex ⟨K,ph.afterMove p,fun j hj => ?_,rfl⟩
    exact (moveOther (fun h : j = u => hu (h ▸ hj)) (fun h : j = v => hv (h ▸ hj))).trans (hD j hj)
  have a : f K u = f H u + 1 := by
    have hin : x ∈ cols H u := (mem_sdiff.mp p.mem).1
    have eq : Z \ cols K u = insert x (Z \ cols H u) := by
      rw [show cols K u = _ from ph.moveFirst p]
      ext z
      by_cases h : z = x
      · subst z; simp [hx,show x ≠ y by rintro rfl;contradiction]
      by_cases h' : z = y
      · subst z;simp [hy,h]
      simp [h,h']
    unfold f
    rw [eq,card_insert_of_notMem (by simp [hin])]
  have b : f H v = f K v + 1 := by
    have hin : x ∉ cols H v := p.left
    have eq : Z \ cols H v = insert x (Z \ cols K v) := by
      rw [show cols K v = _ from ph.moveSecond p]
      ext z
      by_cases h : z = x
      · subst z; simp [hx,hin]
      by_cases h' : z = y
      · subst z;simp [hy,h]
      simp [h,h']
    unfold f
    rw [eq,card_insert_of_notMem (by rw [show cols K v = _ from ph.moveSecond p];simp)]
  let other := fun H => ∑ j ∈ (univ.erase u).erase v, (f H j)^2
  have eq (H) : cost' H = other H + (f H v)^2 + (f H u)^2 := by
    unfold other cost'
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨p.distinct.symm,mem_univ _⟩),
      sum_erase_add _ _ (mem_univ _)]
  have same : other K = other H := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
    dsimp [f,cols,K]
    rw [moveOther (mem_erase.mp h₂).1 h₁]
  rw [eq,eq,same,a,b] at hk
  change f H u + 1 < f H v at bad
  nlinarith


theorem balanced_missing (p : Parameters B h) (size : ∀ i, (B i).card = n)
    (pg : Proper B G) (hD : D.card = h)
    (bal : ∀ u ∉ D, ∀ v ∉ D, (heavy B h \ cols G v).card ≤ (heavy B h \ cols G u).card + 1)
    (j : Fin n) (hj : j ∉ D) : (heavy B h \ cols G j).card ≤ 4*h := by
  by_contra! bad
  have lo : (n-h)*(4*h) ≤ 2*n*h := by
    have he : Dᶜ.card = n-h := by rw [card_compl,Fintype.card_fin,hD]
    rw [← he,← Nat.nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ l ∈ Dᶜ, (heavy B h \ cols G l).card) ?_
      ((sum_le_sum_of_subset (subset_univ _)).trans (total_missed p size pg))
    apply sum_le_sum
    intro l hl
    have := bal l (mem_compl.mp hl) j hj
    omega
  have hh := p.big
  have hs := p.small
  have hnn := Nat.sub_add_cancel (show h ≤ n by omega)
  nlinarith [Nat.mul_le_mul_right h hs, Nat.mul_pos (show 0 < h by omega) (show 0 < h by omega),
    congrArg (· * h) hnn]

theorem prepare (p : Parameters B h) (size : ∀ i, (B i).card = n) :
    ∃ (G : Fin n → Fin n → E) (D : Finset (Fin n)), Proper B G ∧ D.card = h ∧
      (∀ j ∉ D, (heavy B h \ cols G j).card ≤ 4*h) ∧
      ∀ x y, 0 < freq B x → 0 < freq B y → freq B x + h ≤ n → freq B y + h ≤ n →
        h^3 ≤ 32*n^2 * (univ.filter fun j => x ∉ cols G j ∧ y ∉ cols G j).card := by
  obtain ⟨G,D,pg,hD,reserved⟩ := reserve p size
  obtain ⟨H,ph,fixed,bal⟩ := balance pg D (heavy B h)
  refine ⟨H,D,ph,hD,balanced_missing p size ph hD bal,?_⟩
  intro x y hx hy fx fy
  refine (reserved x y hx hy fx fy).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro j hj
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,by simpa only [cols,fixed j hj] using h⟩

end RotaHighGirth.Reserve
