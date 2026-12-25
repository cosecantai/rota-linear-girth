module
public import RotaHighGirth.EInstallation
public import RotaHighGirth.ELightSafe

/-! In the light phase each adjusted pair of columns jointly preserves
the number of distinct labels. The pair containing the duplicate gains
at least one, even if an alternating path ends at a repeated label. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h a : ℕ} {B : Fin n → Finset E}
  {O G V : Grid n E} {L : Fin n → Finset (Fin n)}
  {X i D P F K U Q S j t r : Fin n}

private theorem totalGain (T : Finset (Fin n))
    (off : ∀ j ∉ T, V j = G j)
    (gain : (∑ j ∈ T, (labels (G j)).card) < ∑ j ∈ T, (labels (V j)).card) :
    value (fun _ => True) G < value (fun _ => True) V := by
  simp only [value,filter_true]
  rw [← sum_add_sum_compl T,← sum_add_sum_compl T (fun j => (cols V j).card)]
  apply add_lt_add_of_lt_of_le gain
  exact le_of_eq (sum_congr rfl fun j m => by unfold cols; rw [off j (mem_compl.mp m)])

private theorem duplicates (dup : ∃ r, r ≠ i ∧ G X i = G X r) : 1+1 ≤ copies (G X) (G X i) := by
  obtain ⟨r,ne,e⟩ := dup
  by_contra! bad
  exact ne ((copies_le ..).mp (by omega : copies (G X) (G X i) ≤ 1) r i e.symm rfl)

private theorem ownCopy (G : Grid n E) (X i : Fin n) : 0+1 ≤ copies (G X) (G X i) :=
  (copies_pos ..).mpr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

private theorem directGain (bases : ∀ i, (B i).card = n) (pg : Installed B G O L h)
    (hp : HeavyProper B G h) (dup : ∃ r, r ≠ i ∧ G X i = G X r)
    (dx : D ≠ X) (px : P ≠ X) (pd : P ≠ D) (miss : G X i ∉ cols G D)
    (m : DirectResult L G V a X X D P i) :
    Installed B V O L h ∧ HeavyProper B V h ∧ cells G V ≤ 12+6*a ∧
      value (fun _ => True) G < value (fun _ => True) V := by
  obtain ⟨sx,sp,pair⟩ := m.donor.safe (hp X) (hp P) 1 le_rfl (duplicates dup)
  obtain ⟨sd,last⟩ := m.endCol.safe (hp D) miss
  have off : ∀ j ∉ ({P,D,X} : Finset _), V j = G j := by
    intro j out
    apply m.off
    simp at out ⊢
    tauto
  have proper : HeavyProper B V h := by
    intro j
    by_cases mem : j ∈ ({P,D,X} : Finset _)
    · simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl
      · exact sp
      · exact sd
      exact sx
    rw [off j mem]
    exact hp j
  refine ⟨proper.installed bases (fun r => (m.edit.rows r).trans (pg.rows r))
    (fun c _ u => (m.edit.locked c u).trans (pg.keeps c u)),proper,m.edit.cost,
    totalGain _ off ?_⟩
  simp [sum_insert,dx,px,pd]
  omega

set_option maxHeartbeats 800000 in
private theorem chainGain (bases : ∀ i, (B i).card = n) (pg : Installed B G O L h)
    (hp : HeavyProper B G h) (dup : ∃ r, r ≠ i ∧ G X i = G X r)
    (dx : D ≠ X) (miss : G X i ∉ cols G D)
    (ch : Chain B G L a h (insert D {X}) ∅ (G D i) i j X X D F K U P Q S t r)
    (m : ChainResult L G V a X X D F K U P Q S i j t r) :
    Installed B V O L h ∧ HeavyProper B V h ∧ cells G V ≤ 12+6*a ∧
      value (fun _ => True) G < value (fun _ => True) V := by
  obtain ⟨sx,sp,xp⟩ := m.donor.safe (hp X) (hp P) 1 le_rfl (duplicates dup)
  obtain ⟨sf,sq,fq⟩ := m.first.safe (hp F) (hp Q) 0 (by decide) (ownCopy ..)
  obtain ⟨sk,ss,ks⟩ := m.middle.safe (hp K) (hp S) 0 (by decide) (ownCopy ..)
  obtain ⟨su,gu⟩ := m.last.safe (hp U) ch.absent
  obtain ⟨sd,gd⟩ := m.endCol.safe (hp D) (by rw [ite_self]; exact miss)
  let T : Finset (Fin n) := {S,Q,P,U,F,K,D,X}
  have off : ∀ c ∉ T, V c = G c := by
    intro c out
    apply m.off
    simp only [T,mem_insert,mem_singleton,not_or] at out ⊢
    tauto
  have proper : HeavyProper B V h := by
    intro c
    by_cases mem : c ∈ T
    · simp only [T,mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ss
      · exact sq
      · exact sp
      · exact su
      · exact sf
      · exact sk
      · exact sd
      exact sx
    rw [off c mem]
    exact hp c
  refine ⟨proper.installed bases (fun w => (m.edit.rows w).trans (pg.rows w))
    (fun c _ u => (m.edit.locked c u).trans (pg.keeps c u)),proper,m.edit.cost,
    totalGain T off ?_⟩
  have sx' := ch.s
  have qx := ch.q
  have px := ch.p
  have ux := ch.u
  have fx : F ∉ insert K (insert D ({X} : Finset _)) := by rw [mem_insert,not_or]; exact ⟨ch.relay.FK,ch.f⟩
  have kx := ch.k
  simp only [T,sum_insert sx',sum_insert qx,sum_insert px,sum_insert ux,sum_insert fx,
    sum_insert kx,sum_insert (show D ∉ ({X} : Finset _) by exact mt mem_singleton.mp dx),sum_singleton]
  omega

theorem improveLight : LightImprovement B O L a h := by
  rintro G X i ⟨D,F,K,U,P,Q,S⟩ bases free dup pg hp ok
  have lt : light B h (G X i) := by
    by_contra hot
    obtain ⟨r,ne,e⟩ := dup
    exact ne (hp X i r hot e).symm
  rcases ok with ⟨no,_⟩|⟨_,dz,fd,miss,opt⟩
  · exact False.elim (no lt)
  have dx : D ≠ X := mt mem_singleton.mpr dz
  rcases opt with ⟨pz,_,test⟩|⟨_,j,t,r,ne,fj,eq,ch⟩
  · simp only [mem_insert,mem_singleton,not_or] at pz
    obtain ⟨V,m⟩ := directResult free free fd dx dx pz.2 pz.2 pz.1 test
    exact ⟨V,directGain bases pg hp dup dx pz.2 pz.1 miss m⟩
  obtain ⟨V,m⟩ := chainResult ch free free (by simp) (by simp) (by simp) dx
    (.inr ⟨dx,ne,fd,fj,rfl,eq⟩)
  exact ⟨V,chainGain bases pg hp dup dx miss ch m⟩

end RotaHighGirth.Growing.ESpread
