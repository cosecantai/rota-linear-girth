module
public import RotaHighGirth.LossImprove

/-! Execute the path by swaps of free occurrences in one row. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

variable {D G : Finset E} {i s : Fin n} {W : Finset (Fin n)} {t' : ℕ}

def stable (A : Fin n → Finset E) (π : Equiv.Perm E) :=
  ∀ i z, π z ∈ A i ↔ z ∈ A i

def applied (π : Equiv.Perm E) (C : Fin n → Finset E) (j : Fin n) := (C j).image π

theorem Arena.stableSwap (h : Arena M U k A C F row) (xf : x ∈ F j)
    (yf : y ∈ F i) (same : row y = row x) : stable A (Equiv.swap x y) := by
  have equ (l) : x ∈ A l ↔ y ∈ A l := by
    constructor
    · intro hx
      rw [← (h.home _ _ hx).1,← same]
      exact h.old _ _ yf
    intro hy
    rw [← (h.home _ _ hy).1,same]
    exact h.old _ _ xf
  intro l z
  by_cases zx : z = x
  · simp [zx,equ l]
  by_cases zy : z = y
  · simp [zy,equ l]
  rw [Equiv.swap_apply_of_ne_of_ne zx zy]

theorem swapEq (hx : x ∈ D) (hy : y ∉ D) :
    D.image (Equiv.swap x y) = replaced D y x := by
  have unchanged : (D.erase x).image (Equiv.swap x y) = D.erase x := by
    refine (image_congr (g:=id) ?_).trans image_id
    intro z hz
    exact Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hz).1
      (fun e => hy (e ▸ mem_of_mem_erase hz))
  calc
    _ = (insert x (D.erase x)).image (Equiv.swap x y) := by rw [insert_erase hx]
    _ = _ := by rw [image_insert,Equiv.swap_apply_left,unchanged]; rfl

theorem appliedSep (h : Arena M U k A C F row) (π : Equiv.Perm E)
    (ne : j ≠ i) : Disjoint (applied π C j) (applied π C i) := by
  apply disjoint_left.mpr
  intro z hz ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,eq⟩ := mem_image.mp ht
  exact disjoint_left.mp (h.sep j i ne) ha (π.injective eq ▸ hb)

def Changes (M : Matroid E) (A C F : Fin n → Finset E) (s j : Fin n)
    (S : Finset (Fin n)) (D : Finset E) (π : Equiv.Perm E) (cost : ℕ) :=
  stable A π ∧ (∀ i, ∀ z ∈ C i \ F i, π z = z) ∧
  applied π C j = D ∧
  (∀ i, i ∉ S → applied π C i = C i) ∧
  (∀ i, (C i \ applied π C i).card ≤ 2) ∧
  (C j \ D).card ≤ 1 ∧
  ∀ i, rank M (C i) + (if i = s then 1 else 0) ≤
    rank M (applied π C i) + (if i = j then cost else 0)

theorem missing (x y : E) (D : Finset E) :
    (D \ replaced D x y).card ≤ 1 := by
  have sub : D \ replaced D x y ⊆ {y} := by
    intro z hz
    obtain ⟨mem,bad⟩ := mem_sdiff.mp hz
    exact mem_singleton.mpr (by_contra (fun ne =>
      bad (mem_insert_of_mem (mem_erase.mpr ⟨ne,mem⟩))))
  exact (card_le_card sub).trans_eq (card_singleton _)

theorem Changes.step (h : Arena M U k A C F row) {π : Equiv.Perm E} {c : ℕ}
    (p : Path M C F row s W j S D G) (u : Changes M A C F s j S D π 1)
    (free : x ∈ G) (can : removable M D x)
    (fresh : i ∉ S) (target : y ∈ F i) (same : row y = row x)
    (escape : y ∉ M.closure D) (price : rank M (C i) ≤ rank M (replaced (C i) x y) + c) :
    ∃ σ, Changes M A C F s i (insert i S) (replaced (C i) x y) σ c := by
  obtain ⟨stable₀,fixed,endpt,away,cap,sm,profit⟩ := u
  let σ := π.trans (Equiv.swap x y)
  have eq (d : Fin n) : applied σ C d =
      (applied π C d).image (Equiv.swap x y) := by simp [applied,σ,image_image,Function.comp_def]
  have ne : i ≠ j := by rintro rfl; exact fresh p.here
  have seed : s ∈ S := by
    by_contra no
    have a := profit s
    rw [away s no,ite_eq_left rfl,ite_eq_right (show s ≠ j by rintro rfl; exact no p.here)] at a
    omega
  have xf := p.sub free
  have xd := p.inside h free
  have xj : x ∈ applied π C j := endpt.symm ▸ xd
  have yi : y ∈ applied π C i := by rw [away i fresh]; exact h.free _ target
  have last : applied σ C i = replaced (C i) x y := by
    rw [eq,Equiv.swap_comm x y,swapEq yi (disjoint_left.mp (appliedSep h π ne.symm) xj),away i fresh]
  have prev : applied σ C j = replaced D y x := by
    rw [eq,swapEq xj (disjoint_left.mp (appliedSep h π ne) yi),endpt]
  have other (d : Fin n) (di : d ≠ i) (dj : d ≠ j) :
      applied σ C d = applied π C d := by
    rw [eq]
    refine (image_congr (g:=id) ?_).trans image_id
    intro z hz
    exact Equiv.swap_apply_of_ne_of_ne (fun e => disjoint_left.mp (appliedSep h π dj) hz (e.symm ▸ xj))
      (fun e => disjoint_left.mp (appliedSep h π di) hz (e.symm ▸ yi))
  refine ⟨σ,?_,?_,last,?_,?_,missing _ _ _,?_⟩
  · intro l z
    exact (h.stableSwap xf target same l (π z)).trans (stable₀ l z)
  · intro l z hz
    have skip (a : Fin n) (t : E) (ht : t ∈ F a) : z ≠ t := by
      rintro rfl
      by_cases e : l = a
      · subst a; exact (mem_sdiff.mp hz).2 ht
      exact disjoint_left.mp (h.sep l a e) (mem_sdiff.mp hz).1 (h.free _ ht)
    change Equiv.swap x y (π z) = z
    rw [fixed l z hz,Equiv.swap_apply_of_ne_of_ne (skip j x xf) (skip i y target)]
  · intro l hl
    have out : l ∉ S := fun h => hl (mem_insert_of_mem h)
    rw [other l (by rintro rfl; simp at hl) (by rintro rfl; exact out p.here),away l out]
  · intro l
    by_cases a : l = i
    · subst l; rw [last]; exact (missing ..).trans (by decide)
    by_cases b : l = j
    · subst l
      rw [prev]
      have sub : C j \ replaced D y x ⊆ C j \ D ∪ (D \ replaced D y x) := by
        intro z hz
        obtain ⟨mem,neg⟩ := mem_sdiff.mp hz
        by_cases d : z ∈ D
        · exact mem_union_right _ (mem_sdiff.mpr ⟨d,neg⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem,d⟩)
      exact ((card_le_card sub).trans (card_union_le ..)).trans
        (Nat.add_le_add sm (missing ..))
    rw [other l a b]
    exact cap l
  intro l
  by_cases a : l = i
  · subst l
    simpa [last,show i ≠ s by rintro rfl; exact fresh seed] using price
  have v := profit l
  by_cases b : l = j
  · subst l
    rw [prev,gainOne xd can (h.law.ground (h.sub i (h.free i target))) escape,ite_eq_right a,add_zero]
    rwa [endpt,ite_eq_left rfl] at v
  rw [other l a b,ite_eq_right a]
  rwa [ite_eq_right b] at v

theorem Path.implement (h : Arena M U k A C F row)
    (p : Path M C F row s W j S D G) :
    ∃ π, Changes M A C F s j S D π 1 := by
  induction p with
  | start =>
    refine ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ _ => rfl,?_,?_,?_,?_,?_⟩ <;> simp [applied]
  | next p free can fresh ready target same escape drop ih =>
    obtain ⟨π,u⟩ := ih
    exact u.step h p free can fresh target same escape (drop.cost (h.free _ target)).ge

theorem Path.ready (p : Path M C F row s W j S D G) :
    ∀ i ∈ S, i = s ∨ i ∉ W := by
  induction p with
  | start => simp
  | next _ _ _ _ ok _ _ _ _ ih =>
    intro i hi
    rcases mem_insert.mp hi with rfl | g
    · exact Or.inr ok
    exact ih i g

theorem improve (h : Arena M U k A C F row) (q : Scale n k b L)
    (many : ∀ i, 98*n ≤ 100*(A i).card) (fresh : Fresh M A C F b)
    (small : W.card ≤ b) (deficit : rank M (C s) < n)
    (clear : ∀ i, 4000*b ≤ (misses (A i) (M.closure (C s))).card) :
    ∃ (π : Equiv.Perm E) (S : Finset (Fin n)),
      stable A π ∧ (∀ i, ∀ z ∈ C i \ F i, π z = z) ∧
      S.card ≤ L+5 ∧ (∀ i ∈ S, i = s ∨ i ∉ W) ∧
      (∀ i, i ∉ S → applied π C i = C i) ∧
      (∀ i, (C i \ applied π C i).card ≤ 2) ∧
      ∀ i, rank M (C i) + (if i = s then 1 else 0) ≤ rank M (applied π C i) := by
  obtain ⟨i,x,y,⟨j,S,D,G,p,bd,free,can,fr,ok,tgt,same,esc⟩,good⟩ :=
    improvingPath h q many fresh small deficit clear
  obtain ⟨π,u⟩ := p.implement h
  obtain ⟨σ,st,fix,_,away,cap,_,gain⟩ := u.step (c:=0) h p free can fr tgt same esc good
  refine ⟨σ,insert i S,st,fix,?_,?_,away,cap,?_⟩
  · rw [card_insert_of_notMem fr]; omega
  · intro l hl
    rcases mem_insert.mp hl with rfl | g
    · exact Or.inr ok
    exact p.ready l g
  simpa using gain

end RotaHighGirth.Growing.Loss
