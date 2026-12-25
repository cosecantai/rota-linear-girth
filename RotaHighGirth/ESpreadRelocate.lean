module
public import Mathlib.Logic.Equiv.Fin.Basic
public import RotaHighGirth.GrowingLightReserve
public import RotaHighGirth.GrowingPalette

/-! A deterministic alternative to permanent estimates. When the last
slots of a block contain selected incidences in a small set of rows and
the first slots omit those labels, the selections can be moved to
arbitrary proper positions within the block. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset
open scoped Classical

variable {X E : Type*} {d r : ℕ} [Fintype X]

def tailSet (R : Finset X) (d r : ℕ) :=
  (univ : Finset (Fin d × X)).filter fun a => a.2 ∈ R ∧ d ≤ a.1.val + r

theorem relocate {R : Finset X} {g : Fin d → X → E}
    (inj : ∀ t, Function.Injective (g t))
    (row : ∀ i, Function.Injective fun t => g t i)
    (gap : ∀ p ∈ tailSet R d r, ∀ t : Fin d, t.val < r → ∀ i, g p.1 p.2 ≠ g t i)
    (pd : 0 < d)
    (f : Fin d × X → Fin d)
    (safe : ∀ p ∈ tailSet R d r, ∀ q ∈ tailSet R d r,
      p.2 = q.2 ∨ g p.1 p.2 = g q.1 q.2 → f p = f q → p = q) :
    ∃ π : X → Equiv.Perm (Fin d),
      (∀ p ∈ tailSet R d r, π p.2 p.1 = f p) ∧
      (∀ j, Function.Injective fun i => g ((π i).symm j) i) := by
  let : Nonempty (Fin d) := ⟨⟨0,pd⟩⟩
  let T := Fin d × X
  let S := tailSet R d r
  let A := (univ : Finset T) \ S
  let l : T → X := Prod.snd
  let e : T → E := fun p => g p.1 p.2
  let s : T → ℕ := fun p => p.1.val
  let D (a : T) := S.filter fun p => l a = l p ∨ e a = e p
  let L (a : T) := (D a |>.image f)ᶜ
  have proper (a b : T) (rel : l a = l b ∨ e a = e b) (eq : s a = s b) : a = b := by
    have tf : a.1 = b.1 := Fin.ext eq
    refine Prod.ext tf (rel.elim id ?_)
    intro x
    unfold e at x
    rw [tf] at x
    exact inj _ x
  have count (a) (ha : a ∈ A) :
      (A.filter (Palette.prefers l e s a)).card < (L a).card := by
    let P := A.filter (Palette.prefers l e s a)
    let U := P ∪ D a
    let h (p : T) := if p ∈ D a ∧ l a ≠ l p then d-1-s p else s p
    have lower (p) (hp : p ∈ U) (ng : l a ≠ l p) :
        e a = e p ∧ h p < s a ∧ (h p < r ↔ p ∈ D a ∨ s p < r) := by
      rcases mem_union.mp hp with p₁|p₂
      · obtain ⟨pa,pp⟩ := mem_filter.mp p₁
        have nn : p ∉ D a := fun z => (mem_sdiff.mp pa).2 (mem_filter.mp z).1
        obtain ⟨eq,lt⟩ := pp.resolve_left (fun y => ng y.1)
        simp [h,nn,eq,lt]
      obtain ⟨ps,alt⟩ := mem_filter.mp p₂
      have same := alt.resolve_left ng
      have tt : r ≤ s a := le_of_not_gt fun z => gap _ ps _ z _ same.symm
      have b : d ≤ s p+r := (mem_filter.mp ps).2.2
      have sp : s p < d := p.1.isLt
      rw [show h p = d-1-s p from ite_eq_left ⟨p₂,ng⟩]; simp only [p₂,true_or,iff_true]
      exact ⟨same,by omega,by omega⟩
    have higher (p) (hp : p ∈ U) (same : l a = l p) : s a < h p ∧ h p = s p := by
      simp only [h,same,ne_eq,not_true_eq_false,and_false,↓reduceIte,and_true]
      rcases mem_union.mp hp with p₁|p₂
      · obtain ⟨_,alt⟩ := mem_filter.mp p₁
        exact (alt.resolve_right (fun x => by
          have e₁ : g a.1 a.2 = g p.1 a.2 := by
            have hh := x.1
            unfold e at hh
            rw [show p.2 = a.2 from same.symm] at hh
            exact hh
          have z := congrArg Fin.val (row a.2 e₁)
          exact x.2.ne z.symm)).2
      obtain ⟨pr,b⟩ := (mem_filter.mp (mem_filter.mp p₂).1).2
      have ar : a.2 ∈ R := (show a.2=p.2 from same).symm ▸ pr
      have na : ¬d ≤ s a+r := fun z => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,ar,z⟩)
      change d ≤ s p+r at b
      omega

    have refl (p : T) (hp : p ∈ D a) (neq : l a ≠ l p) (q : T)
        (hq : e q = e p) (hl : h q = h p) (nq : l a ≠ l q) : s p = s q := by
      have th : h p = d-1-s p := ite_eq_left ⟨hp,neq⟩
      have pt : d ≤ s p+r := (mem_filter.mp (mem_filter.mp hp).1).2.2
      have small : s p < d := p.1.isLt
      have tiny : s q < d := q.1.isLt
      by_cases hit : q ∈ D a
      · have qh : h q = d-1-s q := ite_eq_left ⟨hit,nq⟩
        omega
      have no : h q = s q := ite_eq_right (fun h => hit h.1)
      have big : r ≤ s q := le_of_not_gt fun z => gap _ (mem_filter.mp hp).1 _ z _ hq.symm
      omega
    have hit : Set.MapsTo h U ((range d).erase (s a)) := by
      intro p hp
      have p₁ : s p < d := p.1.isLt
      have a₁ : s a < d := a.1.isLt
      apply mem_erase.mpr
      rw [mem_range]
      by_cases t : l a = l p
      · have z := higher p hp t; omega
      have z := lower p hp t; omega
    have one : Set.InjOn h U := by
      intro p hp q hq eq
      by_cases lp : l a = l p
      · have xp := higher p hp lp
        by_cases lq : l a = l q
        · have xq := higher q hq lq
          exact proper p q (.inl (lp.symm.trans lq)) (by omega)
        have xq := lower q hq lq
        omega
      have xp := lower p hp lp
      by_cases lq : l a = l q
      · have xq := higher q hq lq; omega
      have xq := lower q hq lq
      have ee := xp.1.symm.trans xq.1
      apply proper p q (.inr ee)
      by_cases pD : p ∈ D a
      · exact refl p pD lp q ee.symm eq.symm lq
      by_cases qD : q ∈ D a
      · exact (refl q qD lq p ee eq lp).symm
      simpa [h,pD,qD] using eq
    have upper := card_le_card_of_injOn h hit one
    have dis : Disjoint P (D a) := disjoint_left.mpr fun p hp hd =>
      (mem_sdiff.mp (mem_filter.mp hp).1).2 (mem_filter.mp hd).1
    have lt : U.card < d := by
      apply upper.trans_lt
      simpa using card_erase_lt_of_mem (mem_range.mpr (show s a < d from a.1.isLt))
    rw [show U = P ∪ D a from rfl,card_union_of_disjoint dis] at lt
    unfold L
    rw [card_compl,Fintype.card_fin]
    exact Nat.lt_sub_of_add_lt (lt_of_le_of_lt (Nat.add_le_add_left card_image_le P.card) lt)
  obtain ⟨c,allowed,unique⟩ := Palette.listColour proper A L count
  let z (p : T) := if p ∈ S then f p else c p
  have colour (p q : T) (rel : l p = l q ∨ e p = e q) (eq : z p = z q) : p = q := by
    have avoid (a : T) (ha : a ∉ S) (b : T) (hb : b ∈ S) (hrel : l a = l b ∨ e a = e b)
        (same : z a = z b) : False := by
      simp [z,ha,hb] at same
      exact (mem_compl.mp (allowed a (mem_sdiff.mpr ⟨mem_univ _,ha⟩)))
        (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hrel⟩,same.symm⟩)
    by_cases ps : p ∈ S
    · by_cases qs : q ∈ S
      · exact safe p ps q qs rel (by simpa [z,ps,qs] using eq)
      exact False.elim (avoid q qs p ps (rel.imp Eq.symm Eq.symm) eq.symm)
    by_cases qs : q ∈ S
    · exact False.elim (avoid p ps q qs rel eq)
    exact unique p (mem_sdiff.mpr ⟨mem_univ _,ps⟩) q (mem_sdiff.mpr ⟨mem_univ _,qs⟩)
      rel (by simpa [z,ps,qs] using eq)
  have bij (i) : Function.Bijective fun t => z (t,i) := by
    exact Finite.injective_iff_bijective.mp fun t u eq =>
      congrArg Prod.fst (colour (t,i) (u,i) (.inl rfl) eq)
  let π (i : X) := Equiv.ofBijective _ (bij i)
  refine ⟨π,fun p hp => ite_eq_left hp,?_⟩
  intro j i i' eq
  exact congrArg Prod.snd (colour ((π i).symm j,i) ((π i').symm j,i') (.inr eq)
    (show π i ((π i).symm j) = π i' ((π i').symm j) by simp))



variable {P A n : ℕ}

theorem spreadBlock {g : Fin (P*r) → X → E} (pr : 0 < r) (pp : 0 < P)
    (inj : ∀ t, Function.Injective (g t))
    (row : ∀ i, Function.Injective fun t => g t i)
    (b : X → ℕ) (Y : Finset E)
    (first : ∀ t : Fin (P*r), t.val < r → ∀ i, g t i ∉ Y)
    (last : ∀ t : Fin (P*r), P*r ≤ t.val+r → ∀ i, b i < P → g t i ∈ Y) :
    ∃ π : X → Equiv.Perm (Fin (P*r)),
      (∀ j, Function.Injective fun i => g ((π i).symm j) i) ∧
      (∀ a : Fin P, ∀ s : Fin r, ∀ i, b i = a.val →
        g ((π i).symm (finProdFinEquiv (a,s))) i ∈ Y) := by
  let d := P*r
  have rd : r ≤ d := by simpa [d] using Nat.mul_le_mul_right r pp
  let R := univ.filter fun i => b i < P
  let f (p : Fin (P*r) × X) := finProdFinEquiv
    ((⟨b p.2 % P,Nat.mod_lt _ pp⟩,⟨(d-1-p.1.val)%r,Nat.mod_lt _ pr⟩) : Fin P × Fin r)
  have safe (p) (hp : p ∈ tailSet R d r) (q) (hq : q ∈ tailSet R d r)
      (rel : p.2 = q.2 ∨ g p.1 p.2 = g q.1 q.2) (eq : f p = f q) : p = q := by
    have ee : (d-1-p.1.val)%r = (d-1-q.1.val)%r :=
      congrArg (fun x => x.2.val) (finProdFinEquiv.injective eq)
    have hp' := (mem_filter.mp hp).2.2
    have hq' := (mem_filter.mp hq).2.2
    rw [Nat.mod_eq_of_lt (by omega : d-1-p.1.val < r),
        Nat.mod_eq_of_lt (by omega : d-1-q.1.val < r)] at ee
    have h : p.1 = q.1 := Fin.ext (by omega)
    refine Prod.ext h (rel.elim id ?_)
    intro y
    rw [h] at y
    exact inj _ y
  have gap (p) (hp : p ∈ tailSet R d r) (t : Fin (P*r)) (ht : t.val < r) (i) :
      g p.1 p.2 ≠ g t i := by
    obtain ⟨h,w⟩ := (mem_filter.mp hp).2
    intro same
    exact first t ht i (same ▸ last _ w _ (mem_filter.mp h).2)
  obtain ⟨π,fixed,one⟩ := relocate inj row gap (Nat.mul_pos pp pr) f safe
  refine ⟨π,one,?_⟩
  intro a s i hi
  let t : Fin (P*r) := ⟨d-1-s.val, by omega⟩
  have ht : d ≤ t.val+r := by dsimp [t]; omega
  have bi : b i < P := hi.symm ▸ a.isLt
  have z := fixed (t,i) (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,bi⟩,ht⟩)
  have e : f (t,i) = finProdFinEquiv (a,s) := by
    apply congrArg finProdFinEquiv
    refine Prod.ext (Fin.ext ((Nat.mod_eq_of_lt bi).trans hi)) (Fin.ext ?_)
    change (d-1-t.val)%r = s.val
    rw [show d-1-t.val = s.val by dsimp [t]; omega, Nat.mod_eq_of_lt s.isLt]
  rw [← e,← z,Equiv.symm_apply_apply]
  exact last _ ht i bi


variable [DecidableEq E] {B : Fin n → Finset E} {G : Fin n → Fin n → E}

theorem spreadBlocks (size : ∀ i, (B i).card=n) (proper : Proper B G)
    (pr : 0 < r) (pp : 0 < P)
    (emb : Fin A × Fin (P*r) ↪ Fin n) (b : Fin n → Fin A → ℕ) (Y : Finset E)
    (first : ∀ a, ∀ t : Fin (P*r), t.val < r → ∀ i, G (emb (a,t)) i ∉ Y)
    (last : ∀ a, ∀ t : Fin (P*r), P*r ≤ t.val+r → ∀ i, b i a < P → G (emb (a,t)) i ∈ Y) :
    ∃ H, Proper B H ∧ (∀ j ∉ univ.image emb, H j = G j) ∧
      ∀ a, ∀ c : Fin P, ∀ s : Fin r, ∀ i, b i a = c.val →
        H (emb (a,finProdFinEquiv (c,s))) i ∈ Y := by
  have row (i) : Function.Injective fun t => G t i := by
    have eq : (univ.image fun j => G j i).card = (univ : Finset (Fin n)).card := by
      rw [proper.rows,size,card_univ,Fintype.card_fin]
    exact fun _ _ h => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) h
  choose π one light using fun a =>
    spreadBlock (g:=fun t => G (emb (a,t))) pr pp (fun _ => proper.injective _)
      (fun i _ _ h => congrArg Prod.snd (emb.injective (row i h)))
      (fun i => b i a) Y (first a) (last a)
  let H := Function.extend emb (fun p i => G (emb (p.1,(π p.1 i).symm p.2)) i) G
  have atE (a t) : H (emb (a,t)) = fun i => G (emb (a,(π a i).symm t)) i := by
    simp [H,Function.Injective.extend_apply emb.injective]
  have out (j) (hj : j ∉ univ.image emb) : H j = G j := by
    exact Function.extend_apply' _ _ _ (fun ⟨p,h⟩ => hj (mem_image.mpr ⟨p,mem_univ _,h⟩))
  refine ⟨H,⟨?_,?_⟩,out,?_⟩
  · intro j
    by_cases hj : j ∈ univ.image emb
    · obtain ⟨⟨a,t⟩,_,rfl⟩ := mem_image.mp hj
      rw [atE]; exact one _ _
    rw [out _ hj]
    exact proper.injective _
  · intro i
    rw [← proper.rows i]
    ext e
    constructor
    · intro he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      by_cases hj : j ∈ univ.image emb
      · obtain ⟨⟨a,t⟩,_,rfl⟩ := mem_image.mp hj
        rw [atE]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
      rw [out _ hj]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    · intro he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      by_cases hj : j ∈ univ.image emb
      · obtain ⟨⟨a,t⟩,_,rfl⟩ := mem_image.mp hj
        refine mem_image.mpr ⟨emb (a, π a i t),mem_univ _,?_⟩
        simp [atE]
      exact mem_image.mpr ⟨j,mem_univ _,by rw [out _ hj]⟩
  intro a c s i hi
  rw [atE]; exact light a c s i hi

end RotaHighGirth.Growing.ESpread
