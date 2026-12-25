module

public import RotaHighGirth.Bounded

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical

variable {E : Type*} [DecidableEq E] {n : ℕ}
abbrev labels (A : Fin n → E) := univ.image A

/-- The selected rows form one component under adjacency by shared labels.
In particular, no unrelated cycle can be added to a single move. -/
def ConnectedRows (A B : Fin n → E) (s : Finset (Fin n)) : Prop :=
  ∃ i ∈ s, ∀ U : Fin n → Prop, U i →
    (∀ r ∈ s, ∀ t ∈ s, U r → (B r = A t ∨ A r = B t) → U t) →
    ∀ j ∈ s, U j

/-- A certificate for a switch. The row entries internal to the alternating
path have the same labels in both columns. The two end labels are exclusive. -/
structure Path (A B : Fin n → E) (s : Finset (Fin n)) (a b : E) : Prop where
  src : s.image A \ s.image B = {a}
  dst : s.image B \ s.image A = {b}
  left : a ∉ labels B
  right : b ∉ labels A
  connected : ConnectedRows A B s

variable {A B C : Fin n → E} {s t : Finset (Fin n)} {a b c : E}

namespace Path

theorem symm (h : Path A B s a b) : Path B A s b a := by
  obtain ⟨i,hi,hc⟩ := h.connected
  exact ⟨h.dst,h.src,h.right,h.left,i,hi,fun U hu step =>
    hc U hu (fun r hr t ht ur edge => step r hr t ht ur edge.symm)⟩

theorem first (h : Path A B s a b) : a ∈ s.image A :=
  (mem_sdiff.mp (show a ∈ s.image A \ s.image B by rw [h.src]; simp)).1

theorem mem (h : Path A B s a b) : a ∈ labels A \ labels B :=
  mem_sdiff.mpr ⟨image_subset_image (subset_univ _) h.first,h.left⟩

/-- A path remains switchable after changes off its rows exactly when
the opposite columns still exclude its endpoints. -/
theorem survive {A' B' : Fin n → E} (h : Path A B s a b)
    (ha : Set.EqOn A' A s) (hb : Set.EqOn B' B s)
    (hl : a ∉ labels B') (hr : b ∉ labels A') : Path A' B' s a b := by
  obtain ⟨i,hi,hc⟩ := h.connected
  refine ⟨by rw [image_congr ha,image_congr hb,h.src],
    by rw [image_congr ha,image_congr hb,h.dst],hl,hr,i,hi,?_⟩
  intro U hu step
  apply hc U hu
  intro r hr t ht ur edge
  apply step r hr t ht ur
  rw [ha hr,hb hr,ha ht,hb ht]
  exact edge

theorem meet (inj : Function.Injective A) (h : Path A B s a b) (h' : Path A C t a c) :
    ¬ Disjoint s t := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp h.first
  obtain ⟨j,hj,eq'⟩ := mem_image.mp h'.first
  exact not_disjoint_iff.mpr ⟨i,hi,(inj (eq.trans eq'.symm)).symm ▸ hj⟩

theorem switched (inj : Function.Injective A) (h : Path A B s a b) :
    labels (switch (s : Set (Fin n)) A B) = insert b ((labels A).erase a) := by
  ext e
  rw [mem_insert,mem_erase]
  constructor
  · intro he
    obtain ⟨i,-,rfl⟩ := mem_image.mp he
    by_cases hi : i ∈ s
    · simp only [switch,mem_coe,ite_eq_left hi]
      have hB := mem_image_of_mem B hi
      by_cases hA : B i ∈ s.image A
      · have hb : B i ≠ a := fun eq => h.left (eq ▸ mem_image_of_mem B (mem_univ i))
        exact Or.inr ⟨hb,image_subset_image (subset_univ _) hA⟩
      · exact Or.inl (mem_singleton.mp (h.dst ▸ mem_sdiff.mpr ⟨hB,hA⟩))
    · simp only [switch,mem_coe,ite_eq_right hi]
      obtain ⟨j,hj,eq⟩ := mem_image.mp h.first
      exact Or.inr ⟨fun hz => hi (inj (eq.trans hz.symm) ▸ hj),mem_image_of_mem _ (mem_univ _)⟩
  · rintro (rfl|⟨ne,he⟩)
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h.symm.first
      exact mem_image.mpr ⟨i,mem_univ _,by simpa [switch,hi] using eq⟩
    obtain ⟨i,-,rfl⟩ := mem_image.mp he
    by_cases hi : i ∈ s
    · have has : A i ∈ s.image B := by
        by_contra bad
        have hm : A i ∈ s.image A \ s.image B := mem_sdiff.mpr ⟨mem_image_of_mem A hi,bad⟩
        rw [h.src] at hm
        exact ne (mem_singleton.mp hm)
      obtain ⟨j,hj,eq⟩ := mem_image.mp has
      exact mem_image.mpr ⟨j,mem_univ _,by simpa [switch,hj] using eq⟩
    · exact mem_image.mpr ⟨i,mem_univ _,by simp [switch,hi]⟩

theorem injective (inj : Function.Injective A) (h : Path A B s a b) :
    Function.Injective (switch (s : Set (Fin n)) A B) := by
  have eq : (labels (switch (s : Set (Fin n)) A B)).card = (univ : Finset (Fin n)).card := by
    rw [h.switched inj,card_insert_of_notMem (show b ∉ (labels A).erase a by simp [h.right]),
      card_erase_add_one (mem_sdiff.mp h.mem).1,card_image_of_injective _ inj]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end Path

private theorem startUnique (inj : Function.Injective B) {i j k : Fin n}
    (hi : A i ∉ labels B) (hj : A j ∉ labels B)
    (p : Relation.ReflTransGen (fun u v => B u = A v) i k)
    (q : Relation.ReflTransGen (fun u v => B u = A v) j k) : i = j := by
  induction p with
  | refl =>
    rcases q.cases_tail with h|⟨l,_,hl⟩
    · exact h
    · exact (hi (mem_image.mpr ⟨l,mem_univ _,hl⟩)).elim
  | @tail u v p hv ih =>
    rcases q.cases_tail with h|⟨l,pl,hl⟩
    · subst v
      exact (hj (mem_image.mpr ⟨u,mem_univ _,hv⟩)).elim
    · exact ih (inj (hl.trans hv.symm) ▸ pl)

/-- All exclusive labels are paired by disjoint alternating paths. -/
theorem pathsFrom (ha : Function.Injective A) (hb : Function.Injective B) :
    ∃ (f : E → E) (P : E → Finset (Fin n)),
      (∀ a ∈ labels A \ labels B, Path A B (P a) a (f a)) ∧
      Set.InjOn f (↑(labels A \ labels B) : Set E) ∧
      (↑(labels A \ labels B) : Set E).PairwiseDisjoint P ∧
      (∀ a j, j ∈ P a ↔ ∃ i, A i = a ∧
        Relation.ReflTransGen (fun u v => B u = A v) i j) := by
  let I := labels A \ labels B
  let P (x : E) := univ.filter fun j => ∃ i, A i = x ∧
    Relation.ReflTransGen (fun u v => B u = A v) i j
  have dis : (I : Set E).PairwiseDisjoint P := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro k hk hl
    obtain ⟨i,rfl,p⟩ := (mem_filter.mp hk).2
    obtain ⟨j,rfl,q⟩ := (mem_filter.mp hl).2
    exact ne (congrArg A (startUnique hb (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 p q))
  have existsEnd (a : E) : ∃ b, a ∈ I → Path A B (P a) a b := by
    by_cases h : a ∈ I
    swap
    · exact ⟨a,fun x => (h x).elim⟩
    obtain ⟨hin,hout⟩ := mem_sdiff.mp h
    obtain ⟨i,-,rfl⟩ := mem_image.mp hin
    have src : (P (A i)).image A \ (P (A i)).image B = {A i} := by
      ext x
      rw [mem_singleton,mem_sdiff]
      constructor
      · rintro ⟨hx,nx⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨k,eq,p⟩ := (mem_filter.mp hj).2
        rcases p.cases_tail with rfl|⟨v,pv,hv⟩
        · exact eq
        · exact (nx (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,k,eq,pv⟩,hv⟩)).elim
      · rintro rfl
        exact ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,i,rfl,.refl⟩,rfl⟩,
          fun h => hout (image_subset_image (subset_univ _) h)⟩
    have size : ((P (A i)).image B \ (P (A i)).image A).card = 1 := by
      rw [card_sdiff_comm (by rw [card_image_of_injective _ hb,card_image_of_injective _ ha]),
        src,card_singleton]
    obtain ⟨b,dst⟩ := card_eq_one.mp size
    have conn : ConnectedRows A B (P (A i)) := by
      have incl (j : Fin n) (p : Relation.ReflTransGen (fun u v => B u = A v) i j) :
          j ∈ P (A i) := mem_filter.mpr ⟨mem_univ _,i,rfl,p⟩
      refine ⟨i,incl i .refl,?_⟩
      intro U ui step j hj
      obtain ⟨k,eq,path⟩ := (mem_filter.mp hj).2
      have ki := ha eq
      subst k
      clear hj
      induction path with
      | refl => exact ui
      | @tail r t tail edge ih =>
        exact step r (incl r tail) t (incl t (tail.tail edge)) ih (.inl edge)
    refine ⟨b,fun _ => ⟨src,dst,hout,?_,conn⟩⟩
    intro ht
    have hmem : b ∈ (P (A i)).image B \ (P (A i)).image A := by rw [dst]; simp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_sdiff.mp hmem).1
    obtain ⟨k,-,eq⟩ := mem_image.mp ht
    obtain ⟨l,hl,pl⟩ := (mem_filter.mp hj).2
    exact (mem_sdiff.mp hmem).2 (mem_image.mpr
      ⟨k,mem_filter.mpr ⟨mem_univ _,l,hl,pl.tail eq.symm⟩,eq⟩)
  choose f hf using existsEnd
  refine ⟨f,P,hf,?_,dis,by simp [P]⟩
  intro a ha b hb eq
  by_contra ne
  have h1 := (hf a ha).symm
  have h2 := (hf b hb).symm
  rw [eq] at h1
  exact (Path.meet (by assumption) h1 h2) (dis ha hb ne)

theorem paths (ha : Function.Injective A) (hb : Function.Injective B) :
    ∃ (f : E → E) (P : E → Finset (Fin n)),
      (∀ a ∈ labels A \ labels B, Path A B (P a) a (f a)) ∧
      Set.InjOn f (↑(labels A \ labels B) : Set E) ∧
      (↑(labels A \ labels B) : Set E).PairwiseDisjoint P := by
  obtain ⟨f,P,h,inj,dis,_⟩ := pathsFrom ha hb
  exact ⟨f,P,h,inj,dis⟩
end RotaHighGirth
