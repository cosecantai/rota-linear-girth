module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Logic.Equiv.Basic

/-!
# Converting auxiliary slots into actual column colours

A row prefers higher slots and a label prefers lower slots. A matching
stable for these preferences supplies one colour of a list colouring.
The proof works for finite bipartite multigraphs indexed by occurrences.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Palette
open Finset
open scoped Classical
variable {T R E C : Type*} {l : T → R} {r : T → E} {s : T → ℕ}

/-- The two possible endpoint preferences. -/
def prefers (l : T → R) (r : T → E) (s : T → ℕ) (a b : T) :=
  (l a = l b ∧ s a < s b) ∨ (r a = r b ∧ s b < s a)

private def top (l : T → R) (s : T → ℕ) (A : Finset T) (a : T) : Prop :=
  ∀ b ∈ A, l a = l b → s b ≤ s a

private theorem stable
    (proper : ∀ a b, l a = l b ∨ r a = r b → s a = s b → a = b)
    (A : Finset T) :
    ∃ M ⊆ A, (∀ a ∈ M, ∀ b ∈ M, l a = l b ∨ r a = r b → a = b) ∧
      ∀ a ∈ A, a ∉ M → ∃ b ∈ M, prefers l r s a b := by
  let M := A.filter (top l s A)
  by_cases clash : ∃ a ∈ M, ∃ b ∈ M, r a = r b ∧ s a < s b
  · obtain ⟨a,ha,b,hb,eq,less⟩ := clash
    obtain ⟨inA,best⟩ := mem_filter.mp ha
    have inB := (mem_filter.mp hb).1
    obtain ⟨N,sub,matchN,blocks⟩ := stable proper (A.erase b)
    refine ⟨N,sub.trans (erase_subset ..),matchN,?_⟩
    intro e he hn
    by_cases same : e = b
    · subst e
      by_cases kept : a ∈ N
      · exact ⟨a,kept,Or.inr ⟨eq.symm,less⟩⟩
      have ne : a ≠ b := fun h => less.ne (congrArg s h)
      obtain ⟨d,hd,alt⟩ := blocks a (mem_erase.mpr ⟨ne,inA⟩) kept
      rcases alt with ⟨row,gt⟩|⟨lab,lt⟩
      · exact False.elim (gt.not_ge (best d (mem_erase.mp (sub hd)).2 row))
      exact ⟨d,hd,Or.inr ⟨eq.symm.trans lab,lt.trans less⟩⟩
    exact blocks e (mem_erase.mpr ⟨same,he⟩) hn
  refine ⟨M,filter_subset ..,?_,?_⟩
  · intro a ha b hb rel
    apply proper a b rel
    rcases rel with left|right
    · exact le_antisymm ((mem_filter.mp hb).2 a (mem_filter.mp ha).1 left.symm)
        ((mem_filter.mp ha).2 b (mem_filter.mp hb).1 left)
    exact le_antisymm (le_of_not_gt fun gt => clash ⟨b,hb,a,ha,right.symm,gt⟩)
      (le_of_not_gt fun gt => clash ⟨a,ha,b,hb,right,gt⟩)
  · intro a ha hn
    obtain ⟨b,hb,greatest⟩ := (A.filter fun e => l a = l e).exists_max_image s
      ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    obtain ⟨inA,slot⟩ := mem_filter.mp hb
    have topB : b ∈ M := mem_filter.mpr ⟨inA,fun d hd eq =>
      greatest d (mem_filter.mpr ⟨hd,slot.trans eq⟩)⟩
    have le := greatest a (mem_filter.mpr ⟨ha,rfl⟩)
    have lt := le.lt_of_ne (fun eq => hn ((proper a b (.inl slot) eq).symm ▸ topB))
    exact ⟨b,topB,Or.inl ⟨slot,lt⟩⟩
termination_by A.card
decreasing_by exact card_erase_lt_of_mem inB

/-- A list strictly larger than the number of preferred neighbours is
enough at every edge. Removing a stable colour class maintains this. -/
theorem listColour [Nonempty C]
    (proper : ∀ a b, l a = l b ∨ r a = r b → s a = s b → a = b)
    (A : Finset T) (L : T → Finset C)
    (enough : ∀ a ∈ A, (A.filter (prefers l r s a)).card < (L a).card) :
    ∃ f : T → C, (∀ a ∈ A, f a ∈ L a) ∧
      ∀ a ∈ A, ∀ b ∈ A, l a = l b ∨ r a = r b → f a = f b → a = b := by
  rcases A.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · exact ⟨fun _ => Classical.arbitrary C,by simp [h],by simp [h]⟩
  obtain ⟨c,hc⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (enough a ha))
  let B := A.filter fun e => c ∈ L e
  obtain ⟨M,sub,simple,block⟩ := stable proper B
  have ne : M.Nonempty := by
    by_cases h : a ∈ M
    · exact ⟨a,h⟩
    obtain ⟨b,hb,_⟩ := block a (mem_filter.mpr ⟨ha,hc⟩) h
    exact ⟨b,hb⟩
  have next (e : T) (he : e ∈ A \ M) :
      ((A \ M).filter (prefers l r s e)).card < ((L e).erase c).card := by
    obtain ⟨ea,em⟩ := mem_sdiff.mp he
    have inc := filter_subset_filter (prefers l r s e) (sdiff_subset (s := A) (t := M))
    have le := enough e ea
    by_cases hit : c ∈ L e
    · obtain ⟨b,hb,rel⟩ := block e (mem_filter.mpr ⟨ea,hit⟩) em
      have strict := card_lt_card ((ssubset_iff_of_subset inc).mpr
        ⟨b,mem_filter.mpr ⟨(mem_filter.mp (sub hb)).1,rel⟩,
          fun bad => (mem_sdiff.mp (mem_filter.mp bad).1).2 hb⟩)
      rw [card_erase_of_mem hit]
      omega
    rw [erase_eq_of_notMem hit]
    exact (card_le_card inc).trans_lt le
  obtain ⟨g,allowed,good⟩ := listColour proper (A \ M) (fun e => (L e).erase c) next
  refine ⟨fun e => if e ∈ M then c else g e,?_,?_⟩
  · intro e he
    dsimp only
    split
    · rename_i h
      exact (mem_filter.mp (sub h)).2
    · rename_i h
      exact (mem_erase.mp (allowed e (mem_sdiff.mpr ⟨he,h⟩))).2
  intro e he d hd rel equal
  dsimp only at equal
  split at equal <;> split at equal
  · exact simple e (by assumption) d (by assumption) rel
  · exact False.elim ((mem_erase.mp (allowed d (mem_sdiff.mpr ⟨hd,by assumption⟩))).1 equal.symm)
  · exact False.elim ((mem_erase.mp (allowed e (mem_sdiff.mpr ⟨he,by assumption⟩))).1 equal)
  exact good e (mem_sdiff.mpr ⟨he,by assumption⟩) d (mem_sdiff.mpr ⟨hd,by assumption⟩) rel equal
termination_by A.card
decreasing_by
  obtain ⟨e,he⟩ := ne
  exact card_lt_card ((ssubset_iff_of_subset sdiff_subset).mpr
    ⟨e,(mem_filter.mp (sub he)).1,fun h => (mem_sdiff.mp h).2 he⟩)

/-- Slot criterion for list colouring. The left endpoint of a
provisional edge limits its slot to the available list length. -/
theorem bySlots [Nonempty C]
    (proper : ∀ a b, l a = l b ∨ r a = r b → s a = s b → a = b)
    (A : Finset T) (L : T → Finset C)
    (slot : ∀ a ∈ A, ∀ b ∈ A, l a = l b → s b < (L a).card) :
    ∃ f : T → C, (∀ a ∈ A, f a ∈ L a) ∧
      ∀ a ∈ A, ∀ b ∈ A, l a = l b ∨ r a = r b → f a = f b → a = b := by
  apply listColour proper
  intro a ha
  let B := A.filter (prefers l r s a)
  have inc : Set.MapsTo s B ((range (L a).card).erase (s a)) := by
    intro b hb
    obtain ⟨mem,rel⟩ := mem_filter.mp hb
    apply mem_erase.mpr
    rcases rel with ⟨eq,gt⟩ | ⟨eq,lt⟩
    · exact ⟨gt.ne',mem_range.mpr (slot a ha b mem eq)⟩
    exact ⟨lt.ne,mem_range.mpr (lt.trans (slot a ha a ha rfl))⟩
  have inj : Set.InjOn s B := by
    intro b hb c hc eq
    apply proper b c _ eq
    rcases (mem_filter.mp hb).2 with ⟨left,gt⟩|⟨right,lt⟩ <;>
      rcases (mem_filter.mp hc).2 with ⟨left',gt'⟩|⟨right',lt'⟩
    · exact Or.inl (left.symm.trans left')
    · omega
    · omega
    exact Or.inr (right.symm.trans right')
  have dec := card_erase_lt_of_mem (mem_range.mpr (slot a ha a ha rfl))
  rw [card_range] at dec
  exact (card_le_card_of_injOn s inc inj).trans_lt dec

variable {m : ℕ}

/-- Slot t of label x is either used at a row or assigned to a private
dummy row. The latter is forbidden to take any requested colour. -/
private def endpoint (a : E → Fin m → Option R) (p : E × Fin m) : R ⊕ (E × Fin m) :=
  match a p.1 p.2 with
  | some i => Sum.inl i
  | none => Sum.inr p

private def palette (a : E → Fin m → Option R) (skip : R → Finset (Fin m))
    (want : E → Finset (Fin m)) (p : E × Fin m) : Finset (Fin m) :=
  match a p.1 p.2 with
  | some i => (skip i)ᶜ
  | none => (want p.1)ᶜ

/-- Recolour an entire group. At each row the final skipped slots are
absent. At each label the final requested slots are present. Under these
conditions one permutation per label can meet every skip and request. -/
theorem recolour [Fintype E] (a : E → Fin m → Option R)
    (skip : R → Finset (Fin m)) (want : E → Finset (Fin m))
    (distinct : ∀ x y t i, a x t = some i → a y t = some i → x = y)
    (off : ∀ x t i, a x t = some i → t.val + (skip i).card < m)
    (onSlot : ∀ x t, a x t = none → t.val + (want x).card < m) :
    ∃ π : E → Equiv.Perm (Fin m),
      (∀ x y t u i, a x t = some i → a y u = some i → π x t = π y u → x = y ∧ t = u) ∧
      (∀ x t i, a x t = some i → π x t ∉ skip i) ∧
      (∀ x c, c ∈ want x → ∃ t i, a x t = some i ∧ π x t = c) := by
  cases m with
  | zero =>
    refine ⟨fun _ => Equiv.refl _,fun _ _ t => Fin.elim0 t,
      fun _ t => Fin.elim0 t,fun _ c => Fin.elim0 c⟩
  | succ m =>
    let score (p : E × Fin (m+1)) := p.2.val
    have proper (p q : E × Fin (m+1))
        (rel : endpoint a p = endpoint a q ∨ p.1 = q.1) (eq : score p = score q) :
        p = q := by
      have same : p.2 = q.2 := Fin.ext eq
      rcases rel with rel|rel
      · cases hp : a p.1 p.2 <;> cases hq : a q.1 q.2 <;> simp [endpoint,hp,hq] at rel
        · exact rel
        obtain rfl := rel
        rw [← same] at hq
        exact Prod.ext (distinct _ _ _ _ hp hq) same
      exact Prod.ext rel same
    have short (p : E × Fin (m+1)) (_ : p ∈ univ) (q : E × Fin (m+1)) (_ : q ∈ univ)
        (rel : endpoint a p = endpoint a q) : score q < (palette a skip want p).card := by
      unfold score palette
      unfold endpoint at rel
      cases hp : a p.1 p.2 with
      | some i =>
        have hq : a q.1 q.2 = some i := by
          cases hq : a q.1 q.2 <;> simp [hp,hq] at rel
          exact congrArg some rel.symm
        rw [card_compl,Fintype.card_fin]
        have := off _ _ _ hq
        omega
      | none =>
        have eq : p = q := by
          cases hq : a q.1 q.2 <;> simp [hp,hq] at rel
          exact rel
        rw [card_compl,Fintype.card_fin,← eq]
        have := onSlot _ _ hp
        omega
    obtain ⟨f,used,ok⟩ := bySlots (r := Prod.fst) proper univ (palette a skip want) short
    have bij (x : E) : Function.Bijective (fun t => f (x,t)) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨fun t u h => congrArg Prod.snd (ok (x,t) (mem_univ _) (x,u)
        (mem_univ _) (Or.inr rfl) h),rfl⟩
    let π (x : E) := Equiv.ofBijective _ (bij x)
    refine ⟨π,?_,?_,?_⟩
    · intro x y t u i h k eq
      exact Prod.mk.inj (ok (x,t) (mem_univ _) (y,u) (mem_univ _)
        (Or.inl (by simp [endpoint,h,k])) eq)
    · intro x t i h
      change f (x,t) ∉ skip i
      simpa [palette,h] using used (x,t) (mem_univ _)
    intro x c hc
    obtain ⟨t,ht⟩ := (π x).surjective c
    cases h : a x t with
    | some i => exact ⟨t,i,h,ht⟩
    | none =>
      have ex : f (x,t) ∉ want x := by simpa [palette,h] using used (x,t) (mem_univ _)
      change f (x,t) = c at ht
      exact False.elim (ex (ht.symm ▸ hc))

end RotaHighGirth.Growing.Palette
