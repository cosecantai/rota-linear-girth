module
public import RotaSmallExcess.Theorem

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- A label proposes its eligible edge of largest slot. -/
private def Top (P : Z → Y → Prop) (s : Z → Y → ℕ) (z : Z) (j : Y) : Prop :=
  P z j ∧ ∀ k, P z k → s z k ≤ s z j

private def Distinct (P : Z → Y → Prop) (s : Z → Y → ℕ) : Prop :=
  ∀ z j k, P z j → P z k → s z j = s z k → j = k

private def Stable (P : Z → Y → Prop) (s : Z → Y → ℕ) (m : Z → Y → Prop) : Prop :=
  (∀ z j, m z j → P z j) ∧
  (∀ z j k, m z j → m z k → j = k) ∧
  (∀ j z w, m z j → m w j → z = w) ∧
  ∀ z j, P z j → (∃ k, m z k ∧ s z j < s z k) ∨ (∃ w, m w j ∧ s w j ≤ s z j)

private theorem stableMatching (P : Z → Y → Prop) (s : Z → Y → ℕ)
    (dst : Distinct P s) : ∃ m, Stable P s m := by
  by_cases clash : ∃ z w j, z ≠ w ∧ Top P s z j ∧ Top P s w j
  · have pair : ∃ z w j, z ≠ w ∧ Top P s z j ∧ Top P s w j ∧ s z j ≤ s w j := by
      obtain ⟨z,w,j,h,ht,hu⟩ := clash
      rcases le_total (s z j) (s w j) with h'|h'
      · exact ⟨z,w,j,h,ht,hu,h'⟩
      · exact ⟨w,z,j,h.symm,hu,ht,h'⟩
    obtain ⟨z,w,j,h,ht,hu,h'⟩ := pair
    let Q (v : Z) (k : Y) := P v k ∧ (v,k) ≠ (w,j)
    obtain ⟨m,sub,rows,cols,cover⟩ := stableMatching Q s
      (fun v k l hk hl => dst v k l hk.1 hl.1)
    refine ⟨m, fun v k hv => (sub v k hv).1, rows,cols,?_⟩
    intro v k hv
    by_cases he : (v,k) = (w,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rcases cover z k ⟨ht.1,by simp [h]⟩ with ⟨l,hl,hlt⟩ | ⟨u,hu,hle⟩
      · exact False.elim ((not_lt_of_ge (ht.2 l (sub z l hl).1)) hlt)
      · exact Or.inr ⟨u,hu,hle.trans h'⟩
    exact cover v k ⟨hv,he⟩
  refine ⟨Top P s, fun _ _ h => h.1,?_,?_,?_⟩
  · intro z j k hj hk
    exact dst z j k hj.1 hk.1 (le_antisymm (hk.2 j hj.1) (hj.2 k hk.1))
  · exact fun j z w hz hw => by_contra fun h => clash ⟨z,w,j,h,hz,hw⟩
  · intro z j hj
    obtain ⟨k,hk,hm⟩ := exists_max_image (univ.filter (P z)) (s z)
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have hk' : Top P s z k :=
      ⟨(mem_filter.mp hk).2,fun l hl => hm l (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩
    rcases (hk'.2 j hj).eq_or_lt with h|h
    · obtain rfl := dst z j k hj hk'.1 h
      exact Or.inr ⟨z,hk',le_rfl⟩
    exact Or.inl ⟨k,hk',h⟩
termination_by num (fun a : Z × Y => P a.1 a.2)
decreasing_by
  have t := num_remove (w,j) (fun a : Z × Y => P a.1 a.2)
  simp only [hu.1,bit_true] at t
  have hq : num (fun a : Z × Y => Q a.1 a.2) + 1 = num (fun a : Z × Y => P a.1 a.2) := by
    simpa only [Q,and_comm,Prod.mk.eta] using t
  exact hq.le

private def Enough (A : Z → X → Prop) (P : Z → Y → Prop) (s : Z → Y → ℕ) : Prop :=
  ∀ z j, P z j →
    num (fun k => P z k ∧ s z j < s z k) +
    num (fun w => P w j ∧ s w j ≤ s z j) ≤ num (A z)

private theorem prune {P : Z → Y → Prop} {A : Z → X → Prop} {s : Z → Y → ℕ}
    (h : Enough A P s) {x : X} {m : Z → Y → Prop}
    (hm : Stable (fun z j => P z j ∧ A z x) s m) :
    Enough (fun z y => y ≠ x ∧ A z y) (fun z j => P z j ∧ ¬m z j) s := by
  intro z j h'
  let L (k : Y) := P z k ∧ s z j < s z k
  let R (w : Z) := P w j ∧ s w j ≤ s z j
  let N (w : Z) := m w j
  have le : num L + num R ≤ num (A z) := h z j h'.1
  have eq := num_remove x (A z)
  have cost : bit (A z x) ≤ num (fun k => L k ∧ m z k) + num (fun w => R w ∧ N w) := by
    by_cases hx : A z x
    · simp only [hx,bit_true]
      rcases hm.2.2.2 z j ⟨h'.1,hx⟩ with ⟨k,hk,hs⟩|⟨w,hw,hs⟩
      · have : 0 < num (fun k => L k ∧ m z k) := num_pos.mpr ⟨k,⟨(hm.1 z k hk).1,hs⟩,hk⟩
        omega
      · have : 0 < num (fun w => R w ∧ N w) := num_pos.mpr ⟨w,⟨(hm.1 w j hw).1,hs⟩,hw⟩
        omega
    · simp [hx]
  have ll := num_split L (m z)
  have rr := num_split R N
  rw [num_ext (q := fun k => L k ∧ ¬ m z k) (by intro k; unfold L; tauto),
      num_ext (q := fun w => R w ∧ ¬N w) (by intro w; unfold R N; tauto)]
  dsimp only
  omega

private theorem atMostOne {p : Z → Prop} (h : ∀ z w, p z → p w → z = w) : num p ≤ 1 := by
  by_cases hp : 0 < num p
  · obtain ⟨z,hz⟩ := num_pos.mp hp
    exact (num_of_unique hz (fun w hw => h w z hw hz)).le
  · omega

private theorem colourAux (A : Z → X → Prop) (P : Z → Y → Prop) (s : Z → Y → ℕ)
    (dst : Distinct P s) (enough : Enough A P s) :
    ∃ T : X → Y → Z → Prop, (∀ i j, num (T i j) ≤ 1) ∧
      (∀ i z, num (fun j => T i j z) ≤ bit (A z i)) ∧
      (∀ j z, num (fun i => T i j z) = bit (P z j)) := by
  by_cases h : ∃ z j, P z j
  · obtain ⟨v,k,hvk⟩ := h
    have pos : 0 < num (A v) := by
      have e := enough v k hvk
      have ne : 0 < num (fun w => P w k ∧ s w k ≤ s v k) := num_pos.mpr ⟨v,hvk,le_rfl⟩
      omega
    obtain ⟨x,hx⟩ := num_pos.mp pos
    obtain ⟨m,hm⟩ := stableMatching (fun z j => P z j ∧ A z x) s
      (fun z j k hj hk => dst z j k hj.1 hk.1)
    let Q (z : Z) (j : Y) := P z j ∧ ¬ m z j
    have eq : ∃ z j, m z j := by
      rcases hm.2.2.2 v k ⟨hvk,hx⟩ with ⟨j,hj,_⟩|⟨w,hw,_⟩
      · exact ⟨v,j,hj⟩
      · exact ⟨w,k,hw⟩
    obtain ⟨T,cell,row,col⟩ := colourAux (fun z y => y ≠ x ∧ A z y) Q s
      (fun z j k hj hk => dst z j k hj.1 hk.1) (prune enough hm)
    refine ⟨fun i j z => if i = x then m z j else T i j z,?_,?_,?_⟩
    · intro i j
      by_cases hi : i = x
      · simp only [hi,↓reduceIte]
        exact atMostOne (hm.2.2.1 j)
      · simpa [hi] using cell i j
    · intro i z
      by_cases hi : i = x
      · subst i
        simp only [↓reduceIte]
        by_cases hz : A z x
        · rw [show bit (A z x) = 1 by simp [hz]]
          exact atMostOne (hm.2.1 z)
        · have empty : m z = fun _ => False := by
            ext j; exact iff_false_intro (fun h => hz (hm.1 z j h).2)
          simp [empty]
      · simpa [hi] using row i z
    · intro j z
      have no : ¬ T x j z := by
        intro h'
        have lo : 0 < num (fun j => T x j z) := num_pos.mpr ⟨j,h'⟩
        have hi := row x z
        simp at hi; omega
      have e : num (fun t => t ≠ x ∧ (if t = x then m z j else T t j z)) =
          num (fun i => T i j z) := by
        apply num_ext; intro t; by_cases ht : t = x <;> simp [ht,no]
      rw [← num_remove x,e,col]
      by_cases hm' : m z j
      · simp [Q,hm',(hm.1 z j hm').1]
      · simp [Q,hm']
  push Not at h
  exact ⟨fun _ _ _ => False, by simp, by simp, by simp [h]⟩
termination_by num (fun a : Z × Y => P a.1 a.2)
decreasing_by
  obtain ⟨u,l,hu⟩ := eq
  have t := num_split (fun a : Z × Y => P a.1 a.2) (fun a => m a.1 a.2)
  have hp : 0 < num (fun a : Z × Y => P a.1 a.2 ∧ m a.1 a.2) :=
    num_pos.mpr ⟨(u,l),(hm.1 u l hu).1,hu⟩
  omega

/-- Preference list colouring, with ties allowed on the column side
if all ties count against the list-size budget. -/
theorem colourRequests (B : X → Z → Prop) (C : Y → Z → Prop) (p : Z → Prop)
    (freq : ∀ z, num (fun i => B i z) = num (fun j => C j z))
    (s : Z → Y → ℕ)
    (dst : ∀ z j k, C j z → C k z → p z → s z j = s z k → j = k)
    (slots : ∀ z j, C j z → p z →
      num (fun k => C k z ∧ s z j < s z k) +
      num (fun w => (C j w ∧ p w) ∧ s w j ≤ s z j) ≤ num (fun i => B i z)) :
    ∃ T, Placed B C p T := by
  let A (z : Z) (i : X) := B i z ∧ p z
  let P (z : Z) (j : Y) := C j z ∧ p z
  have en : Enough A P s := by
    intro z j hj
    have hz := hj.2
    simpa [P,A,hz] using slots z j hj.1 hz
  obtain ⟨T,cell,row,col⟩ := colourAux A P s
    (fun z j k hj hk => dst z j k hj.1 hk.1 hj.2) en
  refine ⟨T,cell,?_,col⟩
  intro i z
  have e : num (P z) = num (A z) := by by_cases hz : p z <;> simp [P,A,hz,freq z]
  have totals : ∑ i, num (fun j => T i j z) = ∑ i, bit (A z i) := by
    rw [num_exchange (fun i j => T i j z)]
    simp only [col, ←num_sum,e]
  exact (sum_eq_sum_iff_of_le (fun i _ => row i z)).mp totals i (mem_univ i)

end RotaSmallExcess
