module
public import RotaSmallExcess.Triangles

public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- A partial array fills distinct cells and realizes exactly the row
and column requests for the labels selected by p. -/
structure Placed (B : X → Z → Prop) (C : Y → Z → Prop) (p : Z → Prop)
    (T : X → Y → Z → Prop) : Prop where
  cell : ∀ i j, num (T i j) ≤ 1
  row : ∀ i l, num (fun j => T i j l) = bit (B i l ∧ p l)
  col : ∀ j l, num (fun i => T i j l) = bit (C j l ∧ p l)

variable {B : X → Z → Prop} {C : Y → Z → Prop} {p : Z → Prop} {T : X → Y → Z → Prop}

@[expose] def vacancy (T : X → Y → Z → Prop) (i : X) (j : Y) : Prop := num (T i j) = 0

private theorem countVacant (A : Z → Prop) (t : Y → Z → Prop)
    (single : ∀ j, num (t j) ≤ 1)
    (req : ∀ l, num (fun j => t j l) = bit (A l ∧ p l)) :
    num (fun j => num (t j) = 0) + num (fun l => A l ∧ p l) = Fintype.card Y := by
  have h : num (fun l => A l ∧ p l) = ∑ j, num (t j) := by
    rw [num_exchange t, num_sum]; simp only [req]
  rw [h,num_sum,← sum_add_distrib]
  have one (j : Y) : bit (num (t j) = 0) + num (t j) = 1 := by
    have := single j
    by_cases hj : num (t j) = 0
    · simp [hj]
    · simp [hj]; omega
  simp [one]

theorem Placed.vacantRow (h : Placed B C p T) (i : X) :
    num (vacancy T i) + num (fun l => B i l ∧ p l) = Fintype.card Y :=
  countVacant (B i) (T i) (h.cell i) (h.row i)

theorem Placed.vacantCol (h : Placed B C p T) (j : Y) :
    num (fun i => vacancy T i j) + num (fun l => C j l ∧ p l) = Fintype.card X :=
  countVacant (C j) (fun i => T i j) (fun i => h.cell i j) (h.col j)

theorem Placed.freeRow (h : Placed B C p T) (i : X) :
    Fintype.card Y ≤ num (vacancy T i) + num p :=
  (h.vacantRow i).symm.trans_le (Nat.add_le_add_left
    (num_mono (fun _ => And.right)) _)

theorem Placed.freeCol (h : Placed B C p T) (j : Y) :
    Fintype.card X ≤ num (fun i => vacancy T i j) + num p :=
  (h.vacantCol j).symm.trans_le (Nat.add_le_add_left
    (num_mono (fun _ => And.right)) _)

private theorem joinLine {t m : X → Prop} {b p q : Prop}
    (ht : num t = bit (b ∧ p)) (hm : num m = bit (b ∧ q)) (hpq : ¬(p ∧ q)) :
    num (fun i => t i ∨ m i) = bit (b ∧ (p ∨ q)) := by
  have sep (i : X) (hi : t i) (hi' : m i) : False := by
    have h₁ := num_pos.mpr (show ∃ x, t x from ⟨i,hi⟩)
    have h₂ := num_pos.mpr (show ∃ x, m x from ⟨i,hi'⟩)
    rw [ht] at h₁; rw [hm] at h₂
    by_cases hp : p
    · have hq : ¬q := fun hq => hpq ⟨hp,hq⟩
      simp [hq] at h₂
    · simp [hp] at h₁
  rw [num_union sep,ht,hm]
  by_cases hb : b <;> by_cases hp : p <;> by_cases hq : q <;> simp_all [bit]

theorem Placed.merge {q : Z → Prop} {U : X → Y → Z → Prop}
    (h : Placed B C p T) (g : Placed B C q U)
    (apart : ∀ l, ¬(p l ∧ q l)) (free : ∀ i j l, U i j l → vacancy T i j) :
    Placed B C (fun l => p l ∨ q l) (fun i j l => T i j l ∨ U i j l) := by
  constructor
  · intro i j
    by_cases he : vacancy T i j
    · have empty (l : Z) : ¬ T i j l := fun hl =>
        (Nat.ne_of_gt (num_pos.mpr ⟨l,hl⟩)) he
      simpa [empty] using g.cell i j
    · have empty (l : Z) : ¬ U i j l := fun hl => he (free i j l hl)
      simpa [empty] using h.cell i j
  · exact fun i l => joinLine (h.row i l) (g.row i l) (apart l)
  · exact fun j l => joinLine (h.col j l) (g.col j l) (apart l)

/-- Add one label using a perfect matching in the unoccupied cells.
No target is changed. -/
theorem Placed.extend (h : Placed B C p T) (l : Z) (hl : ¬p l)
    (same : num (fun i => B i l) = num (fun j => C j l))
    (large : 2 * num p ≤ num (fun i => B i l)) :
    ∃ U, Placed B C (fun z => p z ∨ z = l) U := by
  obtain ⟨m,hm⟩ := matching same (fun i _ => h.freeRow i) (fun j _ => h.freeCol j) large
  let U (i : X) (j : Y) (z : Z) := z = l ∧ m i j
  have g : Placed B C (fun z => z = l) U := by
    constructor
    · intro i j
      exact (num_singleton l (fun _ => m i j)).trans_le (bit_le _)
    · intro i z
      by_cases hz : z = l
      · subst z; simpa [U] using hm.row i
      · simp [U,hz]
    · intro j z
      by_cases hz : z = l
      · subst z; simpa [U] using hm.col j
      · simp [U,hz]
  exact ⟨_,h.merge g (by rintro z ⟨hz,rfl⟩; exact hl hz)
    (fun i j _ he => hm.inside i j he.2)⟩

def residual (B : X → Z → Prop) (C : Y → Z → Prop) (p : Z → Prop)
    (T : X → Y → Z → Prop) : Graph X Y Z where
  xy := vacancy T
  xz i l := B i l ∧ ¬p l
  yz j l := C j l ∧ ¬p l

/-- The incidence graph of the vacancies and the two remaining sets of requests. -/
theorem Placed.balanced {n k d u v : ℕ} (h : Placed B C p T)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n)
    (rows : ∀ i, num (B i) = n) (cols : ∀ j, num (C j) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (np : num p = k)
    (high : ∀ l, ¬p l → n ≤ num (fun i => B i l) + d)
    (left : u + k ≤ n) (right : v + d ≤ n) :
    Balanced (residual B C p T) (fun _ => True) (fun _ => True) (fun l => ¬p l) u u v := by
  refine ⟨⟨?_,?_,by simp⟩,⟨?_,?_,by simp⟩,⟨?_,?_,?_⟩⟩
  · intro i
    exact Nat.add_right_cancel ((h.vacantRow i).trans
      (ny.trans (((num_split (B i) p).trans (rows i)).symm)))
  · intro i _
    have := h.freeRow i
    change u ≤ num (vacancy T i)
    omega
  · intro j
    exact Nat.add_right_cancel ((h.vacantCol j).trans
      (nx.trans (((num_split (C j) p).trans (cols j)).symm)))
  · intro j _
    have := h.freeCol j
    change u ≤ num (fun i => vacancy T i j)
    omega
  · intro l; by_cases hp : p l <;> simp [residual,hp,freq l]
  · intro l hl
    have h' : ¬p l := hl
    simp only [residual, h', not_false_eq_true, and_true]
    have := high l h'
    omega
  · intro l hl
    have h' : p l := by simpa using hl
    simp [residual,h']

/-- Recover the full basis grid by reading the unique label in every occupied cell. -/
theorem Placed.read (h : Placed B C (fun _ => True) T)
    (rows : ∀ i, num (B i) = Fintype.card Y) :
    ∃ f : X → Y → Z, (∀ i, Set.range (f i) = {l | B i l}) ∧
      (∀ j, Set.range (fun i => f i j) = {l | C j l}) ∧
      (∀ i, Function.Injective (f i)) ∧ (∀ j, Function.Injective (fun i => f i j)) := by
  have all (i : X) (j : Y) : ∃ l, T i j l := by
    apply num_pos.mp
    by_contra! he
    have e : vacancy T i j := Nat.eq_zero_of_le_zero he
    have occ := num_pos.mpr (show ∃ j, vacancy T i j from ⟨j,e⟩)
    have h' := h.vacantRow i
    simp only [and_true,rows] at h'
    omega
  choose f hf using all
  have spec (i : X) (j : Y) (l : Z) : f i j = l ↔ T i j l := by
    refine ⟨fun h' => h' ▸ hf i j, fun hl => ?_⟩
    exact (num_uniq ((h.cell i j).antisymm
      (num_pos.mpr ⟨l,hl⟩))).unique (hf i j) hl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i
    ext l; simp only [Set.mem_range, Set.mem_ofPred_eq, spec, ← num_pos, h.row, and_true]
    by_cases he : B i l <;> simp [he]
  · intro j
    ext l; simp only [Set.mem_range, Set.mem_ofPred_eq, spec, ← num_pos, h.col, and_true]
    by_cases he : C j l <;> simp [he]
  · intro i j j' he
    have hc := h.row i (f i j')
    have hu := num_uniq ((hc.trans_le (bit_le _)).antisymm
      (num_pos.mpr ⟨j',hf i j'⟩))
    exact hu.unique ((spec i j _).1 he) (hf i j')
  · intro j i i' he
    have hc := h.col j (f i' j)
    have hu := num_uniq ((hc.trans_le (bit_le _)).antisymm
      (num_pos.mpr ⟨i',hf i' j⟩))
    exact hu.unique ((spec i j _).1 he) (hf i' j)

/-- Complete the placement without moving any occupied cell. -/
theorem Placed.completeAt {n q k d N₀ : ℕ} {P : ℕ → ℕ → Prop}
    (external : TriangleBound P N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nz : Fintype.card Z = n+q)
    (rows : ∀ i, num (B i) = n) (cols : ∀ j, num (C j) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (h : Placed B C p T) (np : num p = k)
    (high : ∀ l, ¬p l → n ≤ num (fun i => B i l) + d)
    (hk : q ≤ k) (ht : k-q ≤ n) (enough : N₀ ≤ n-(k-q))
    (small : 5 * max k (d+(k-q)) ≤ n-(k-q))
    (bound : P (n-(k-q)) (n-(k-q)-max k (d+(k-q)))) :
    ∃ U, Placed B C (fun _ => True) U ∧ ∀ i j z, T i j z → U i j z := by
  let t := k-q
  let D := n-t-max k (d+t)
  have hG : Balanced (residual B C p T) (fun _ => True) (fun _ => True)
      (fun l => ¬p l) (D+t) (D+t) (D+t+t) :=
    h.balanced nx ny rows cols freq np high (by dsimp [D,t]; omega) (by dsimp [D,t]; omega)
  have nc : num (fun l => ¬p l) = n-t := by have := num_not p; dsimp [t]; omega
  obtain ⟨U,hU⟩ := reduceToEqualParts (D := D) external nx ny nz nc ht
    (by omega) (by dsimp [D,t]; omega) bound enough hG
  have h' : Placed B C (fun l => ¬p l) U :=
    ⟨fun i j => (hU.xy i j).trans_le (bit_le _), hU.xz,hU.yz⟩
  have hf (i : X) (j : Y) (l : Z) (he : U i j l) : vacancy T i j := by
    by_contra hne
    have hm := num_pos.mpr (show ∃ z, U i j z from ⟨l,he⟩)
    rw [hU.xy] at hm
    simp [residual,hne] at hm
  have merged := h.merge h' (by simp) hf
  rw [show (fun l => p l ∨ ¬p l) = (fun _ => True) by ext l; exact iff_true_intro (em _)] at merged
  exact ⟨_,merged,fun _ _ _ he => Or.inl he⟩

/-- Completion at the 2% frequency test, including unequal part sizes. -/
theorem Placed.complete {n q k d N₀ : ℕ}
    (external : TriangleThreshold N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nz : Fintype.card Z = n+q)
    (rows : ∀ i, num (B i) = n) (cols : ∀ j, num (C j) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (h : Placed B C p T) (np : num p = k)
    (high : ∀ l, ¬p l → n ≤ num (fun i => B i l) + d)
    (hk : q ≤ k) (hk' : 25*k ≤ 4*n) (hn : 2*N₀ ≤ n)
    (dk : 1000*k ≤ 199*(n-(k-q))) (dd : 1000*(d+(k-q)) ≤ 199*(n-(k-q))) :
    ∃ U, Placed B C (fun _ => True) U := by
  obtain ⟨U,hU,_⟩ := h.completeAt (P := fun N D => 801*N ≤ 1000*D) external nx ny nz
    rows cols freq np high hk (by omega) (by omega) (by omega) (by omega)
  exact ⟨U,hU⟩

end RotaSmallExcess
