module
public import RotaSmallExcess.Incidence

public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- A simple tripartite graph. Vertices outside the active parts are isolated. -/
structure Graph (X Y Z : Type) where
  xy : X → Y → Prop
  xz : X → Z → Prop
  yz : Y → Z → Prop

/-- A set of triangles covers every edge once and every nonedge zero times. -/
structure Covers (G : Graph X Y Z) (T : X → Y → Z → Prop) : Prop where
  xy : ∀ i j, num (T i j) = bit (G.xy i j)
  xz : ∀ i l, num (fun j => T i j l) = bit (G.xz i l)
  yz : ∀ j l, num (fun i => T i j l) = bit (G.yz j l)

@[expose] def Decomposes (G : Graph X Y Z) : Prop := ∃ T, Covers G T

/-- Each active vertex has equal degrees into the other two parts, both at least d. -/
structure Side (a : X → Prop) (r : X → Y → Prop) (s : X → Z → Prop) (d : ℕ) : Prop where
  eq : ∀ i, num (r i) = num (s i)
  low : ∀ i, a i → d ≤ num (r i)
  off : ∀ i, ¬ a i → num (r i) = 0

structure Balanced (G : Graph X Y Z) (a : X → Prop) (b : Y → Prop) (c : Z → Prop)
    (u v w : ℕ) : Prop where
  x : Side a G.xy G.xz u
  y : Side b (fun j i => G.xy i j) G.yz v
  z : Side c (fun l i => G.xz i l) (fun l j => G.yz j l) w

/-- Decompose every locally balanced graph whose part size and minimum
degree satisfy the given condition. Inactive vertices are isolated. -/
@[expose] def TriangleBound (P : ℕ → ℕ → Prop) (N₀ : ℕ) : Prop :=
  ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (G : Graph X Y Z)
    (a : X → Prop) (b : Y → Prop) (c : Z → Prop) (D : ℕ),
    num a = num c → num b = num c → N₀ ≤ num c → P (num c) D →
      Balanced G a b c D D D → Decomposes G

/-- The exact external input at density 801/1000. -/
@[expose] def TriangleThreshold (N₀ : ℕ) : Prop :=
  TriangleBound (fun n d => 801 * n ≤ 1000 * d) N₀

variable {a : X → Prop} {b : Y → Prop} {c : Z → Prop} {u v w : ℕ} {G : Graph X Y Z}

omit [Fintype X] in
private theorem Side.active {r : X → Y → Prop} {s : X → Z → Prop}
    (h : Side a r s u) {i j} (e : r i j) : a i := by
  by_contra hi
  exact (Nat.ne_of_gt (num_pos.mpr ⟨j,e⟩)) (h.off i hi)

omit [Fintype X] in
/-- The balancing invariant after deleting a vertex in an opposite part. -/
private theorem Side.shrink {r : X → Y → Prop} {s m : X → Z → Prop}
    (h : Side a r s (u+1)) (j : Y)
    (hm : ∀ i l, m i l → s i l) (hr : ∀ i, num (m i) = bit (r i j)) :
    Side a (fun i j' => j' ≠ j ∧ r i j') (fun i l => s i l ∧ ¬m i l) u := by
  constructor
  · intro i
    have h₁ := num_remove j (r i)
    have h₂ := num_split (s i) (m i)
    rw [num_ext (p := fun l => s i l ∧ m i l) (q := m i)
      (fun l => ⟨And.right, fun he => ⟨hm i l he,he⟩⟩), hr] at h₂
    have := h.eq i
    omega
  · intro i hi
    have := bit_le (r i j)
    have := h.low i hi
    have := num_remove j (r i)
    omega
  · intro i hi
    have := h.off i hi
    have := num_remove j (r i)
    omega

private def eraseX (G : Graph X Y Z) (i : X) (m : Y → Z → Prop) : Graph X Y Z where
  xy i' j := i' ≠ i ∧ G.xy i' j
  xz i' l := i' ≠ i ∧ G.xz i' l
  yz j l := G.yz j l ∧ ¬m j l

private theorem Balanced.erase (h : Balanced G a b c u (v+1) (w+1)) (i : X)
    {m : Y → Z → Prop} (hm : Matches (G.xy i) (G.xz i) G.yz m) :
    Balanced (eraseX G i m) (fun i' => i' ≠ i ∧ a i') b c u v w := by
  refine ⟨?_, h.y.shrink i hm.inside hm.row,
    h.z.shrink (m := fun l j => m j l) i (fun _ _ => hm.inside _ _) hm.col⟩
  constructor
  · intro i'
    by_cases he : i' = i <;> simp [eraseX,he,h.x.eq]
  · intro i' hi; simpa [eraseX,hi.1] using h.x.low i' hi.2
  · intro i' hi
    by_cases he : i' = i
    · simp [eraseX,he]
    · simpa [eraseX,he] using h.x.off i' (fun h' => hi ⟨he,h'⟩)

private theorem unerase {i : X} {m : Y → Z → Prop}
    (hm : Matches (G.xy i) (G.xz i) G.yz m) (sol : Decomposes (eraseX G i m)) :
    Decomposes G := by
  obtain ⟨T,hT⟩ := sol
  refine ⟨fun i' j l => if i' = i then m j l else T i' j l,?_,?_,?_⟩
  · intro i' j
    by_cases h : i' = i
    · subst i'; simpa using hm.row j
    · simpa [eraseX,h] using hT.xy i' j
  · intro i' l
    by_cases h : i' = i
    · subst i'; simpa using hm.col l
    · simpa [eraseX,h] using hT.xz i' l
  · intro j l
    have h := hT.yz j l
    have ht : ¬T i j l := by
      intro he
      have hn := num_pos.mpr (show ∃ k, T i j k from ⟨l,he⟩)
      rw [hT.xy] at hn
      simp [eraseX] at hn
    have H := num_remove i (fun i' => if i' = i then m j l else T i' j l)
    have e : num (fun i' => i' ≠ i ∧ (if i' = i then m j l else T i' j l)) =
        num (fun i' => T i' j l) := by
      apply num_ext; intro i'; by_cases he : i' = i <;> simp [he,ht]
    rw [e,h] at H
    rw [← H]
    by_cases hm' : m j l
    · simp [eraseX,hm',hm.inside j l hm']
    · simp [eraseX,hm']

/-- Delete x-side vertices, obtaining all their triangles by finite matchings. -/
theorem eliminateX {d k e : ℕ} (h : Balanced G a b c u (v+k) (w+k))
    (size : num a = d+k) (large : 2*e ≤ u)
    (by' : Fintype.card Z ≤ v+e) (bz : Fintype.card Y ≤ w+e)
    (finish : ∀ (G' : Graph X Y Z) (a' : X → Prop), num a' = d →
      Balanced G' a' b c u v w → Decomposes G') :
    Decomposes G := by
  induction k generalizing G a with
  | zero => exact finish G a size h
  | succ k ih =>
    obtain ⟨i,hi⟩ := num_pos.mp (show 0 < num a by omega)
    have l (j : Y) (hj : G.xy i j) : Fintype.card Z ≤ num (G.yz j) + e := by
      have h₁ := h.y.low j (h.y.active hj)
      rw [h.y.eq] at h₁
      omega
    have r (z : Z) (hz : G.xz i z) : Fintype.card Y ≤ num (fun j => G.yz j z) + e := by
      have h₁ := h.z.low z (h.z.active hz)
      rw [h.z.eq] at h₁
      omega
    obtain ⟨m,hm⟩ := matching (h.x.eq i) l r (large.trans (h.x.low i hi))
    apply unerase hm
    apply ih (h.erase i hm)
    have hnum := num_remove i a
    rw [show bit (a i) = 1 by simp [hi]] at hnum
    omega

private def flip (G : Graph X Y Z) : Graph Y X Z where
  xy j i := G.xy i j
  xz := G.yz
  yz := G.xz

private theorem Balanced.flipGraph (h : Balanced G a b c u v w) :
    Balanced (flip G) b a c v u w :=
  ⟨h.y, h.x, funSide⟩ where
    funSide : Side c (fun l j => G.yz j l) (fun l i => G.xz i l) w :=
      ⟨fun l => (h.z.eq l).symm, fun l hl => (h.z.low l hl).trans_eq (h.z.eq l),
        fun l hl => (h.z.eq l).symm.trans (h.z.off l hl)⟩

private theorem unflip (h : Decomposes (flip G)) : Decomposes G := by
  obtain ⟨T,hT⟩ := h
  exact ⟨fun i j l => T j i l,fun i j => hT.xy j i,hT.yz,hT.xz⟩

/-- Remove t rows, then t columns. Each elimination produces full triangles,
and the final graph has equal parts and sufficient partite minimum degree. -/
theorem reduceToEqualParts {n q t D N₀ : ℕ} {P : ℕ → ℕ → Prop}
    (external : TriangleBound P N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nz : Fintype.card Z = n+q) (nc : num c = n-t)
    (nt : t ≤ n) (small : 5*(t+q) ≤ n-t) (large : 4*(n-t) ≤ 5*D)
    (bound : P (n-t) D) (enough : N₀ ≤ n-t)
    (h : Balanced G (fun _ => True) (fun _ => True) c
      (D+t) (D+t) (D+t+t)) : Decomposes G := by
  apply eliminateX (v := D) (w := D+t) (d := n-t) (k := t) (e := n+q-D) h
  · rw [num_one]; omega
  · omega
  · omega
  · omega
  intro G' a' ha h'
  apply unflip
  apply eliminateX (v := D) (w := D) (d := n-t) (k := t) (e := n+q-D) h'.flipGraph
  · rw [num_one]; omega
  · omega
  · omega
  · omega
  intro G'' b' hb h''
  exact external G'' b' a' c D (hb.trans nc.symm) (ha.trans nc.symm)
    (by rwa [nc]) (by rwa [nc]) h''

end RotaSmallExcess
