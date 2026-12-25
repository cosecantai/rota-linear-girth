module

public import RotaSmallExcess.Triangles

/-!
# Triangle completion with unequal active parts

In Part I.6 the active rows, columns and labels have slightly different
sizes. Eliminate the excess vertices of each part by finite matchings.
This reduces the problem to the equal-size triangle threshold.
-/

@[expose] public section
namespace RotaHighGirth.Growing
open RotaSmallExcess

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

private def rotateParts (G : Graph X Y Z) : Graph Y Z X where
  xy := G.yz
  xz j i := G.xy i j
  yz l i := G.xz i l

omit [Fintype X] in
private theorem reverseSide {a : X → Prop} {r : X → Y → Prop} {s : X → Z → Prop}
    {d : ℕ} (h : Side a r s d) : Side a s r d :=
  ⟨fun i => (h.eq i).symm, fun i hi => (h.low i hi).trans_eq (h.eq i),
    fun i hi => (h.eq i).symm.trans (h.off i hi)⟩

private theorem rotateBalance {G : Graph X Y Z} {a : X → Prop} {b : Y → Prop}
    {c : Z → Prop} {u v w : ℕ} (h : Balanced G a b c u v w) :
    Balanced (rotateParts G) b c a v w u :=
  ⟨reverseSide h.y, reverseSide h.z, h.x⟩

private theorem unrotateParts {G : Graph X Y Z} (h : Decomposes (rotateParts G)) :
    Decomposes G := by
  obtain ⟨T,hT⟩ := h
  exact ⟨fun i j l => T j l i, fun i j => hT.xz j i, fun i l => hT.yz l i, hT.xy⟩

omit [Fintype X] in
private theorem lowerSide {a : X → Prop} {r : X → Y → Prop} {s : X → Z → Prop}
    {d d' : ℕ} (h : Side a r s d) (small : d' ≤ d) : Side a r s d' :=
  ⟨h.eq, fun i hi => small.trans (h.low i hi), h.off⟩

/-- With at least 99 percent of n vertices active on each side, it is
enough to assume the triangle threshold for equal active parts. -/
theorem unequalTriangles {n N : ℕ} (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (G : Graph X Y Z) (a : X → Prop) (b : Y → Prop) (c : Z → Prop)
    (nx : Fintype.card X ≤ n) (ny : Fintype.card Y ≤ n)
    (nz : 100*Fintype.card Z ≤ 101*n)
    (ax : 99*n ≤ 100*num a) (by' : 99*n ≤ 100*num b) (cz : 99*n ≤ 100*num c)
    (bal : Balanced G a b c (n - n/100) (n - n/100) (n - n/100)) :
    Decomposes G := by
  let d := n - n/100
  let D := n - n/10
  let e := n + n/100 - D
  let x := num a - d
  let y := num b - d
  let z := num c - d
  have := num_bound a
  have := num_bound b
  have := num_bound c
  -- Each side needs one unit of extra degree per future removal on
  -- either of the other two sides.
  have init : Balanced G a b c (D+z+y) (D+z+x) (D+y+x) :=
    ⟨lowerSide bal.x (by omega), lowerSide bal.y (by omega), lowerSide bal.z (by omega)⟩
  apply eliminateX (d := d) (k := x) (e := e) init (by omega) (by omega) (by omega) (by omega)
  intro G₁ a₁ ha h₁
  apply unrotateParts
  apply eliminateX (d := d) (k := y) (e := e) (rotateBalance h₁)
    (by omega) (by omega) (by omega) (by omega)
  intro G₂ b₂ hb h₂
  apply unrotateParts
  apply eliminateX (d := d) (k := z) (e := e) (rotateBalance h₂)
    (by omega) (by omega) (by omega) (by omega)
  intro G₃ c₃ hc h₃
  exact ext G₃ c₃ a₁ b₂ D (hc.trans hb.symm) (ha.trans hb.symm)
    (by omega) (by omega) h₃

end RotaHighGirth.Growing
