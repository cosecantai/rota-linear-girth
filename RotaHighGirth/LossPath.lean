module
public import RotaHighGirth.LossExpand

/-! A path retains the original free occurrences still available at its endpoint. Its length budget is the number of columns already visited. -/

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

inductive Path (M : Matroid E) (C F : Fin n → Finset E) (row : E → Fin n)
    (s : Fin n) (W : Finset (Fin n)) :
    Fin n → Finset (Fin n) → Finset E → Finset E → Prop
  | start : Path M C F row s W s {s} (C s) (F s)
  | next {j i : Fin n} {S : Finset (Fin n)} {D G : Finset E} {x y : E} (p : Path M C F row s W j S D G)
      (free : x ∈ G) (can : removable M D x)
      (fresh : i ∉ S) (ready : i ∉ W) (target : y ∈ F i) (same : row y = row x)
      (escape : y ∉ M.closure D) (drop : loses M (C i) x y) :
      Path M C F row s W i (insert i S) (replaced (C i) x y) ((F i).erase y)

theorem Path.sub (p : Path M C F row s W j S D G) : G ⊆ F j := by
  cases p with
  | start => exact Subset.rfl
  | next => exact erase_subset ..

theorem Path.here (p : Path M C F row s W j S D G) : j ∈ S := by
  cases p <;> simp

theorem Path.inside (h : Arena M U k A C F row) (p : Path M C F row s W j S D G) :
    G ⊆ D := by
  cases p with
  | start => exact h.free _
  | next _ _ _ _ _ _ _ _ _ =>
    intro z hz
    exact mem_insert_of_mem <| mem_erase.mpr
      ⟨(mem_erase.mp hz).1,h.free _ (mem_erase.mp hz).2⟩

def Flight (M : Matroid E) (C F : Fin n → Finset E) (row : E → Fin n)
    (s : Fin n) (W : Finset (Fin n)) (t : ℕ) (i : Fin n) (x y : E) :=
  ∃ j S D G, Path M C F row s W j S D G ∧ S.card ≤ t ∧ x ∈ G ∧ removable M D x ∧
    i ∉ S ∧ i ∉ W ∧ y ∈ F i ∧ row y = row x ∧ y ∉ M.closure D

def land (M : Matroid E) (U : Finset E) (C F : Fin n → Finset E) (row : E → Fin n)
    (s : Fin n) (W : Finset (Fin n)) (t : ℕ) (i : Fin n) :=
  U.filter fun x => ∃ y, Flight M C F row s W t i x y

def Stalled (M : Matroid E) (C F : Fin n → Finset E) (row : E → Fin n)
    (s : Fin n) (W : Finset (Fin n)) (t : ℕ) :=
  ∀ i x y, Flight M C F row s W t i x y → loses M (C i) x y

def Fresh (M : Matroid E) (A C F : Fin n → Finset E) (b : ℕ) :=
  ∀ j, ∀ y ∈ F j, y ∉ M.closure ((C j).erase y) →
    ∀ i, 4000*b ≤ (misses (A i) (M.closure ((C j).erase y))).card

theorem incomingFlight (h : Arena M U k A C F row) (yf : y ∈ F i)
    (hx : x ∈ incoming row (land M U C F row s W t') i y) :
    Flight M C F row s W t' i x y := by
  obtain ⟨a,e⟩ := mem_filter.mp hx
  obtain ⟨z,j,S,D,G,p,size,mem,can,fr,ok,tgt,same,esc⟩ := (mem_filter.mp a).2
  have eq := h.unique i tgt yf (same.trans e)
  subst z
  exact ⟨j,S,D,G,p,size,mem,can,fr,ok,tgt,same,esc⟩

theorem Stalled.lands (h : Arena M U k A C F row) (fresh : Fresh M A C F b)
    (stop : Stalled M C F row s W (L+4)) (le : t' ≤ L+4) :
    Arrivals M U A C F (land M U C F row s W t') row b := by
  have drop (i) (y) (yf : y ∈ F i) (x)
      (hx : x ∈ incoming row (land M U C F row s W t') i y) : loses M (C i) x y := by
    obtain ⟨j,S,D,G,p,size,rest⟩ := incomingFlight h yf hx
    exact stop i x y ⟨j,S,D,G,p,size.trans le,rest⟩
  refine ⟨?_,drop,?_⟩
  · intro i x hx
    obtain ⟨xu,y,j,S,D,G,p,_,mem,_,fr,_,tgt,same,_⟩ := mem_filter.mp hx
    have ne : j ≠ i := by rintro rfl; exact fr p.here
    exact ⟨h.old j x (p.sub mem),xu,disjoint_left.mp (h.sep j i ne) (h.free j (p.sub mem)),
      memMates.mpr ⟨y,tgt,same⟩⟩
  intro i y yf ex
  obtain ⟨x,hx⟩ := ex
  exact fresh i y yf ((drop i y yf x hx).essential (h.free i yf)) _

theorem Arrivals.extend (h : Arena M U k A C F row)
    (r : Arrivals M U A C F (land M U C F row s W t') row b)
    (yf : y ∈ F j) (hx : x ∈ opens M C F (land M U C F row s W t') row j y) :
    ∃ S D G, Path M C F row s W j S D G ∧ S.card ≤ t'+1 ∧ x ∈ G ∧ removable M D x ∧
      M.closure D = M.closure ((C j).erase y) := by
  obtain ⟨xf,ne,z,hz,can⟩ := mem_filter.mp hx
  obtain ⟨i,S,D,G,p,size,mem,able,fr,ok,tgt,same,esc⟩ := incomingFlight h yf hz
  have d := r.drop j y yf z hz
  refine ⟨_,_,_,p.next mem able fr ok tgt same esc d,?_,mem_erase.mpr ⟨ne,xf⟩,can,
    d.span (h.free _ yf) (h.law.ground (r.loc j z (mem_filter.mp hz).1).2.1)⟩
  rw [card_insert_of_notMem fr]
  omega

end RotaHighGirth.Growing.Loss
