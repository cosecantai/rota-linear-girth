module
public import RotaHighGirth.LossPath

/-! Sending a removable occurrence along all allowed same-row exchanges. -/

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

theorem Path.fan (h : Arena M U k A C F row) (q : Scale n k b L)
    (small : W.card ≤ b) (p : Path M C F row s W j S D G)
    (mem : x ∈ G) (can : removable M D x)
    (len : S.card ≤ t') (upper : t' ≤ L+4)
    (clear : 4000*b ≤ (misses (A (row x)) (M.closure D)).card) :
    1000*b ≤ (destinations (land M U C F row s W t') x).card := by
  let T := misses (A (row x)) (M.closure D)
  have find (y : E) (hy : y ∈ T) : ∃ i, y ∈ F i :=
    (h.home _ y (mem_filter.mp hy).1).2
  choose f good using find
  let g (y : E) := if hy : y ∈ T then f y hy else j
  have ok (y : E) (hy : y ∈ T) : y ∈ F (g y) := by simpa [g,hy] using good y hy
  have same (y : E) (hy : y ∈ T) : row y = row x := (h.home _ y (mem_filter.mp hy).1).1
  have inj : Set.InjOn g ↑T := by
    intro y hy z hz eq
    exact h.unique (g z) (eq ▸ ok y hy) (ok z hz) ((same y hy).trans (same z hz).symm)
  have allowed : T.image g ⊆ destinations (land M U C F row s W t') x ∪ (S ∪ W) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    by_cases ex : g y ∈ S ∪ W
    · exact mem_union_right _ ex
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨h.sub j (h.free j (p.sub mem)),y,j,S,D,G,p,len,mem,can,
      fun a => ex (mem_union_left _ a),fun a => ex (mem_union_right _ a),
      ok y hy,same y hy,(mem_filter.mp hy).2⟩⟩)
  have le := (card_le_card allowed).trans (card_union_le ..)
  rw [card_image_of_injOn inj] at le
  have v := card_union_le S W
  have l := q.depth
  have l' := Nat.le_mul_of_pos_left (L+5) q.pos
  change 4000*b ≤ T.card at clear
  omega

theorem Arena.seed (h : Arena M U k A C F row) (q : Scale n k b L)
    (small : W.card ≤ b) (deficit : rank M (C s) < n)
    (clear : ∀ i, 4000*b ≤ (misses (A i) (M.closure (C s))).card) :
    ∃ x ∈ U, 1000*b ≤ (destinations (land M U C F row s W 1) x).card := by
  obtain ⟨x,hx,can⟩ := h.law.start (h.sub s) sdiff_subset (h.ind s)
    (by rwa [h.size])
  obtain ⟨xc,no⟩ := mem_sdiff.mp hx
  have xf : x ∈ F s := by_contra (fun bad => no (mem_sdiff.mpr ⟨xc,bad⟩))
  exact ⟨x,h.sub s xc,Path.fan h q small .start xf can (by simp) (by omega) (clear _)⟩

theorem Arrivals.send (h : Arena M U k A C F row) (q : Scale n k b L)
    (small : W.card ≤ b) (r : Arrivals M U A C F (land M U C F row s W t') row b)
    (fresh : Fresh M A C F b) (len : t' ≤ L+3)
    (mem : x ∈ pool M C F (land M U C F row s W t') row) :
    1000*b ≤ (destinations (land M U C F row s W (t'+1)) x).card := by
  obtain ⟨j,_,reach⟩ := mem_biUnion.mp mem
  obtain ⟨y,yf,opened⟩ := mem_biUnion.mp reach
  obtain ⟨S,D,G,p,size,xg,can,span⟩ := r.extend h yf opened
  obtain ⟨_,_,z,hit,_⟩ := mem_filter.mp opened
  refine p.fan h q small xg can size (by omega) ?_
  rw [span]
  exact fresh j y yf ((r.drop j y yf z hit).essential (h.free j yf)) _

end RotaHighGirth.Growing.Loss
