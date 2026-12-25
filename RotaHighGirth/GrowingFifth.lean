module
public import RotaHighGirth.GrowingOverlap

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

/-- A stronger omission count when every label occurs in at most a quarter of rows. -/
theorem Fitted.jointQuarter {F : Active M n} (fit : Fitted F B G L O u v)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (cap : ∀ e, 0 < freq B e → 4 * freq B e ≤ n) :
    ∃ w, F.I.card ≤ 2*(F.missing (cols G w)).card ∧
      (F.missing (cols G w)).card ≤ (cols G w \ F.B).card := by
  let A (e : E) := univ.filter fun j => e ∈ cols G j
  have bound (e : E) : 4*(A e).card ≤ n := by
    change 4 * freq (cols G) e ≤ n
    rw [fit.opt.proper.frequency (fun i => baseSize rk (rows i))]
    by_cases h : 0 < freq B e
    · exact cap e h
    · omega
  have pair (x : E) : n ≤ 2*(univ.filter fun j =>
      x ∉ cols G j ∧ F.b x ∉ cols G j).card := by
    have eq : (A x ∪ A (F.b x))ᶜ =
        (univ.filter fun j => x ∉ cols G j ∧ F.b x ∉ cols G j) := by
      ext j
      simp [A]
    rw [← eq,card_compl,Fintype.card_fin]
    have := card_union_le (A x) (A (F.b x))
    have := bound x
    have := bound (F.b x)
    omega
  have choose : ∃ w ∈ (univ : Finset (Fin n)), F.I.card ≤ 2*(F.missing (cols G w)).card := by
    apply exists_le_of_sum_le ⟨u,mem_univ _⟩
    unfold Active.missing
    rw [← mul_sum,countEdges,mul_sum,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
      mul_comm n]
    simpa using sum_le_sum (s := F.I) (fun x _ => pair x)
  obtain ⟨w,_,hw⟩ := choose
  exact ⟨w,hw,missingDistance F rk (fit.opt.proper.size w)⟩

/-- The smaller cutoff from the disjoint case works even for overlap up to 20%.
For large k it suffices to take n at least 24 k² and 1200 k. -/
theorem fifth (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (hk : 1 ≤ k) (scale : 24*k*k ≤ n) (floor : 400 ≤ n)
    (large : 2 < k → 1200*k ≤ n) (cap : ∀ e, 5*freq B e ≤ n) : Full M B := by
  by_cases early : k ≤ 2
  · apply boundedMultiplicity rk rows
    · intro C circ
      exact le_trans (ENat.natCast_le_natCast.mpr (show n-1 ≤ n-k+1 by omega)) (hg C circ)
    · intro e _
      have := cap e
      omega
  have wide := large (by omega)
  have none : ((univ.biUnion B).filter fun e => 9*n < 20*freq B e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have := cap e
    have := (mem_filter.mp he).2
    omega
  apply viaBoost rk rows hg hk scale (by omega) (by simp [none])
  intro L O G' u' v' F' fit' lock many
  obtain ⟨w,hm,hd⟩ := fit'.jointQuarter rk rows (fun e _ => by have := cap e; omega)
  have non : (F'.missing (cols G' w)).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := non
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hx
  have path := fit'.path _ hi
  have wu : w ≠ u' := by rintro rfl; exact h1 (mem_sdiff.mp path.mem).1
  have wv : w ≠ v' := by rintro rfl; exact h2 (mem_sdiff.mp path.symm.mem).1
  obtain ⟨D,loss⟩ := fit'.branches rk rows hg lock wu wv
  have ht := Nat.mul_le_mul_left D.X.card (show 90 ≤ F'.I.card by omega)
  have hd' := Nat.mul_le_mul_left D.X.card (show 90 ≤ (cols G' w \ F'.B).card by omega)
  apply D.contradiction rk hg hk <;> omega

/-- In particular, the 400 k² statement for disjoint rows needs only a cap of n/5. -/
theorem fifthGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard)
    (hk : 1 ≤ k) (scale : 400*k*k ≤ n)
    (cap : ∀ e, 5*(univ.filter fun i => e ∈ B i).card ≤ n) :
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  have sq := Nat.mul_le_mul_left (400*k) hk
  have large (h : 2 < k) : 1200*k ≤ n := by
    have := Nat.mul_le_mul_left (400*k) (show 3 ≤ k by omega)
    omega
  obtain ⟨G,pg,base⟩ := fifth rk rows girth hk (by nlinarith only [scale]) (by omega) large cap
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
