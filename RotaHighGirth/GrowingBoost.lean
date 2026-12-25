module

public import RotaHighGirth.GrowingFan

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v : Fin n}
variable {L : Fin n → Finset (Fin n)} {F : Active M n}

/-- Each occurrence outside the basis F.B stays outside the closure of
the new bad column in all but at most k of the possible transfers.
Count this directly on an input row Y. -/
theorem rowOutside (F : Active M n) (rk : M.eRank = n) (hg : Girth M n k)
    (many : 3*k ≤ F.I.card) {Y : Finset E} (ground : (Y : Set E) ⊆ M.E) :
    2*F.I.card*(Y \ F.B).card ≤
      3 * ∑ i ∈ F.I, away Y (M.closure (F.B.erase (F.b i))) := by
  let P (i x : E) := x ∉ M.closure (F.B.erase (F.b i))
  have good (x : E) (hx : x ∈ Y \ F.B) :
      2*F.I.card ≤ 3*(F.I.filter fun i => P i x).card := by
    obtain ⟨hy,hb⟩ := mem_sdiff.mp hx
    let T := F.I.filter fun i => ¬P i x
    have exc : T.card ≤ k := by
      apply Growing.twoExceptions rk hg F.base (ground hy) hb T F.b
        (F.inj.mono (coe_subset.mpr (filter_subset _ _)))
      · exact fun i h => (mem_sdiff.mp (F.dst i (mem_filter.mp h).1)).1
      · exact fun _ h => not_not.mp (mem_filter.mp h).2
    have both := card_filter_add_card_filter_not (s := F.I) (fun i => P i x)
    unfold T at exc
    omega
  have cnt := sum_le_sum good
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm,← mul_sum,← countEdges F.I (Y \ F.B) P] at cnt
  refine cnt.trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
  intro i _
  exact card_le_card (filter_subset_filter (P i) sdiff_subset)

/-- A single transfer makes the new deficient closure miss at least a
third of the input occurrences. Each possible transfer is tested against
the same prescribed rows. -/
theorem boostIndex (F : Active M n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (many : 3*k ≤ F.I.card) (nonempty : F.I.Nonempty)
    (spread : ∀ U : Finset E, U.card = n → n*n ≤ 2*(∑ i, (B i \ U).card)) :
    ∃ i ∈ F.I, n*n ≤ 3*∑ j, away (B j) (M.closure (F.B.erase (F.b i))) := by
  have cnt := sum_le_sum (s := univ) (fun j _ =>
    rowOutside F rk hg many (rows j).subset_ground)
  rw [← mul_sum,← mul_sum,sum_comm] at cnt
  apply exists_le_of_sum_le nonempty
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum]
  apply le_trans _ cnt
  have h := Nat.mul_le_mul_left F.I.card (spread F.B (baseSize rk F.base))
  nlinarith only [h]

/-- Amplify a family with 3k active paths to one with at least n/4.
Conservation of occurrences lets us choose the partner in the new grid
itself, including the two columns just changed. -/
theorem Fitted.boost (fit : Fitted F B G L O u v) (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k) (many : 3*k ≤ F.I.card) (large : 36*k ≤ n)
    (spread : ∀ U : Finset E, U.card = n → n*n ≤ 2*(∑ i, (B i \ U).card)) :
    ∃ G' u' v', ∃ F' : Active M n, Fitted F' B G' L O u' v' ∧ n ≤ 4*F'.I.card := by
  have hk : 0 < k := by
    by_contra! no
    exact fit.dep.not_indep (Growing.smallIndep hg F.ground (by rw [F.size]; omega))
  obtain ⟨i,hi,low⟩ := boostIndex F rk rows hg many (card_pos.mp (by omega)) spread
  let G' := move G u v (F.P i)
  obtain ⟨opt,_,second⟩ := fit.step rk hi
  have bad : M.Dep (cols G' v) := by rw [show cols G' v = F.moved i from second]; exact F.movedDep hi
  have close : M.closure (cols G' v) = M.closure (F.B.erase (F.b i)) :=
    (congrArg (fun A : Finset E => M.closure (A : Set E)) second).trans (F.movedClosure hi)
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin n)))
    (f := fun _ => n) (g := fun j => 3 * away (cols G' j) (M.closure (cols G' v)))
    ⟨u,mem_univ _⟩ (by
      rw [← mul_sum,awaySum opt.proper (fun x => baseSize rk (rows x)),close,
        sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
      exact low)
  unfold G' at hj
  obtain ⟨F',fit',bound⟩ := opt.fan rk rows hg lock bad j (by omega)
  exact ⟨G',v,j,F',fit',by omega⟩

/-- The active pairs that meet the exception set H may be discarded.
Each of the remaining pairs is absent in at least one tenth of all columns. -/
theorem Fitted.jointHeavy (fit : Fitted F B G L O u v)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (H : Finset E) (small : 100*H.card ≤ n)
    (cap : ∀ e ∉ H, 20 * freq B e ≤ 9*n) (many : n ≤ 4*F.I.card) :
    ∃ w, F.I.card ≤ 12*(F.missing (cols G w)).card ∧
      (F.missing (cols G w)).card ≤ (cols G w \ F.B).card := by
  let X := F.I.filter fun x => x ∉ H ∧ F.b x ∉ H
  have left : (F.I.filter fun x => x ∈ H).card ≤ H.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have right : (F.I.filter fun x => F.b x ∈ H).card ≤ H.card := by
    rw [← card_image_iff.mpr (F.inj.mono (coe_subset.mpr (filter_subset _ _)))]
    apply card_le_card
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hx).2
  have cover : F.I ⊆ X ∪ ((F.I.filter fun x => x ∈ H) ∪ (F.I.filter fun x => F.b x ∈ H)) := by
    intro x hx
    by_cases a : x ∈ H
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,a⟩))
    by_cases b : F.b x ∈ H
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,b⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hx,a,b⟩)
  have count : F.I.card ≤ X.card + 2*H.card := by
    refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
    exact (card_union_le ..).trans (by omega)
  let A (e : E) := univ.filter fun j => e ∈ cols G j
  have bound (e : E) (he : e ∉ H) : 20*(A e).card ≤ 9*n := by
    change 20 * freq (cols G) e ≤ 9*n
    rw [fit.opt.proper.frequency (fun i => baseSize rk (rows i))]
    exact cap e he
  have pair (x : E) (hx : x ∈ X) : n ≤ 10*(univ.filter fun j =>
      x ∉ cols G j ∧ F.b x ∉ cols G j).card := by
    have eq : (A x ∪ A (F.b x))ᶜ =
        (univ.filter fun j => x ∉ cols G j ∧ F.b x ∉ cols G j) := by
      ext j
      simp [A]
    rw [← eq,card_compl,Fintype.card_fin]
    have := card_union_le (A x) (A (F.b x))
    have := bound x (mem_filter.mp hx).2.1
    have := bound (F.b x) (mem_filter.mp hx).2.2
    omega
  let miss (j : Fin n) := X.filter fun x => x ∉ cols G j ∧ F.b x ∉ cols G j
  have choose : ∃ w ∈ (univ : Finset (Fin n)), X.card ≤ 10*(miss w).card := by
    apply exists_le_of_sum_le ⟨u,mem_univ _⟩
    unfold miss
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_comm n,← mul_sum,
      countEdges,mul_sum]
    simpa using sum_le_sum pair
  obtain ⟨w,_,hw⟩ := choose
  have inc : miss w ⊆ F.missing (cols G w) := filter_subset_filter _ (filter_subset _ _)
  have := card_le_card inc
  exact ⟨w,by omega,missingDistance F rk (fit.opt.proper.size w)⟩

end RotaHighGirth.Growing
