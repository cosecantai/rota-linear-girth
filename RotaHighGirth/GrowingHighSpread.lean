module
public import RotaHighGirth.GrowingLargeParameters
public import RotaHighGirth.GrowingSpreadInitial
public import RotaHighGirth.GrowingSwitch

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k h r : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v : Fin n}
variable {L : Fin n → Finset (Fin n)} {F : Active M n} {H : Finset E} {S : Finset (Fin n)}

/-- A dependent column respecting the projected marks lies in a flat
that omits enough occurrences to start the sequence of transfers. -/
theorem firstPartner (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (pg : Proper B G) (dep : M.Dep (cols G u)) (hk : 1 ≤ k) (sq : k*k ≤ h)
    (escape : ∀ T : Set E, M.closure T = T →
      2*(k+1)*(∑ i, away (B i) T) ≤ 1000*h*n → (↑(cols G u) : Set E) ⊆ T → M.E ⊆ T) :
    ∃ v, 6*k ≤ away (cols G v) (M.closure (cols G u)) := by
  let T := M.closure (cols G u)
  have low : 1000*h*n < 2*(k+1)*(∑ i, away (B i) T) := by
    by_contra! bad
    have sub := escape T (by simp [T]) bad (M.subset_closure _ dep.subset_ground)
    have compact := misses rk dep (pg.size u) (rows u)
    have zero : away (B u) T = 0 := by
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ he => (mem_filter.mp he).2
        (sub ((rows u).subset_ground (mem_filter.mp he).1)))
    change 1 ≤ away (B u) T at compact
    omega
  have scale : 2*(k+1)*(6*k) ≤ 1000*h := by nlinarith
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin n)))
    (f := fun _ => 6*k) (g := fun v => away (cols G v) T) ⟨u,mem_univ _⟩ (by
      rw [awaySum pg (fun i => baseSize rk (rows i)),sum_const,card_univ,
        Fintype.card_fin,Nat.nsmul_eq_mul,mul_comm n]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*(k+1))
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ scale).trans low.le)
  exact ⟨v,hv⟩

variable {q b l w g a m : ℕ}

theorem LargeParameters.full (p : LargeParameters n k h q b l w g a m)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (spread : Request.SpreadRows B (1000*h)) : Full M B := by
  have gap := p.gap
  have narrow := p.narrow
  have pk := p.pk
  have le : k*n ≤ h*h := (Nat.mul_le_mul_right n (show k ≤ 100*k by omega)).trans p.quadratic
  obtain ⟨D,O,L,S,_,dense,pg,lock,span,ss,pairs⟩ := Request.spreadInitial rk rows hg spread
    pk p.kh le p.big p.cube narrow p.colours p.few p.cutoff p.slots p.small p.groups
    p.pos p.space p.conflict p.risk p.room p.load
  let H := (univ.biUnion B).filter fun x => n < freq B x+h
  have heavy (x : E) (hx : x ∈ H) : n ≤ freq B x+h := (mem_filter.mp hx).2.le
  have light (x : E) (hx : x ∉ H) : freq B x+h ≤ n := by
    by_contra! bad
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < freq B x by omega)
    exact hx (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩,bad⟩)
  have few := ss.trans_lt p.slots
  obtain ⟨G₀,p₀,kept,fixed,good⟩ := balanceHeavy pg (fun i => baseSize rk (rows i))
    lock S H heavy (by omega) (by omega) (by omega)
  have ref : Balanced B G₀ L H S k h :=
    ⟨p₀,lock,good,few.le,pk,gap,p.quadratic,narrow,spread⟩
  have same (j : Fin n) : (L j).image (G₀ j) = (L j).image (O j) :=
    image_congr fun i hi => kept j hi
  have joint : Joint G₀ L S H b l := by
    intro x y hx hy ax ay
    simp only [same] at ax ay
    refine (pairs x y (light x hx) (light y hy) ax ay).trans (card_le_card ?_)
    intro j hj
    obtain ⟨js,xx,yy⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨js,by rw [cols,fixed j js]; exact ⟨xx,yy⟩⟩
  obtain ⟨G,opt⟩ := minimizeDistance M p₀ L
  refine ⟨G,opt.proper,?_⟩
  intro u
  apply baseOfSize rk (opt.proper.size u)
  by_contra fail
  have dep := (not_indep_iff (opt.proper.ground rows u)).mp fail
  obtain ⟨v,hv⟩ := firstPartner rk rows opt.proper dep pk p.square (by
    intro T closed cost sub
    apply (span u).trans
    refine (M.closure_subset_closure (Set.union_subset ?_ (dense T closed cost))).trans closed.subset
    rw [← same]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← opt.keep u hi]
    exact sub (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨F,fit,margin⟩ := opt.fan rk rows hg lock dep v (by omega) (by decide)
  exact ref.impossible rk rows hg joint p.popular p.joint (ss.symm ▸ p.loss :
    w*S.card ≤ 100*k*n) p.many p.wide fit (by omega)

/-- Part II. Every set of at most n labels misses at least 1000hn entries. -/
theorem highSpread (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (hk : 1 ≤ k) (slow : k^5 ≤ n) (large : 10^100 ≤ n) (narrow : 1000*h ≤ n)
    (scale : 10^24*k*n^3 ≤ h^4) (spread : Request.SpreadRows B (1000*h)) : Full M B := by
  obtain ⟨q,b,l,w,g,a,m,p⟩ := largeParameters hk slow large narrow scale
  exact p.full rk rows hg spread

end RotaHighGirth.Growing
