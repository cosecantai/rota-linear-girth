module

public import RotaHighGirth.GrowingDense
public import RotaHighGirth.GrowingFan

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

/-- A deficient column protected by the core misses enough entries to force many
independent path choices in a single partner. The statement has no cap. -/
theorem farPartner (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (pg : Proper B G) (dep : M.Dep (cols G u))
    (escape : ∀ H : Set E, M.closure H = H →
      (∑ i, away (B i) H) * (4*k) < n*n → (↑(cols G u) : Set E) ⊆ H → M.E ⊆ H) :
    ∃ v, n ≤ away (cols G v) (M.closure (cols G u)) * (4*k) := by
  let H := M.closure (cols G u)
  have low : n*n ≤ (∑ i, away (B i) H) * (4*k) := by
    by_contra! bad
    have sub := escape H (by simp [H]) bad (M.subset_closure _ dep.subset_ground)
    have compact := misses rk dep (pg.size u) (rows u)
    have zero : away (B u) H = 0 := by
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ h => (mem_filter.mp h).2
        (sub ((rows u).subset_ground (mem_filter.mp h).1)))
    change 1 ≤ away (B u) H at compact
    omega
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin n)))
    (f := fun _ => n) (g := fun v => away (cols G v) H * (4*k)) ⟨u,mem_univ _⟩ (by
      rw [← sum_mul,awaySum pg (fun i => baseSize rk (rows i)),sum_const,card_univ,
        Fintype.card_fin,Nat.nsmul_eq_mul]
      exact low)
  exact ⟨v,hv⟩

/-- Final counting comparison after three-column selection. -/
theorem margins {t d m w a : ℕ} (hk : 1 ≤ k) (scale : 100000*k*k ≤ n)
    (low : n ≤ a*(4*k)) (supply : a ≤ t+3*k)
    (many : t ≤ 10*m) (dist : m ≤ d) (loss : m ≤ w+2*k) :
    100*k ≤ t ∧ 100*k ≤ d ∧ 100*(k+1) ≤ w ∧ 10*n ≤ w*t ∧ 10*n ≤ w*d := by
  have ha : 25000*k ≤ a := Nat.le_of_mul_le_mul_right (by
    nlinarith only [low,scale]) hk
  have left : n ≤ 50*k*w := by
    nlinarith only [low,Nat.mul_le_mul_right k (show a ≤ 50*w/4 by omega),
      Nat.mul_le_mul_right k (show 4*a ≤ 50*w by omega)]
  have ht : 500*k ≤ t := by omega
  have hd : 500*k ≤ d := by omega
  exact ⟨by omega,by omega,by omega,by nlinarith only [left,Nat.mul_le_mul_left w ht],
    by nlinarith only [left,Nat.mul_le_mul_left w hd]⟩

/-- Once a proper arrangement respecting the projected bases has been obtained,
the only use of the multiplicity cap here is to find the third column. -/
theorem finish (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (hk : 1 ≤ k) (scale : 100000*k*k ≤ n)
    (cap : ∀ e, 0 < freq B e → 20 * freq B e ≤ 9*n)
    (pg : Proper B O) (lock : ∀ j, (L j).card ≤ k)
    (escape : ∀ j, ∀ H : Set E, M.closure H = H →
      (∑ i, away (B i) H) * (4*k) < n*n → (↑((L j).image (O j)) : Set E) ⊆ H → M.E ⊆ H) :
    Full M B := by
  obtain ⟨G,opt⟩ := minimize M pg L
  refine ⟨G,opt.proper,?_⟩
  intro u
  apply baseOfSize rk (opt.proper.size u)
  by_contra fail
  have dep := (not_indep_iff (opt.proper.ground rows u)).mp fail
  obtain ⟨v,hv⟩ := farPartner (k := k) rk rows opt.proper dep (by
    intro H closed small sub
    apply escape u H closed small
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [← opt.keep u hi]
    exact sub (mem_image_of_mem _ (mem_univ _)))
  have big : 4*k < away (cols G v) (M.closure (cols G u)) := by
    by_contra! h
    nlinarith only [hv,scale,Nat.mul_le_mul_right (4*k) h,Nat.mul_pos hk hk]
  obtain ⟨F,fit,fa⟩ := opt.fan rk rows hg lock dep v big
  obtain ⟨w,hm,hd⟩ := fit.joint rk rows cap
  have non : (F.missing (cols G w)).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := non
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hx
  have path := fit.path _ hi
  have wu : w ≠ u := by rintro rfl; exact h1 (mem_sdiff.mp path.mem).1
  have wv : w ≠ v := by rintro rfl; exact h2 (mem_sdiff.mp path.symm.mem).1
  obtain ⟨D,loss⟩ := fit.branches rk rows hg lock wu wv
  obtain ⟨a,b,c,d,e⟩ := margins hk scale hv fa hm hd loss
  exact D.contradiction rk hg hk a b c d e

end RotaHighGirth.Growing
