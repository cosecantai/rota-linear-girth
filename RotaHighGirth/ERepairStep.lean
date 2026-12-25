module
public import RotaHighGirth.ERepairDispatch

/-! One step of the two-level induction. A common donor moves the original
family forward. An exceptional donor restarts from a single witness. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}
variable {T W J : Finset (Fin n)} {U H : Fin n → Grid n E}
  {m s a u f w a' v t : ℕ} {q : Fin n → ℕ}

theorem ruleStep (p : Setting M B O L G₀ k c P D b A C)
    (pos : 0 < m) (high : m ≤ 2*k) (pay : b+9*u ≤ s)
    (vpos : 0 < v) (vhigh : v ≤ 2*k) (vpay : b+9*t ≤ s)
    (legal : f ≤ A) (vary : w ≤ A) (localCap : a ≤ A)
    (sufficient : n*(w+(f+1)+9*m*D) + h*(a+a*(10*v*D)) < P*n*h)
    (normal : Route M B O L G₀ k b A C m a u f w (h = 2*k))
    (restart : Route M B O L G₀ k b A C v 0 t f 0 (v = 2*k)) :
    Rule M B O L G₀ k C h a s f w := by
  classical
  intro q X Z I W U V d few bound
  obtain ⟨F,S,sup⟩ := p.supply X
  let test := fun i l x => x ∈ S l ∧ x ∉ M.closure (cols (U i) X) ∧
      (h = 2*k → ¬ Essential M (cols (U i) X) (U i X l))
  have avail : n*(W.card+(insert X Z).card+9*m*D) + I.card*(a+a*(10*v*D)) <
      ∑ l, ((B l).filter fun x => ∃ i ∈ I, test i l x).card := by
    apply lt_of_lt_of_le _ (d.supply p sup)
    apply lt_of_le_of_lt _ sufficient
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ d.size)
    apply Nat.mul_le_mul_left
    have := card_insert_le X Z
    omega
  have free (i) (hi : i ∈ I) (l Y) (mem : U i Y l ∈ S l) : l ∉ L X ∧ l ∉ L Y := by
    obtain ⟨a,b⟩ := sup.free _ _ mem
    exact ⟨a,fun h => b Y h (d.keeps i hi Y h).symm⟩
  rcases donorCount (W:=W) (Z:=insert X Z) (r:=9*m*D) (z:=10*v*D) test d.ref d.close (by convert! avail using 1;congr! 4) with ⟨Y,away,J,many,good⟩|⟨i,hi,Y,away,J,many,good⟩
  · have : Nonempty (Fin n) := ⟨X⟩
    choose! σ hi eq nice using (fun i h => (good i h).2)
    have avail' (i) (h : i ∈ J) : i ∉ L X ∧ i ∉ L Y :=
      free _ (hi i h) i Y (by rw [eq i h];exact (nice i h).1)
    exact d.dispatch p σ pos high pay normal few bound legal vary localCap
      d.ref d.locks away many.le hi (fun i h => d.close _ (hi i h))
      (fun i a j b => d.agree _ (hi i a) _ (hi j b)) eq (fun i h => (good i h).1)
      (fun i h => (avail' i h).1) (fun i h => (avail' i h).2)
      (fun i h => (nice i h).2.1) (fun e i h => (nice i h).2.2 e)
  let bad := univ.filter fun l => Essential M (cols (U i) X) (U i X l)
  let T := if v = 2*k then J \ bad else J
  have ts : T ⊆ J := by unfold T;split;exact sdiff_subset;exact Subset.refl _
  have enough : 9*v*D ≤ T.card := by
    unfold T
    split
    · rename_i eq
      have low : rank M (cols (U i) X) < n := by
        have := d.cap
        have := d.deficit i hi
        omega
      have hbad : bad.card < k := inactiveBound p.hg (d.proper i hi) p.rows low
      have le : J.card ≤ (J \ bad).card + bad.card := card_le_card_sdiff_add_card
      have strong := Nat.mul_le_mul_left v p.ratio
      linarith
    linarith
  have ready (l) (hl : l ∈ T) : l ∉ L X ∧ l ∉ L Y :=
    free i hi l Y (good l (ts hl)).2.1
  exact d.dispatch p (fun _ => i) vpos vhigh vpay restart few
    (W':=∅) (by simp) legal (by omega) (by omega) (d.proper _ hi) (d.keeps _ hi) away
    enough (fun _ _ => hi) (fun _ _ => (cells_self _).le) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => notMem_empty _) (fun l hl => (ready l hl).1)
    (fun l hl => (ready l hl).2) (fun l hl => (good l (ts hl)).2.2.1) (by
      intro eq l hl h
      rw [show T = J \ bad by simp [T,eq]] at hl
      exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨mem_univ _,h⟩))

end RotaHighGirth.Growing.ESpread
