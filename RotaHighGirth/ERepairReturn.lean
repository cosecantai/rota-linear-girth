module
public import RotaHighGirth.ERepairRun

/-! Return to the common target after processing every receiver. The
incoming entry lies outside the original target flat, so a failure to
gain rank gives another family with distinct private lost labels. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {T W J : Finset (Fin n)} {U H : Fin n → Grid n E}
  {m s a u : ℕ} {q : Fin n → ℕ}

theorem Run.solve (p : Setting M B O L G₀ k c P D b A C)
    (d : Run M B O L G₀ D b A C q V X Y I Z W U m a s)
    (pos : 0 < m) (high : m ≤ 2*k) (budget : b+9*u ≤ s)
    (call : Follow M B O L G₀ k b A C X I Z W U m a u) :
    Solvable M B O L q Z I U s := by
  obtain ⟨T,sub,sz,H,ready⟩ := d.receivers p pos high budget call
  have ij (i) (hi : i ∈ T) := d.op.sub (sub hi)
  have cap := Nat.mul_le_mul_right u d.op.cap
  have cost (i) (hi : i ∈ T) : cells (U i) (H i) ≤ b+8*u :=
    (ready i hi).cost.trans (Nat.add_le_add_left cap _)
  have meets (i) (hi : i ∈ T) (j) (hj : j ∉ insert X Z) : q j ≤ rank M (cols (H i) j) :=
    (ready i hi).meets j (by simpa using hj)
  by_cases hit : ∃ i ∈ T, q X ≤ rank M (cols (H i) X)
  · obtain ⟨i,hi,h⟩ := hit
    refine ⟨i,ij i hi,H i,(ready i hi).proper,(ready i hi).locks,(ready i hi).fixed,
      ?_,(cost i hi).trans (by omega)⟩
    intro l hl
    by_cases eq : l = X
    · exact eq.symm ▸ h
    exact meets i hi l (by simp [eq,hl])
  push Not at hit
  have xx : X ∈ insert X d.op.R := mem_insert_self ..
  let lost := fun i => d.op.lost i X
  let gain := fun i => d.op.gain i X
  have same (i) (hi : i ∈ T) : H i X = d.op.U i X := (ready i hi).same X (mem_insert_self ..)
  have eq (i) (hi : i ∈ T) :
      cols (H i) X = insert (gain i) ((cols (U i) X).erase (lost i)) := by
    rw [show cols (H i) X = cols (d.op.U i) X by rw [cols,same i hi];rfl]
    exact d.op.replace i (sub hi) X xx
  have g := fun i hi => (ready i hi).proper.ground p.rows X
  have loss (i) (hi : i ∈ T) : rank M (cols (H i) X) = rank M (cols (U i) X) ∧
      Essential M (cols (U i) X) (lost i) ∧ lost i ∉ M.closure (cols (H i) X) := by
    apply targetLoss (d.op.remove i (sub hi) X xx) (g i hi) (eq i hi)
    · unfold gain
      rw [d.op.incoming i (sub hi)]
      exact d.pre.outside i (ij i hi)
    have := d.deficit i (ij i hi)
    have := hit i hi
    omega
  have nz : T.Nonempty := card_pos.mp (by omega)
  rcases call with ⟨_,_,_,active⟩|rule
  · obtain ⟨i,hi⟩ := nz
    exact (d.op.active i (sub hi) (active i (ij i hi)) (loss i hi).2.1).elim
  have sep := lossFamily (U:=H) (X:=X) p.rk lost gain (fun i => cols (U i) X)
    ((d.op.distinct X xx).mono (coe_subset.mpr sub))
    (fun i hi l hl => d.op.common i (sub hi) l (sub hl)) eq
    (fun i hi => (d.pre.proper i (ij i hi)).ground p.rows _) g
    (fun i hi => (loss i hi).2.2)
  obtain ⟨W',size,agree⟩ := newVariation (U:=U) (H:=d.op.U) (X:=X) (W:=W) sz
    (fun i hi => d.op.cost i (sub hi)) (fun i hi l hl => d.pre.agree i (ij i hi) l (ij l hl))
  have top : q X ≤ n := by
    obtain ⟨i,hi⟩ := nz
    have := d.deficit i (ij i hi)
    have := d.pre.deficient i (ij i hi)
    omega
  have fam : Family M B O L G₀ q X Z T W' H V k m (a+b+8*u) u C := by
    refine ⟨nz,sz.le,pos,high,top,d.pre.allowX,d.pre.ref,d.pre.locks,
      fun i hi => (ready i hi).proper,fun i hi => (ready i hi).locks,?_,?_,?_,?_,meets,?_,?_⟩
    · intro i hi
      have := d.near i (ij i hi)
      have := (cells_triangle G₀ (U i) (H i)).trans (Nat.add_le_add_left (cost i hi) _)
      omega
    · intro i hi
      exact (cells_triangle V (U i) (H i)).trans
        ((Nat.add_le_add (d.close i (ij i hi)) (cost i hi)).trans (by omega))
    · intro i hi l hl r hr
      rw [same i hi,same l hl]
      exact agree i hi l hl r hr
    · intro i hi
      rw [(loss i hi).1,d.deficit i (ij i hi)]
    · rw [← sz]; exact sep T (Subset.refl _)
    exact fun h => ⟨sz.trans h,sep⟩
  obtain ⟨i,hi,Q,sol⟩ := rule q X Z T W' H V fam (by omega) size
  exact ⟨i,ij i hi,Q,sol.proper,sol.keeps,
    fun l hl => (sol.agrees l hl).trans ((ready i hi).fixed l hl),sol.meets,
    (cells_triangle _ (H i) _).trans ((Nat.add_le_add (cost i hi) sol.cost).trans (by omega))⟩

end RotaHighGirth.Growing.ESpread
