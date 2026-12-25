module
public import RotaHighGirth.LossControl

/-! A successful path changes at most two cells in each affected column. Track the clearance slack by charging two units to every visited column. -/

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

variable {O D : Fin n → Fin n → E} {a : ℝ} {i : Fin n}

variable {c : Fin n → ℕ}

def updated (π : Equiv.Perm E) (O : Fin n → Fin n → E) (j i : Fin n) := π (O j i)

theorem Filled.update (f : Filled B P O) {π : Equiv.Perm E}
    (st : stable (available B P) π) : Filled B P (updated π O) := by
  intro i
  refine ⟨fun _ h _ g e => (f i).1 h g (π.injective e),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (st i _).mpr (f.inRow (mem_filter.mp hj).2)
  intro hx
  have hz := (st i (π.symm x)).mp (by simpa)
  rw [← (f i).2] at hz
  obtain ⟨j,hj,eq⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨j,hj,by simp [updated,eq]⟩

theorem Filled.appliedWhole (f : Filled B P O) {π : Equiv.Perm E}
    (fix : ∀ i, ∀ z ∈ whole B P O i \ freeCells B P O i, π z = z) :
    applied π (whole B P O) = whole B P (updated π O) := by
  funext j
  have same : (P j).image π = P j := by
    refine (image_congr (g:=id) ?_).trans image_id
    intro z hz
    apply fix j
    rwa [f.fixed]
  simp only [applied,whole,freeCells,image_union,same,image_image,Function.comp_def]
  rfl

def barred (c : Fin n → ℕ) (b : ℕ) := univ.filter fun i => b ≤ 4*c i

theorem advance (f : Filled B P O) (h : Frozen M B P k a)
    (r : Owner B row) (law : Law M (univ.biUnion B) n k)
    (q : Scale n k b L) (ok : ∀ i, c i < b)
    (cont : ∀ i, control M B P (whole B P O) b i (c i))
    (small : (barred c b).card ≤ b) (s : Fin n) (low : rank M (whole B P O s) < n) :
    ∃ D, ∃ S : Finset (Fin n), Filled B P D ∧
      S.card ≤ L+5 ∧ (∀ i ∈ S, i = s ∨ 4*c i < b) ∧
      (∀ i, (whole B P O i \ whole B P D i).card ≤ (if i ∈ S then 2 else 0)) ∧
      ∀ i, rank M (whole B P O i) + (if i = s then 1 else 0) ≤ rank M (whole B P D i) := by
  have g := f.arena h r law
  have fresh := ready g f.fixed c cont ok
  have clear := (cont s).escape g (ok s).le low subset_union_left
  obtain ⟨π,S,st,fix,size,who,away,cap,profit⟩ := improve g q h.big fresh small low clear
  rw [f.appliedWhole fix] at away cap profit
  refine ⟨updated π O,S,f.update st,size,?_,?_,profit⟩
  · intro i hi
    rcases who i hi with eq | out
    · exact Or.inl eq
    exact Or.inr (lt_of_not_ge (fun bad => out (mem_filter.mpr ⟨mem_univ _,bad⟩)))
  intro i
  split
  · exact cap i
  next out => simp [away i out]

end RotaHighGirth.Growing.Loss
