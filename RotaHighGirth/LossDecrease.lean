module
public import RotaHighGirth.LossScore

/-! Either an improving path or a reshuffle strictly reduces the score. -/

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
variable {Q V : Finset (Fin n)} {K : Set E}
variable {Z : Fin n → Fin n → E} {c d : Fin n → ℕ}

def lower (M : Matroid E) (B P : Fin n → Finset E) (k b L : ℕ)
    (D O : Fin n → Fin n → E) (V : Finset (Fin n)) (c : Fin n → ℕ) :=
  ∃ Z V' c', State M B P k b D Z V' c' ∧ gridScore M B P Z b L V' c' < gridScore M B P O b L V c

theorem State.path (u : State M B P k b D O V c) (q : Scale n k b L)
    (h : Frozen M B P k a) (r : Owner B row) (law : Law M (univ.biUnion B) n k)
    (small : (barred c b).card ≤ b) (s : Fin n) (low : rank M (whole B P O s) < n) :
    lower M B P k b L D O V c := by
  obtain ⟨Z,S,f,size,who,change,profit⟩ := advance u.fill h r law q (u.ok q) u.clear small s low
  let d (i) := c i + if i ∈ S then 2 else 0
  have gain (i) : lack M B P Z i + (if i = s then 1 else 0) ≤ lack M B P O i := by
    unfold lack
    have := profit i
    have := rankBound law.rk (whole B P Z i)
    omega
  refine ⟨Z,V,d,⟨f,fun i => (u.clear i).transfer (change i),?_,?_⟩,advanceScore ?_ ?_⟩
  · intro i
    have safe := u.safe i
    have g := gain i
    have l := f.lackBound h r law i
    unfold d
    split
    next mem =>
      rcases who i mem with eq | free
      · subst i; simp at g; omega
      omega
    omega
  · intro i hi
    have inc : whole B P D i \ whole B P Z i ⊆
        (whole B P D i \ whole B P O i) ∪ (whole B P O i \ whole B P Z i) := by
      intro x hx
      obtain ⟨mem,no⟩ := mem_sdiff.mp hx
      by_cases e : x ∈ whole B P O i
      · exact mem_union_right _ (mem_sdiff.mpr ⟨e,no⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem,e⟩)
    exact ((card_le_card inc).trans (card_union_le ..)).trans
      (Nat.add_le_add (u.old i hi) (change i))
  · unfold d
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
    simpa using (Nat.add_le_add_left (Nat.mul_le_mul_right 2 size) (∑ i, c i))
  have le := sum_le_sum (s:=univ) (fun i _ => gain i)
  rw [sum_add_distrib] at le
  simpa using le

theorem State.reset (u : State M B P k (block a) D O V c) (q : Scale n k (block a) L)
    (h : Frozen M B P k a) (bounds : Bounds n k a (block a))
    (r : Owner B row) (law : Law M (univ.biUnion B) n k)
    (initial : Filled B P D) (supply : Abundant M B P D a (block a))
    (small : 2*gridScore M B P O (block a) L V c ≤ 3*block a*n)
    (high : block a ≤ (barred c (block a)).card) :
    lower M B P k (block a) L D O V c := by
  let b := block a
  obtain ⟨T,bar,sz⟩ := exists_subset_card_eq high
  obtain ⟨R,sub,size,many⟩ := reservoir h q bounds _ (freshSupply q small sz)
  let Q := T ∪ R
  have dis : Disjoint T R := disjoint_left.mpr fun i hi hr =>
    mem_compl.mp (sub hr) (mem_union_right _ hi)
  have big : Q.card = 5*b := by unfold Q; rw [card_union_of_disjoint dis,sz,size]; unfold b; omega
  have change (i) (hi : i ∈ R) : (whole B P D i \ whole B P O i).card ≤ b := by
    have nv : i ∉ V := fun e => mem_compl.mp (sub hi) (mem_union_left _ e)
    exact (u.old i nv).trans (u.ok q i).le
  obtain ⟨Z,f,away,cont⟩ := refresh h bounds q law.rk u.fill r initial supply
    (show R ⊆ Q from subset_union_right) size big many change
  let d (i) := if i ∈ Q then 0 else c i
  have old (i) (out : i ∉ Q) : lack M B P Z i = lack M B P O i := by
    rw [lack,lack,away i out]
  refine ⟨Z,V ∪ Q,d,⟨f,?_,?_,?_⟩,refreshScore q big ?_ ?_⟩
  · intro i
    by_cases mem : i ∈ Q
    · simpa [d,mem] using cont i mem
    unfold control
    rw [away i mem,show d i = c i by simp [d,mem]]
    exact u.clear i
  · intro i
    by_cases mem : i ∈ Q
    · have := f.lackBound h r law i
      rw [show d i = 0 by simp [d,mem]]
      omega
    rw [old i mem,show d i = c i by simp [d,mem]]
    exact u.safe i
  · intro i out
    have nv : i ∉ V := fun e => out (mem_union_left _ e)
    have nq : i ∉ Q := fun e => out (mem_union_right _ e)
    rw [away i nq,show d i = c i by simp [d,nq]]
    exact u.old _ nv
  · have one (i) (_ : i ∈ (univ : Finset (Fin n))) :
        (if i ∈ T then b else 0) + 4*d i ≤ 4*c i := by
      by_cases mem : i ∈ T
      · have yes : i ∈ Q := mem_union_left _ mem
        simpa [d,mem,yes,b] using (mem_filter.mp (bar mem)).2
      simp only [d,ite_eq_right mem,zero_add]
      split <;> omega
    have cost := sum_le_sum one
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← mul_sum,← mul_sum] at cost
    simpa [sz,b] using cost
  have one (i) (_ : i ∈ (univ : Finset (Fin n))) :
      lack M B P Z i ≤ lack M B P O i + (if i ∈ Q then k else 0) := by
    split
    · exact (f.lackBound h r law i).trans (Nat.le_add_left ..)
    next no => simp [old i no]
  have le := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at le
  simpa using le

end RotaHighGirth.Growing.Loss
