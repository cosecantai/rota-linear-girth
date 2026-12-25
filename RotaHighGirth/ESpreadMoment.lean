module
public import RotaHighGirth.GrowingLightReserve

/-! Second moments for a product of finite uniform choices.
Conditioning on a hit can add at most one hit. -/

@[expose] public section
namespace RotaHighGirth.Growing.ESpread
open Finset
open scoped Classical
variable {A Q m n : ℕ}

abbrev Types (A Q m : ℕ) := (Fin A → Fin Q) × Fin m

def change (t : Types A Q m) (a : Fin A) (u : Fin Q) : Types A Q m :=
  (Function.update t.1 a u,t.2)

def score (D : Finset (Fin A × Fin Q)) (t : Types A Q m) :=
  (D.filter fun z => t.1 z.1 = z.2).card

theorem condition (z : Fin A × Fin Q) (g : Types A Q m → ℕ) :
    Q * ∑ t : Types A Q m, (if t.1 z.1 = z.2 then g t else 0) =
      ∑ t, g (change t z.1 z.2) := by
  let f (p : Types A Q m × Fin Q) := (change p.1 z.1 p.2,p.1.1 z.1)
  have inv : Function.Involutive f := by
    rintro ⟨⟨t,v⟩,u⟩
    simp [f,change,Function.update_idem]
  let e : Types A Q m × Fin Q ≃ Types A Q m × Fin Q := ⟨f,f,inv,inv⟩
  have h := e.sum_comp (fun p => if p.1.1 z.1 = z.2 then g p.1 else 0)
  rw [Fintype.sum_prod_type (α₁:=Types A Q m) (α₂:=Fin Q),Fintype.sum_prod_type (α₁:=Types A Q m) (α₂:=Fin Q)] at h
  have ef (p) : e p = (change p.1 z.1 p.2,p.1.1 z.1) := rfl; simp only [ef] at h
  simp only [change, Function.update_self,sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at h
  exact h.symm

theorem score_step (D : Finset (Fin A × Fin Q)) (t : Types A Q m)
    (z : Fin A × Fin Q) : score D (change t z.1 z.2) ≤ score D t + 1 := by
  unfold score
  apply le_trans _ (card_insert_le z _)
  apply card_le_card
  rintro ⟨a,b⟩ h
  obtain ⟨hd,hb⟩ := mem_filter.mp h
  by_cases ha : a=z.1
  · simp [change,ha] at hb
    exact mem_insert.mpr (.inl (Prod.ext ha hb.symm))
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hd,by simpa [change,ha] using hb⟩))

theorem weighted (D : Finset (Fin A × Fin Q)) (g : Types A Q m → ℕ) :
    Q * ∑ t, score D t * g t = ∑ z ∈ D, ∑ t, g (change t z.1 z.2) := by
  have eq (t) : score D t * g t = ∑ z ∈ D, if t.1 z.1 = z.2 then g t else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun z _ => condition z g

theorem expectation (D : Finset (Fin A × Fin Q)) :
    Q * ∑ t : Types A Q m, score D t = D.card * Fintype.card (Types A Q m) := by
  simpa using weighted D (fun _ : Types A Q m => 1)

theorem second (D : Finset (Fin A × Fin Q)) :
    ∑ t : Types A Q m, (Q * score D t)^2 ≤
      D.card * (D.card + Q) * Fintype.card (Types A Q m) := by
  calc
    _ = Q * (Q * ∑ t : Types A Q m, score D t * score D t) := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ Q * ∑ _z ∈ D, ∑ t : Types A Q m, (score D t + 1) := by
      rw [weighted]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun z _ => sum_le_sum fun t _ => score_step D t z)
    _ = _ := by
      simp only [sum_const,smul_eq_mul,sum_add_distrib,card_univ,mul_one]
      rw [mul_left_comm, mul_add, expectation]
      ring


/-- A subset of rows seeing at most a quarter of its expected total hits
can only occur for a small set of tests. -/
theorem fewTests (D : Finset (Fin A × Fin Q)) (T : Finset (Types A Q m))
    (few : 4*Q*(∑ t ∈ T, score D t) ≤ D.card*T.card) :
    D.card*T.card ≤ 2*Q*Fintype.card (Types A Q m) := by
  have upper : 4 * D.card * Q * (∑ t ∈ Tᶜ, score D t) ≤
      2 * (∑ t : Types A Q m, (Q * score D t)^2) + 2 * Tᶜ.card * D.card^2 := by
    calc
      _ ≤ 2 * (∑ t ∈ Tᶜ, (Q * score D t)^2) + 2 * Tᶜ.card * D.card^2 := by
        rw [mul_assoc 2 Tᶜ.card,show Tᶜ.card * D.card^2 = ∑ _t ∈ Tᶜ, D.card^2 by simp,← mul_add,← sum_add_distrib,
          mul_sum,mul_sum]
        apply sum_le_sum
        intro t _
        zify; nlinarith [sq_nonneg ((Q:ℤ)*score D t-D.card)]
      _ ≤ _ := by
        gcongr
        exact subset_univ _
  have both := sum_add_sum_compl T (fun t => score D t)
  rw [card_compl] at upper
  have small := Nat.mul_le_mul_left D.card few
  have mean := expectation (m:=m) D
  have var := second (m:=m) D
  have tsize := card_le_univ T
  have dim : Fintype.card (Types A Q m) - T.card + T.card = Fintype.card (Types A Q m) :=
    Nat.sub_add_cancel tsize
  by_cases h : D.card=0
  · simp [h]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  linarith only [upper,small,var,congrArg (fun z => 4*D.card*z) mean,
    congrArg (fun z => 4*D.card*Q*z) both,congrArg (fun z => 2*D.card^2*z) dim]


variable (f : Fin n ↪ Types A Q m)

theorem activeRows (a : Fin A) (P : ℕ) :
    Q * (univ.filter fun i => ((f i).1 a).val < P).card ≤ P * Fintype.card (Types A Q m) := by
  let D := univ.filter fun z : Fin A × Fin Q => z.1=a ∧ z.2.val<P
  have cnt : D.card ≤ P := by
    have maps : Set.MapsTo (fun z : Fin A × Fin Q => z.2.val) D (range P) :=
      fun z hz => mem_range.mpr (mem_filter.mp hz).2.2
    have inj : Set.InjOn (fun z : Fin A × Fin Q => z.2.val) D := by
      intro z hz w hw eq
      exact Prod.ext ((mem_filter.mp hz).2.1.trans (mem_filter.mp hw).2.1.symm) (Fin.ext eq)
    simpa using card_le_card_of_injOn _ maps inj
  let T := univ.filter fun i => ((f i).1 a).val < P
  have hit : T.card ≤ ∑ t : Types A Q m, score D t := by
    calc
      _ = ∑ _i ∈ T.image f, 1 := by simp [card_image_of_injective _ f.injective]
      _ ≤ ∑ t ∈ T.image f, score D t := by
        apply sum_le_sum
        intro t ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        exact card_pos.mpr ⟨(a,(f i).1 a),mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp hi).2⟩,rfl⟩⟩
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  apply (Nat.mul_le_mul_left Q hit).trans
  rw [expectation]
  exact Nat.mul_le_mul_right _ cnt

def weak (R : Finset (Fin n)) :=
  univ.filter fun z : Fin A × Fin Q => 4*Q*(R.filter fun i => (f i).1 z.1 = z.2).card ≤ R.card

theorem weakBound (R : Finset (Fin n)) :
    (weak f R).card * R.card ≤ 2 * Q * Fintype.card (Types A Q m) := by
  let D := weak f R
  have eq : (R.image f).card = R.card := card_image_of_injective _ f.injective
  rw [← eq]
  apply fewTests
  rw [eq,sum_image (f.injective.injOn)]
  have cnt (i) : score D (f i) = ∑ z ∈ D, if (f i).1 z.1 = z.2 then 1 else 0 := by
    rw [← sum_filter]; simp [score]
  change 4*Q*(∑ i ∈ R, score D (f i)) ≤ D.card*R.card
  simp_rw [cnt]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _z ∈ D, R.card := by
      apply sum_le_sum
      intro z hz
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact (mem_filter.mp hz).2
    _ = _ := by simp

end RotaHighGirth.Growing.ESpread
