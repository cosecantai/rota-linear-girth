module
public import RotaHighGirth.LossDraw

/-! Independent weighted sampling from a finite pool, sequentially
without replacement. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {U : Finset E} {K : Set E} {w : E → ℝ} {r : ℕ} {p δ : ℝ}

def mass (U : Finset E) (w : E → ℝ) := ∑ x ∈ U, w x

def draw (w : E → ℝ) : ℕ → Finset E → (Finset E → ℝ) → ℝ
  | 0, _, f => f ∅
  | r+1, U, f => (∑ x ∈ U, w x * draw w r (U.erase x) (fun S => f (insert x S))) / mass U w

theorem massErase (x : E) (hx : x ∈ U) (w : E → ℝ) :
    mass (U.erase x) w + w x = mass U w := sum_erase_add _ _ hx

theorem drawCompare (hw : ∀ x ∈ U, 0 ≤ w x) (f g : Finset E → ℝ) (a b : ℝ)
    (h : ∀ S ⊆ U, S.card = r → f S * a ≤ g S * b) :
    draw w r U f * a ≤ draw w r U g * b := by
  induction r generalizing U f g with
  | zero => exact h ∅ (empty_subset _) rfl
  | succ r ih =>
    rw [draw,draw,div_mul_eq_mul_div,div_mul_eq_mul_div,sum_mul,sum_mul]
    apply div_le_div_of_nonneg_right _ (sum_nonneg hw)
    apply sum_le_sum
    intro x hx
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw x hx)
    apply ih (fun y hy => hw y (mem_of_mem_erase hy))
    intro S sub sz
    exact h _ (insert_subset hx (sub.trans (erase_subset ..))) (by
      rw [card_insert_of_notMem (fun hx => notMem_erase _ _ (sub hx)),sz])

theorem drawConst (hd : 0 ≤ δ) (hw : ∀ x ∈ U, 0 ≤ w x) (maxw : ∀ x ∈ U, w x ≤ δ)
    (bound : (r:ℝ)*δ < mass U w) (c : ℝ) :
    draw w r U (fun _ => c) = c := by
  induction r generalizing U with
  | zero => rfl
  | succ r ih =>
    rw [draw]
    by_cases he : U.Nonempty
    case neg =>
      have le := mul_nonneg (Nat.cast_nonneg (r+1)) hd
      simp [not_nonempty_iff_eq_empty.mp he,mass] at bound
      exact (bound.not_ge (by simpa using le)).elim
    obtain ⟨x,hx⟩ := he
    have nn := (hw x hx).trans (maxw x hx)
    have pos := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) nn) bound
    apply (div_eq_iff pos.ne').mpr
    unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [ih (U:=U.erase y) (fun z hz => hw z (mem_of_mem_erase hz))
      (fun z hz => maxw z (mem_of_mem_erase hz)) (by
        rw [Nat.cast_succ] at bound
        linarith [massErase y hy w,maxw y hy]),mul_comm]

theorem drawTotal (w : E → ℝ) (U : Finset E) (r : ℕ) (Ds : List (Finset E))
    (f : Finset E → List E → ℝ) :
    draw w r U (fun S => total Ds (f S)) = total Ds (fun ys => draw w r U (fun S => f S ys)) := by
  induction r generalizing U f with
  | zero => rfl
  | succ r ih =>
    rw [draw]
    have lin (Ds : List (Finset E)) (g : E → List E → ℝ) :
        (∑ x ∈ U, w x * total Ds (g x)) / mass U w =
          total Ds (fun ys => (∑ x ∈ U, w x * g x ys) / mass U w) := by
      induction Ds generalizing g with
      | nil => rfl
      | cons D Ds step =>
        simp only [total,mul_sum]
        rw [sum_comm,Finset.sum_div]
        exact sum_congr rfl (fun y _ => step (fun x ys => g x (y :: ys)))
    rw [← show total Ds (fun ys => (∑ x ∈ U, w x *
      draw w r (U.erase x) (fun S => f (insert x S) ys)) / mass U w) =
        total Ds (fun ys => draw w (r+1) U (fun S => f S ys)) by rfl]
    rw [← lin]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [ih (U:=U.erase x) (f:=fun S => f (insert x S))]

theorem drawNonneg (hw : ∀ x ∈ U, 0 ≤ w x) (f : Finset E → ℝ)
    (h : ∀ S ⊆ U, S.card = r → 0 ≤ f S) : 0 ≤ draw w r U f := by
  simpa using drawCompare (r:=r) hw f f 0 1 (by simpa using h)

theorem drawLower (hd : 0 ≤ δ) (hw : ∀ x ∈ U, 0 ≤ w x) (maxw : ∀ x ∈ U, w x ≤ δ)
    (bound : (r:ℝ)*δ < mass U w) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (bad : mass (misses U K) w ≤ (1-p)*(mass U w - r*δ))
    (f : Finset E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ S ⊆ U, S.card = r → 0 ≤ f S ∧ ((↑S : Set E) ⊆ K → c ≤ f S)) :
    p^r*c ≤ draw w r U f := by
  induction r generalizing U f with
  | zero =>
    simpa [draw] using (h ∅ (empty_subset _) rfl).2 (by simp)
  | succ r ih =>
    have pos := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hd) bound
    rw [draw,le_div_iff₀ pos]
    let G := U.filter (fun x => x ∈ K)
    have partition : mass G w + mass (misses U K) w = mass U w :=
      sum_filter_add_sum_filter_not U (fun x => x ∈ K) w
    have remain : p * mass U w ≤ mass G w := by
      have a := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (Nat.cast_nonneg (r+1)) hd)
      linarith
    have next (x : E) (hx : x ∈ U) (S) (sub : S ⊆ U.erase x) (sz : S.card = r) :=
      h (insert x S) (insert_subset hx (sub.trans (erase_subset ..))) (by
        rw [card_insert_of_notMem (fun a => notMem_erase _ _ (sub a)),sz])
    calc
      _ = p * mass U w * (p^r*c) := by rw [pow_succ]; ring
      _ ≤ mass G w * (p^r*c) := mul_le_mul_of_nonneg_right remain (by positivity)
      _ = ∑ x ∈ G, w x * (p^r*c) := by rw [mass,sum_mul]
      _ ≤ ∑ x ∈ G, w x * draw w r (U.erase x) (fun S => f (insert x S)) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨a,g⟩ := mem_filter.mp hx
        apply mul_le_mul_of_nonneg_left _ (hw x a)
        have eq : misses (U.erase x) K = misses U K := by
          ext y
          by_cases e : y = x <;> simp [misses,e,g]
        have ub : mass U w - ↑(r+1 : ℕ)*δ ≤ mass (U.erase x) w - r*δ := by
          rw [Nat.cast_succ]
          linarith [massErase x a w,maxw x a]
        apply ih (fun y hy => hw y (mem_of_mem_erase hy)) (fun y hy => maxw y (mem_of_mem_erase hy))
          (by linarith) (by rw [eq]; exact bad.trans (mul_le_mul_of_nonneg_left ub (sub_nonneg.mpr h1)))
        intro S sub sz
        refine ⟨(next x a _ sub sz).1,fun inc => (next x a _ sub sz).2 ?_⟩
        rw [coe_insert]
        exact Set.insert_subset g inc
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro x hx _
        exact mul_nonneg (hw x hx) (drawNonneg (fun y hy => hw y (mem_of_mem_erase hy)) _
          (fun S sub sz => (next x hx S sub sz).1))

structure Pool (U : Finset E) (w : E → ℝ) (r : ℕ) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  pos : ∀ x ∈ U, 0 ≤ w x
  cap : ∀ x ∈ U, w x ≤ δ
  total : (r:ℝ)*δ < mass U w

variable {V : Finset E} {v : E → ℝ} {l : ℕ} {q ε : ℝ}

def pairDraw (U : Finset E) (w : E → ℝ) (r : ℕ)
    (V : Finset E) (v : E → ℝ) (l : ℕ) (f : Finset E → ℝ) :=
  draw w r U (fun A => draw v l V (fun C => f (A ∪ C)))

theorem pairLower (u : Pool U w r δ) (a : Pool V v l ε)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (hq : 0 ≤ q) (h2 : q ≤ 1)
    (hu : mass (misses U K) w ≤ (1-p)*(mass U w - r*δ))
    (ha : mass (misses V K) v ≤ (1-q)*(mass V v - l*ε))
    (f : Finset E → ℝ) (nn : ∀ S, 0 ≤ f S)
    (suc : ∀ S : Finset E, (↑S : Set E) ⊆ K → 1 ≤ f S) :
    p^r*q^l ≤ pairDraw U w r V v l f := by
  apply drawLower u.nn u.pos u.cap u.total hp h1 hu _ _ (by positivity)
  intro A _ _
  refine ⟨drawNonneg a.pos _ (fun _ _ _ => nn _),fun inc => ?_⟩
  rw [← mul_one (q^l)]
  apply drawLower a.nn a.pos a.cap a.total hq h2 ha _ 1 zero_le_one
  intro C _ _
  refine ⟨nn _,fun sub => suc _ ?_⟩
  rw [coe_union]
  exact Set.union_subset inc sub

theorem pairUpper (u : Pool U w r δ) (a : Pool V v l ε) (dis : Disjoint U V)
    (f : Finset E → ℝ) (c b : ℝ)
    (bound : ∀ S ⊆ U ∪ V, S.card = r+l → f S * b ≤ c) :
    pairDraw U w r V v l f * b ≤ c := by
  have e : draw w r U (fun _ => c) * 1 = c := by
    rw [drawConst u.nn u.pos u.cap u.total,mul_one]
  apply le_trans _ e.le
  apply drawCompare u.pos
  intro A sa ca
  rw [mul_one]
  have e' : draw v l V (fun _ => c) * 1 = c := by
    rw [drawConst a.nn a.pos a.cap a.total,mul_one]
  apply le_trans _ e'.le
  apply drawCompare a.pos
  intro C sc cc
  rw [mul_one]
  exact bound _ (union_subset_union sa sc) (by rw [card_union_of_disjoint (dis.mono sa sc),ca,cc])

theorem pairTotal (U V : Finset E) (w v : E → ℝ) (r l : ℕ) (Ds : List (Finset E))
    (f : Finset E → List E → ℝ) :
    pairDraw U w r V v l (fun S => total Ds (f S)) =
      total Ds (fun ys => pairDraw U w r V v l (fun S => f S ys)) := by
  unfold pairDraw
  rw [← drawTotal (f:=fun A ys => draw v l V (fun C => f (A ∪ C) ys))]
  apply congrArg
  funext A
  exact drawTotal v V l Ds (fun C => f (A ∪ C))

omit [DecidableEq E] in
theorem budgetOfRank (rk : M.eRank = n) (X : Set E)
    (lb : ((n-k : ℕ) : ℕ∞) ≤ M.eRk X) : ∃ b ≤ k, M.eRk X + ↑b = n := by
  have ub := (M.eRk_le_eRank X).trans_eq rk
  have c := ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ub)
  rw [← c, ENat.natCast_le_natCast] at ub lb
  refine ⟨n-(M.eRk X).toNat,by omega,?_⟩
  rw [← c,← Nat.cast_add]
  exact congrArg _ (Nat.add_sub_of_le ub)

def event (M : Matroid E) (G : Set E) (Ds : List (Finset E)) (t d : ℝ)
    (s : ℕ) (A : Finset E) (ys : List E) :=
  if Obstruction M (M.closure ((↑A : Set E) ∪ G)) Ds t d s ys then (1:ℝ) else 0

theorem twoStage (rk : M.eRank = n)
    (loss : ∀ A ⊆ U ∪ V, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (u : Pool U w r δ) (a : Pool V v l ε) (dis : Disjoint U V) (sz : r+l=n)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (hq : 0 ≤ q) (h2 : q ≤ 1)
    (ht : 0 < t) (weak : t ≤ 1) (d : ℝ) (hd : 0 ≤ d)
    (Ds : List (Finset E)) (pools : ∀ D ∈ Ds, D.Nonempty) (G : Set E)
    (s : ℕ) (bad : List E → Prop) [DecidablePred bad]
    (witness : ∀ ys, ys.length = Ds.length → bad ys →
      ∃ K : Set E, M.closure K = K ∧ G ⊆ K ∧ errors K ys ≤ s ∧ denom t K Ds ≤ d ∧
        mass (misses U K) w ≤ (1-p)*(mass U w - r*δ) ∧
        mass (misses V K) v ≤ (1-q)*(mass V v - l*ε)) :
    total Ds (fun ys => if bad ys then 1 else 0) * (p^r*q^l) * (t/2)^(k+s) ≤ d := by
  let f := event M G Ds t d s
  have lower : total Ds (fun ys => if bad ys then 1 else 0) * (p^r*q^l) ≤
      pairDraw U w r V v l (fun S => total Ds (f S)) := by
    rw [pairTotal]
    conv_rhs => rw [← mul_one (total Ds _)]
    apply totalCompare
    intro ys len
    have nn (S) : 0 ≤ f S ys := by unfold f event; split <;> norm_num
    rw [mul_one]
    by_cases h : bad ys
    · obtain ⟨K,cl,inc,err,cost,hu,ha⟩ := witness ys len h
      simp only [h,↓reduceIte,one_mul]
      apply pairLower u a hp h1 hq h2 hu ha _ nn
      intro S sub
      have inside := (M.closure_subset_closure (Set.union_subset sub inc)).trans cl.subset
      exact le_of_eq (ite_eq_left (show Obstruction M (M.closure ((↑S : Set E) ∪ G)) Ds t d s ys
        from ⟨K,cl,inside,err,cost⟩)).symm
    simp only [h,↓reduceIte,zero_mul]
    exact drawNonneg u.pos _ (fun _ _ _ => drawNonneg a.pos _ (fun _ _ _ => nn _))
  apply le_trans (mul_le_mul_of_nonneg_right lower (by positivity))
  apply pairUpper u a dis
  intro S sub card
  have lb := (loss S sub (card.trans sz)).trans
    (M.eRk_mono (Set.subset_union_left (s:=(↑S : Set E)) (t:=G)))
  rw [← M.eRk_closure_eq] at lb
  obtain ⟨b,bk,budget⟩ := budgetOfRank rk _ lb
  have small := obstructionBound rk ht weak Ds pools (M.closure_closure _) b s budget d hd
  have le := pow_le_pow_of_le_one (by positivity : 0 ≤ t/2) (by linarith)
    (Nat.add_le_add_right bk s)
  by_cases h : 0 ≤ total Ds (f S)
  · exact (mul_le_mul_of_nonneg_left le h).trans small
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans hd

end RotaHighGirth.Growing.Loss
