module

public import RotaHighGirth.GrowingCount
public import RotaHighGirth.GrowingDistance
public import RotaHighGirth.SpreadRobust

/-!
# Choosing and orienting a third column from the reservations

Joint omissions for disjoint pairs survive up to the aggregate distance
between grids. Averaging gives one useful reserved column. The orientation
test here works on Active data, independently of how many moves are left
in the local search.
-/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid

variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k h w ℓ : ℕ}
variable {G G₀ : Fin n → Fin n → E} {S : Finset (Fin n)} {C : Finset E}
variable {F : Active M n}

/-- A newly covered pair can be charged to a new membership of an endpoint.
The endpoints are disjoint within an active family. -/
theorem reservedLoss (F : Active M n) (G : Fin n → Fin n → E)
    (joint : ∀ i ∈ F.I, ℓ ≤ (S.filter fun j => i ∉ cols G₀ j ∧ F.b i ∉ cols G₀ j).card) :
    ℓ * F.I.card ≤ (∑ j ∈ S, (F.missing (cols G j)).card) + distance G₀ G := by
  have old : ℓ * F.I.card ≤ ∑ j ∈ S, (F.missing (cols G₀ j)).card := by
    unfold Active.missing
    rw [countEdges,mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum joint
  have losses := sum_le_sum (s := S) (fun j _ =>
    Reserve.Active_loss F (cols G₀ j) (cols G j))
  rw [sum_add_distrib] at losses
  exact old.trans (losses.trans (Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ S)) _))

/-- A single reserved column jointly omits at least 2w pairs. -/
theorem reservedThird (F : Active M n)
    (joint : ∀ i ∈ F.I, ℓ ≤ (S.filter fun j => i ∉ cols G₀ j ∧ F.b i ∉ cols G₀ j).card)
    (close : distance G₀ G ≤ 50*k*n) (many : 300*h ≤ F.I.card)
    (supply : k*n ≤ ℓ*h) (room : w*S.card ≤ 100*k*n)
    (hk : 0 < k) (hn : 0 < n) :
    ∃ j ∈ S, 2*w ≤ (F.missing (cols G j)).card := by
  have gain : 300*k*n ≤ ℓ * F.I.card := by
    calc
      _ = 300*(k*n) := mul_assoc ..
      _ ≤ 300*(ℓ*h) := Nat.mul_le_mul_left _ supply
      _ = ℓ*(300*h) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ many
  have low := reservedLoss F G joint
  by_contra! bad
  have high : ∑ j ∈ S, (F.missing (cols G j)).card ≤ 2*(w*S.card) := by
    refine (sum_le_sum (s := S) (fun j hj => (bad j hj).le)).trans_eq ?_
    rw [sum_const,Nat.nsmul_eq_mul]
    ac_rfl
  have := Nat.mul_pos hk hn
  rw [mul_assoc] at gain close room
  omega

/-- A positive joint omission excludes either of the two original columns. -/
theorem thirdDistinct {u v z : Fin n} (a : F.A = cols G u) (b : F.B = cols G v)
    (missing : 0 < (F.missing (cols G z)).card) : z ≠ u ∧ z ≠ v := by
  obtain ⟨x,hx⟩ := card_pos.mp missing
  obtain ⟨hi,ha,hb⟩ := mem_filter.mp hx
  constructor
  · rintro rfl
    rw [← a] at ha
    exact ha (mem_sdiff.mp (F.src hi)).1
  rintro rfl
  rw [← b] at hb
  exact hb (mem_sdiff.mp (F.dst _ hi)).1

/-- Numerical data needed for the three-column contradiction. -/
structure ThirdMargins (F : Active M n) (C : Finset E) (h k w : ℕ) : Prop where
  paths : h ≤ F.I.card
  far : h ≤ (C \ F.B).card
  spare : w + 2*k ≤ (F.missing C).card

/-- Either keep the current orientation or choose a transfer after which
every reversal at that transfer satisfies the same margins. -/
theorem thirdOrientation (rk : M.eRank = n) (hg : Girth M n k) (F : Active M n)
    (size : C.card = n) (many : 300*h ≤ F.I.card)
    (missing : 2*w ≤ (F.missing C).card)
    (big : 1000*(k+1) ≤ h) (wide : 1000*k ≤ w) (hk : 0 < k) :
    ThirdMargins F C h k w ∨
      ∃ i ∈ F.I, ∀ F', F.ReverseAt i F' → ThirdMargins F' C h k w := by
  by_cases far : h ≤ (C \ F.B).card
  · exact Or.inl ⟨by omega,far,by omega⟩
  obtain ⟨i,hi,loss⟩ := remaining rk hg F (card_pos.mp (by omega))
  refine Or.inr ⟨i,hi,?_⟩
  intro F' rev
  obtain ⟨cnt,omitBound,dist⟩ := reverseBounds rk F rev loss size
  exact ⟨by omega,by omega,by omega⟩

/-- At most 2k additional paths to the third column can be lost to locks.
The margins cover this loss before applying the branch count. -/
theorem ThirdMargins.impossible (margin : ThirdMargins F C h k w)
    (rk : M.eRank = n) (hg : Girth M n k)
    (hk : 0 < k) (big : 1000*(k+1) ≤ h)
    (wide : 1000*k ≤ w) (scale : 1000*n ≤ w*h)
    (D : Branches F C k) (loss : (F.missing C).card ≤ D.X.card + 2*k) : False := by
  obtain ⟨paths,far,spare⟩ := margin
  have covered : w ≤ D.X.card := by omega
  exact D.contradiction rk hg hk (by omega) (by omega) (by omega)
    ((show 10*n ≤ w*h by omega).trans (Nat.mul_le_mul covered paths))
    ((show 10*n ≤ w*h by omega).trans (Nat.mul_le_mul covered far))

omit [DecidableEq E] in
/-- Too many requests cannot occur on many distinct labels. -/
theorem overrequestedBound {b : ℕ} (D : Finset E) (m : E → ℕ)
    (budget : ∑ e ∈ D, m e ≤ k*n) (enough : k*n ≤ 10*b*h) :
    (D.filter fun e => b < m e).card ≤ 10*h := by
  let T := D.filter fun e => b < m e
  have le : T.card * (b+1) ≤ k*n := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ e ∈ T, m e) ?_
      ((sum_le_sum_of_subset (filter_subset _ _)).trans budget)
    exact sum_le_sum fun e he => (mem_filter.mp he).2
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b+1)
  exact (le.trans enough).trans ((show 10*b*h = 10*h*b by ac_rfl).trans_le
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

/-- An active pair uses opposite exclusive labels. Thus a heavy endpoint
can be charged to a heavy omission in the other column. -/
theorem trimHeavy (F : Active M n) (H T : Finset E)
    (many : 500*h ≤ F.I.card) (a : (H \ F.A).card ≤ 10*h+1)
    (b : (H \ F.B).card ≤ 10*h) (few : T.card ≤ 10*h) :
    ∃ I ⊆ F.I, 300*h ≤ I.card ∧
      ∀ i ∈ I, i ∉ H ∧ F.b i ∉ H ∧ i ∉ T ∧ F.b i ∉ T := by
  let Z := H ∪ T
  let A := F.I.filter fun i => i ∈ Z
  let B := F.I.filter fun i => F.b i ∈ Z
  have left : A.card ≤ 20*h := by
    have sub : A ⊆ (H \ F.B) ∪ T := by
      intro x hx
      obtain ⟨hi,hz⟩ := mem_filter.mp hx
      rcases mem_union.mp hz with hh|ht
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hh,(mem_sdiff.mp (F.src hi)).2⟩)
      exact mem_union_right _ ht
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have right : B.card ≤ 20*h+1 := by
    have sub : B.image F.b ⊆ (H \ F.A) ∪ T := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hi,hz⟩ := mem_filter.mp hx
      rcases mem_union.mp hz with hh|ht
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hh,(mem_sdiff.mp (F.dst x hi)).2⟩)
      exact mem_union_right _ ht
    have cnt := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_iff.mpr (F.inj.mono (coe_subset.mpr (filter_subset _ _)))] at cnt
    unfold B
    omega
  refine ⟨F.I \ (A ∪ B),sdiff_subset,?_,?_⟩
  · have := card_le_card_sdiff_add_card (s := F.I) (t := A ∪ B)
    have := card_union_le A B
    omega
  intro i hi
  obtain ⟨mem,ok⟩ := mem_sdiff.mp hi
  have l : i ∉ Z := fun he => ok (mem_union_left _ (mem_filter.mpr ⟨mem,he⟩))
  have r : F.b i ∉ Z := fun he => ok (mem_union_right _ (mem_filter.mpr ⟨mem,he⟩))
  exact ⟨fun h' => l (mem_union_left _ h'),fun h' => r (mem_union_left _ h'),
    fun h' => l (mem_union_right _ h'),fun h' => r (mem_union_right _ h')⟩

/-- Trim both types of endpoints, taking the sum of request counts on
the union of the two column sets only. -/
theorem trimRequests {b : ℕ} (F : Active M n) (H : Finset E) (m : E → ℕ)
    (many : 500*h ≤ F.I.card) (ha : (H \ F.A).card ≤ 10*h+1)
    (hb : (H \ F.B).card ≤ 10*h)
    (budget : ∑ e ∈ F.A ∪ F.B, m e ≤ k*n) (enough : k*n ≤ 10*b*h) :
    ∃ I ⊆ F.I, 300*h ≤ I.card ∧
      ∀ i ∈ I, i ∉ H ∧ F.b i ∉ H ∧ m i ≤ b ∧ m (F.b i) ≤ b := by
  obtain ⟨I,sub,cnt,good⟩ := trimHeavy F H _ many ha hb
    (overrequestedBound _ m budget enough)
  refine ⟨I,sub,cnt,?_⟩
  intro i hi
  obtain ⟨l,r,ml,mr⟩ := good _ hi
  have src := (mem_sdiff.mp (F.src (sub hi))).1
  have dst := (mem_sdiff.mp (F.dst i (sub hi))).1
  exact ⟨l,r,le_of_not_gt fun h' => ml (mem_filter.mpr ⟨mem_union_left _ src,h'⟩),
    le_of_not_gt fun h' => mr (mem_filter.mpr ⟨mem_union_right _ dst,h'⟩)⟩

end RotaHighGirth.Growing
