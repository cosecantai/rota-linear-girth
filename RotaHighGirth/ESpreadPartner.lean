module
public import RotaHighGirth.ESpreadBranches
public import RotaHighGirth.ESpreadInitial

/-! Select partners outside a forbidden set, then use the initial array
to find a third column which still omits many eligible pairs. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

variable {H : Finset E} {s l d : ℕ}

theorem partner (pg : Proper B G) (size : ∀ i, (B i).card=n)
    (heavy : ∀ e ∈ H, n ≤ freq B e+h) (small : 2*h ≤ n) (hn : 0 < n)
    (few : Z.card ≤ s) (hs : n*h ≤ s^2) (sp : 0 < s)
    (Y : Set E) (low : 650*s*n ≤ ∑ i, away (B i) Y) :
    ∃ j ∉ Z, (H \ cols G j).card ≤ 10*s ∧ 600*s ≤ away (cols G j) Y := by
  let T := univ.filter fun j => 10*s < (H \ cols G j).card
  have cnt : T.card ≤ s := by
    have sum := totalHeavyMisses pg size heavy small hn
    have le : T.card*(10*s) ≤ 2*n*h := by
      apply le_trans _ sum
      rw [← Nat.nsmul_eq_mul,← sum_const]
      apply le_trans _ (sum_le_sum_of_subset (subset_univ T))
      exact sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
    apply Nat.le_of_mul_le_mul_right _ sp
    linarith only [le,hs,Nat.zero_le (s^2)]
  let U := T ∪ Z
  have bound : U.card ≤ 2*s := (card_union_le T Z).trans (by omega)
  by_contra! no
  have upper (j : Fin n) : away (cols G j) Y ≤ 600*s + if j ∈ U then n else 0 := by
    split
    · have sm : away (cols G j) Y ≤ n := (card_le_card (filter_subset _ _)).trans_eq (pg.size j)
      omega
    · rename_i out
      have outside : j ∉ Z := fun h => out (mem_union_right _ h)
      have typ : (H \ cols G j).card ≤ 10*s :=
        le_of_not_gt fun h => out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact (no j outside typ).le.trans (Nat.le_add_right ..)
  have sum := sum_le_sum (s:=univ) (fun j _ => upper j)
  rw [awaySum pg size,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at sum
  linarith only [low,sum,Nat.mul_le_mul_right n bound,Nat.mul_pos sp hn]

theorem Fail.typical (opt : Fail M B L O G Z u t r) (hr : r ≤ 10)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k) (width : n ≤ k*t) (pos : 0 < t)
    (heavy : ∀ e ∈ H, n ≤ freq B e+h) (small : 2*h ≤ n) (hn : 0 < n)
    (few : Z.card ≤ s) (hs : n*h ≤ s^2) (big : 1000*(2*k+1) ≤ s)
    (low : 650*s*n ≤ ∑ i, away (B i) (M.closure (cols G u))) :
    ∃ v, ∃ F : Active M n, ShortFit F B G L O u v Z t r ∧
      500*s ≤ F.I.card ∧ (H \ F.B).card ≤ 10*s := by
  have size := fun i => baseSize rk (rows i)
  obtain ⟨v,av,typ,freq⟩ := partner opt.proper size heavy small hn few hs (by omega) _ low
  have dep : M.Dep (cols G u) := by
    apply (not_indep_iff (opt.proper.ground rows u)).mp
    intro ind
    have h := rank_indep.mpr ind
    rw [opt.proper.size] at h
    have := opt.defect
    omega
  obtain ⟨F,fit,upper⟩ := opt.fan rk rows hg lock width pos dep v av (by omega) hr
  exact ⟨v,F,fit,by omega,by rw [fit.second]; exact typ⟩

theorem distanceCells (G V : Grid n E) : distance G V ≤ cells G V := by
  apply sum_le_sum
  intro j _
  apply le_trans _ (card_image_le (f:=V j))
  apply card_le_card
  intro x hx
  obtain ⟨xv,xg⟩ := mem_sdiff.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp xv
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun e =>
    xg (mem_image.mpr ⟨i,mem_univ _,e⟩)⟩,rfl⟩

theorem thirdPartner (F : Active M n) (ini : Initial B G₀ h l h l)
    (avoid : Z.card + d ≤ l) (many : 300*s ≤ F.I.card) (light : ∀ i ∈ F.I,
      freq B i+h ≤ n ∧ freq B (F.b i)+h ≤ n)
    (cost : cells G₀ G ≤ C) (room : 2*A*n+C < d*(300*s)) (hn : 0 < n) :
    ∃ j ∉ Z, 2*A ≤ (F.missing (cols G j)).card := by
  let U := Zᶜ
  have pair (x) (hx : x ∈ F.I) :
      d ≤ (U.filter fun j => x ∉ cols G₀ j ∧ F.b x ∉ cols G₀ j).card := by
    obtain ⟨a,b⟩ := light x hx
    have hit := ini.reserve ⟨0,hn⟩ x (F.b x) a b
    let T := U.filter fun j => x ∉ cols G₀ j ∧ F.b x ∉ cols G₀ j
    have tmp : l ≤ Z.card + T.card := by
      apply hit.trans
      apply le_trans _ (card_union_le Z T)
      apply card_le_card
      intro j hj
      obtain ⟨_,xj,yj,_⟩ := mem_filter.mp hj
      by_cases z : j ∈ Z
      · exact mem_union_left _ z
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr z,xj,yj⟩)
    change d ≤ T.card
    omega
  have low := reservedLoss F G pair
  have high := (distanceCells G₀ G).trans cost
  by_contra! no
  have upper : ∑ j ∈ U, (F.missing (cols G j)).card ≤ 2*A*n := by
    apply (sum_le_sum (fun j hj => (no j (mem_compl.mp hj)).le)).trans
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have := Nat.mul_le_mul_left d many
  omega

end RotaHighGirth.Growing.ESpread
