module
public import RotaHighGirth.ESpreadPartner

/-! The short repair in Part E §7 with explicit finite inequalities. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

structure RepairScales (n k c h l s d w t b A C : ℕ) : Prop where
  pos : 0 < t
  hk : 0 < k
  hn : 0 < n
  width : n ≤ k*t
  big : 1000*(2*k+1) ≤ s
  wide : 1000*(2*k) ≤ w
  scale : 1000*n ≤ w*s
  supply : 2000*s ≤ c
  rare : n*h ≤ s^2
  small : 2*h ≤ n
  avoid : A + d ≤ l
  few : A ≤ s
  budget : 22*t ≤ b
  room : 2*w*n+C < d*(300*s)

variable {s l d w : ℕ}

theorem repairConfigured [Fintype E] (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k) (spread : Request.SpreadRows B c)
    (ini : Initial B G₀ h l h l) (sc : RepairScales n k c h l s d w t b A C) :
    ShortRepairs M B O L G₀ c b A C := by
  obtain ⟨pos,hk,hn,width,big,wide,scale,supply,rare,small,avoid,few,budget,room⟩ := sc
  intro G u Z pg keeps near au zsize defect mass
  by_contra no
  have fail : Fail M B L O G Z u t 2 := by
    refine ⟨pg,keeps,au,defect,?_⟩
    intro V pv kv agree top meets cost
    exact no ⟨V,pv,kv,agree,top,meets,cost.trans (by omega)⟩
  let H := univ.filter fun x => n < freq B x+h
  have heavy (e) (he : e ∈ H) : n ≤ freq B e+h := (mem_filter.mp he).2.le
  have low : 650*s*n ≤ ∑ i, away (B i) (M.closure (cols G u)) := by
    change c*n ≤ 2*∑ i, away (B i) (M.closure (cols G u)) at mass
    linarith only [mass,Nat.mul_le_mul_right n supply,Nat.zero_le (s*n)]
  obtain ⟨v,F,fit,many,typ⟩ := fail.typical (by decide) rk rows hg lock width pos
    heavy small hn (zsize.trans few) rare big low
  have spread' : Request.SpreadRows B (1000*s) :=
    fun U hu => (Nat.mul_le_mul_right n (show 1000*s ≤ c by omega)).trans (spread U hu)
  obtain ⟨a,ha,next⟩ := outsideIndex F rk rows hg (by omega) (card_pos.mp (by omega)) spread'
  let V := move G u v (F.P a)
  obtain ⟨fail',_,eq⟩ := fit.step rk ha (by decide)
  have cl : M.closure (cols V v) = M.closure (F.B.erase (F.b a)) :=
    (congrArg (fun A : Finset E => M.closure (A : Set E)) eq).trans (F.movedClosure ha)
  rw [← cl] at next
  obtain ⟨j,J,fit',many',typ'⟩ := fail'.typical (by decide) rk rows hg lock width pos
    heavy small hn (zsize.trans few) rare big next
  have missed : (H \ J.A).card ≤ 10*s+1 := by
    rw [fit'.first,eq,Active.moved]
    apply le_trans _ (Nat.add_le_add_right typ 1)
    apply le_trans _ (card_insert_le (F.b a) (H \ F.B))
    apply card_le_card
    intro x hx
    simp only [mem_sdiff,mem_insert,mem_erase] at hx ⊢
    tauto
  obtain ⟨I,sub,cnt,lit⟩ := trimHeavy J H ∅ many' missed typ' (by simp)
  let T := J.restrict I sub
  have light (i) (hi : i ∈ T.I) : freq B i+h ≤ n ∧ freq B (T.b i)+h ≤ n := by
    obtain ⟨n₁,n₂,_⟩ := lit i hi
    exact ⟨le_of_not_gt fun z => n₁ (mem_filter.mpr ⟨mem_univ _,z⟩),
      le_of_not_gt fun z => n₂ (mem_filter.mpr ⟨mem_univ _,z⟩)⟩
  have cost : cells G₀ V ≤ C := by
    apply (cells_triangle _ G _).trans
    have bound : cells G V ≤ 2*t := (moveCells ..).trans (Nat.mul_le_mul_left 2 (fit.len a ha))
    omega
  obtain ⟨z,az,missing⟩ := thirdPartner T ini
    ((Nat.add_le_add_right zsize d).trans avoid) cnt light cost room hn
  exact (fit'.restrict I sub).third rk rows hg lock width pos (by omega) big wide scale cnt z az missing

end RotaHighGirth.Growing.ESpread
