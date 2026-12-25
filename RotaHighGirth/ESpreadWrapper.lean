module
public import RotaHighGirth.ESpreadScheme
public import RotaHighGirth.ELightBalance

/-! Pass from dense helper choices for a single proposal to common
operations for a positive fraction of all proposals. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n b h l a H : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E} {L : Fin n → Finset (Fin n)}
  {X Y D F K U P Q S i j t r : Fin n} {Z W Z' W' : Finset (Fin n)}
  {c : Choices n}

variable {k A C : ℕ} {I : Finset (Fin n)} {g : Fin n → Grid n E}

def DenseChoices (B : Fin n → Finset E) (O : Grid n E) (L : Fin n → Finset (Fin n))
    (G₀ : Grid n E) (H : ℕ) : Prop :=
  ∀ {G Z W X Y i}, Installed B G O L (n/H) →
    H^100*cells G₀ G ≤ n*n → H^90*(Z : Finset (Fin n)).card ≤ n →
    H^90*(W : Finset (Fin n)).card ≤ n → i ∉ L X →
    (¬light B (n/H) (G X i) → Function.Injective (G X)) → X ∈ Z → Y ∈ Z →
    n^7 ≤ H^90*(univ.filter (Suitable B G L (H^50) (n/H) Z W X Y i)).card

def ExecuteChoices (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (a h b : ℕ) : Prop :=
  ∀ {V G X Y i Z W Z' W' c}, Ready M B O L V G X Y i Z W Z' W' →
    Suitable B G L a h Z' W' X Y i c → 12+6*a ≤ b →
    ∃ s : Scheme, Executes M B O L V G X Y i Z W b c s

theorem Proposals.dense (p : Proposals M B O L G₀ A C V X Y I Z W g)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (large : 2560000 ≤ H) (nn : H^200 ≤ n) (ka : k ≤ A)
    (few : H^100*A ≤ n) (close : H^100*C ≤ n*n)
    (density : DenseChoices B O L G₀ H) (execute : ExecuteChoices M B O L (H^50) (n/H) (H^100))
    (hi : i ∈ I) :
    n^7 ≤ H^90 * (univ.filter fun z : Choices n × Scheme =>
      Executes M B O L V (g i) X Y i Z W (H^100) z.1 z.2).card := by
  classical
  let G := g i
  have pg : Proper B G := p.proper i hi
  have H1 : 1 ≤ H := by omega
  have hd (j l : ℕ) (jl : j ≤ l) : H^j ≤ H^l := pow_le_pow_right₀ H1 jl
  have slack : H^90*(2*A+2) ≤ n := by
    have le : 4*H^90 ≤ H^100 := by
      linarith only [Nat.mul_le_mul_right (H^90) (by omega : 4 ≤ H),hd 91 100 (by decide)]
    rw [mul_add]
    linarith only [few,Nat.mul_le_mul_right A le,le,hd 100 200 (by decide),nn]
  let Z' := insert X (insert Y (Z ∪ changed V G))
  let W' := W ∪ (univ.filter fun r => Essential M (cols G X) (G X r))
  have count : Z'.card ≤ 2*A+2 := by
    have a := card_insert_le X (insert Y (Z ∪ changed V G))
    have b := card_insert_le Y (Z ∪ changed V G)
    have c := card_union_le Z (changed V G)
    have d : (changed V G).card ≤ A := p.localBound i hi
    have := p.few
    unfold Z'
    omega
  have skip : W'.card ≤ 2*A+2 := by
    have dep : M.Dep (cols G X) := by
      apply (not_indep_iff (pg.ground rows X)).mp
      intro ind
      have a := rank_indep.mpr ind
      rw [pg.size] at a
      exact (p.deficient i hi).ne a
    let R := univ.filter fun r => Essential M (cols G X) (G X r)
    have a := Growing.essentialBound hg dep R (G X) (pg.injective X).injOn
      (fun r hr => (mem_filter.mp hr).2)
    rw [pg.size] at a
    apply (card_union_le W R).trans
    have := p.variation
    omega
  have ready : Ready M B O L V G X Y i Z W Z' W' := by
    refine ⟨p.distinct,p.allowX,p.allowY,p.freeX i hi,p.freeY i hi,p.common i hi,
      subset_union_left,?_,mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),
      ?_,p.donor i hi,?_,pg,p.keeps i hi,?_⟩
    · exact fun r hr e => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))
    · intro j hj
      by_contra no
      exact hj (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,Ne.symm no⟩))))
    · exact fun _ hj => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hj))
    · rw [show G Y = V Y from p.donor i hi]
      exact fun e => p.outside i hi (M.subset_closure _ (pg.ground rows X) e)
  have budget : 12+6*H^50 ≤ H^100 := by
    have le : 1 ≤ H^50 := one_le_pow₀ H1
    linarith only [le,Nat.mul_le_mul_right (H^50) (by omega : 18 ≤ H),hd 51 100 (by decide)]
  have d := density (ProperInstalled pg (fun j => baseSize rk (rows j)) ready.keeps)
    ((Nat.mul_le_mul_left _ (p.near i hi)).trans close)
    ((Nat.mul_le_mul_left _ count).trans slack) ((Nat.mul_le_mul_left _ skip).trans slack)
    ready.freeX (fun _ => pg.injective _) ready.zx ready.zy
  apply d.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_image_le (f:=Prod.fst))
  apply card_le_card
  intro c hc
  obtain ⟨s,done⟩ := execute ready (mem_filter.mp hc).2 budget
  exact mem_image.mpr ⟨(c,s),mem_filter.mpr ⟨mem_univ _,done⟩,rfl⟩

theorem groupOfChoices (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (large : 2560000 ≤ H) (nn : H^200 ≤ n) (ka : k ≤ A)
    (few : H^100*A ≤ n) (close : H^100*C ≤ n*n)
    (density : DenseChoices B O L G₀ H) (execute : ExecuteChoices M B O L (H^50) (n/H) (H^100)) :
    GroupMoves M B O L G₀ (H^120) (H^100) A C := by
  classical
  apply groupMoves_of_menu
  intro V X Y I Z W g p
  let T := Choices n × Scheme
  let good (i) := univ.filter fun z : T => Executes M B O L V (g i) X Y i Z W (H^100) z.1 z.2
  obtain ⟨i,hi⟩ := p.nz
  refine ⟨⟨T,⟨((i,i,i,i,i,i,i),0,false,false,false)⟩,fun z => z.2.receivers Y z.1,
    fun z => z.2.origin V X Y z.1,good,?_,?_⟩⟩
  · intro j hj
    have card : Fintype.card T = 24*n^7 := by simp [T,Choices,Scheme]; ring
    have le : n^7 ≤ H^90*(good j).card :=
      p.dense rk rows hg large nn ka few close density execute hj
    have step : 24*H^90 ≤ H^120 := by
      apply le_trans _ (pow_le_pow_right₀ (by omega : 1 ≤ H) (by decide : 91 ≤ 120))
      rw [pow_succ' H 90]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [card]
    linarith only [Nat.mul_le_mul_right (good j).card step,le]
  intro j _ z hz
  exact Classical.choice (mem_filter.mp hz).2

end RotaHighGirth.Growing.ESpread
