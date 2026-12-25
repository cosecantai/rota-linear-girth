module
public import RotaHighGirth.ETuple

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l a H : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
    {x : E} {X Y D F K U P Q S i j t r : Fin n} {Z W : Finset (Fin n)}
variable {m q : ℕ}

structure Room (n b h l a m q : ℕ) : Prop where
  pos : 20 ≤ m
  wid : b ≤ q
  tiny : q ≤ m
  few : q*n ≤ m*m
  spare : 100*m ≤ l
  scale : l ≤ h
  cap : h ≤ n
  short : n ≤ a*q
  width : 100*(b+b+2) ≤ m
  tests : n*(q + (b+b+2)) ≤ (h/2)*m

def passes (G : Grid n E) (L : Fin n → Finset (Fin n)) (a : ℕ)
    (Y : Fin n) (x : E) (W : Finset (Fin n)) :=
  univ.filter fun P => Test G L a Y P x W

def ready (G : Grid n E) (L : Fin n → Finset (Fin n)) (a h : ℕ)
    (Y : Fin n) (x : E) (W : Finset (Fin n)) :=
  h/2 ≤ (passes G L a Y x W).card

theorem trailBad (width : ∀ j, (L j).card ≤ b) (w : W.card ≤ 2)
    (short : n ≤ a*q) (ap : 0 < a) (Y P : Fin n) (f : Fin n → E) (inj : Function.Injective f) :
    (univ.filter fun i => f i ∉ cols G P ∧ ¬ Test G L a Y P (f i) W).card ≤
      q + (b+b+2) := by
  let T := univ.filter fun i => f i ∉ cols G P ∧ ¬ Test G L a Y P (f i) W
  let V i := trail (G Y) (G P) (f i)
  have mem {i} (z : i ∈ T) : f i ∈ labels (G Y) \ labels (G P) :=
    mem_sdiff.mpr ⟨by by_contra h;exact (mem_filter.mp z).2.2 (.inl h),(mem_filter.mp z).2.1⟩
  have dis : (↑T : Set (Fin n)).PairwiseDisjoint V := by
    intro i hi j hj ne
    exact trail_disjoint _ _ (mem hi) (mem hj) (inj.ne ne)
  let A := T.filter fun i => a < (V i).card
  have size : A.card ≤ q := by
    have c := sum_le_sum (s:=A) fun i hi => (show a ≤ (V i).card from (mem_filter.mp hi).2.le)
    have sub : (↑A : Set (Fin n)).PairwiseDisjoint V := fun _ u _ v =>
      dis (mem_filter.mp u).1 (mem_filter.mp v).1
    rw [sum_const,smul_eq_mul,← card_biUnion sub] at c
    have ub := card_le_univ (A.biUnion V)
    rw [Fintype.card_fin] at ub
    exact le_of_mul_le_mul_right ((c.trans ub).trans (by rw [mul_comm];exact short)) ap
  let J := L Y ∪ L P ∪ W
  have meet (i) (hi : i ∈ T \ A) : ∃ r, r ∈ V i ∧ r ∈ J := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    by_contra! no
    apply (mem_filter.mp u).2.2
    exact Or.inr ⟨(mem_filter.mp u).2.1,le_of_not_gt fun e => v (mem_filter.mpr ⟨u,e⟩),
      disjoint_left.mpr (fun r hr => no r hr)⟩
  have : Nonempty (Fin n) := ⟨Y⟩
  choose! g hv hj using meet
  have small : (T \ A).card ≤ J.card := by
    apply card_le_card_of_injOn g (fun i hi => hj i hi)
    intro i hi j hj eq
    by_contra ne
    exact disjoint_left.mp (dis (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ne)
      (hv i hi) (eq.symm ▸ hv j hj)
  have bound : J.card ≤ b+b+2 := (card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (width _) (width _))) w)
  change T.card ≤ _
  have := le_card_sdiff A T
  omega

theorem misses (pg : Installed B G O L h) (bases : ∀ i, (B i).card = n)
    (lx : light B h x) : h ≤ (univ.filter fun j => x ∉ cols G j).card := by
  have ub := frequency_le pg.rows bases x
  have eq := card_filter_add_card_filter_not (s:=univ) (fun j => x ∈ cols G j)
  rw [card_univ,Fintype.card_fin] at eq
  unfold light at lx
  unfold freq at ub lx
  omega

theorem notReady (pg : Installed B G O L h) (bases : ∀ i, (B i).card = n)
    (pres : Prescriptions B O L b h) (room : Room n b h l a m q)
    (Y i : Fin n) (w : W.card ≤ 2) :
    (univ.filter fun j => light B h (G j i) ∧ ¬ready G L a h Y (G j i) W).card ≤ m := by
  let A := univ.filter fun j => light B h (G j i) ∧ ¬ready G L a h Y (G j i) W
  let fail j P := G j i ∉ cols G P ∧ ¬Test G L a Y P (G j i) W
  have one j (hj : j ∈ A) : h/2 ≤ (univ.filter (fail j)).card := by
    obtain ⟨_,x,poor⟩ := mem_filter.mp hj
    have lo := misses pg bases x
    have sub : (univ.filter fun P => G j i ∉ cols G P) ⊆
        passes G L a Y (G j i) W ∪ univ.filter (fail j) := by
      intro P hp
      by_cases e : Test G L a Y P (G j i) W
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,e⟩)
    have := lo.trans ((card_le_card sub).trans (card_union_le ..))
    unfold ready at poor
    omega
  have pos := room.pos
  have spare := room.spare
  have hh := room.scale
  have ap : 0 < a := Nat.pos_of_ne_zero fun e => by
    have t := room.short
    rw [e,zero_mul] at t
    have := room.cap
    omega
  have cnt := sum_le_sum one
  rw [sum_const,smul_eq_mul,countEdges] at cnt
  have one' P (_ : P ∈ (univ : Finset (Fin n))) :
      (A.filter fun j => fail j P).card ≤ q+(b+b+2) :=
    (card_le_card (filter_subset_filter _ (subset_univ A))).trans
      (trailBad pres.width w room.short ap Y P _ (rowOne pg.rows bases i))
  have e := cnt.trans (sum_le_sum one')
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm A.card] at e
  exact le_of_mul_le_mul_left (e.trans room.tests) (by omega : 0 < h/2)

end RotaHighGirth.Growing.ESpread
