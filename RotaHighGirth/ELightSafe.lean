module
public import RotaHighGirth.ELightChain

/-! A helper receiving a fresh label compensates the donor whenever
the opposite endpoint is repeated. No heavy label is duplicated. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {A C : Fin n → E} {y : E} {F K t r j U P Q S : Fin n} {a : ℕ}
variable {Z W : Finset (Fin n)} {R : Fin n}

def Safe (B : Fin n → Finset E) (h : ℕ) (A : Fin n → E) :=
  ∀ i r, ¬light B h (A i) → A i = A r → i = r

theorem Safe.one (sa : Safe B h A) (m : ¬light B h x) : copies A x ≤ 1 := by
  apply (copies_le ..).mpr
  intro i j u v
  exact sa i j (u.symm ▸ m) (u.trans v.symm)

theorem Balance.preserve (m : Balance A C x y) (sa : Safe B h A)
    (good : ¬light B h y → y ∉ labels A) : Safe B h C := by
  intro i r hot eq
  apply (copies_le C (C i)).mp _ i r rfl eq.symm
  have bound := sa.one hot
  have dose := m (C i)
  by_cases e : y = C i
  · subst y
    have gap := mt (copies_pos A (C i)).mp (good hot)
    rw [show unit (C i) (C i) = 1 by simp [unit]] at dose
    omega
  rw [show unit y (C i) = 0 by simp [unit,e]] at dose
  omega

theorem Balance.survive (m : Balance A C x y) : (labels A).erase x ⊆ labels C := by
  intro z hz
  obtain ⟨ne,p⟩ := mem_erase.mp hz
  rw [← copies_pos] at p ⊢
  have dose := m z
  rw [show unit x z = 0 by simp [unit,ne.symm]] at dose
  omega

theorem Balance.retain (m : Balance A C x y) (dup : 2 ≤ copies A x) :
    labels A ⊆ labels C := by
  intro z hz
  by_cases eq : z = x
  · subst z
    rw [← copies_pos]
    have e := m x
    rw [show unit x x = 1 by simp [unit]] at e
    omega
  exact m.survive (mem_erase.mpr ⟨eq,hz⟩)

theorem Balance.plus (m : Balance A C x y) (fresh : y ∉ labels A) :
    (labels A).card ≤ (labels C).card ∧
      (2 ≤ copies A x → (labels A).card + 1 ≤ (labels C).card) := by
  by_cases ne : y = x
  · subst y
    have survive : labels A ⊆ labels C := fun z m' =>
      m.survive (mem_erase.mpr ⟨fun e => fresh (e ▸ m'),m'⟩)
    exact ⟨card_le_card survive,fun u => (fresh ((copies_pos ..).mp (by omega))).elim⟩
  have add : y ∈ labels C := by
    rw [← copies_pos]
    have u := m y
    simp [unit,Ne.symm ne] at u
    omega
  constructor
  · have e := card_le_card (insert_subset add m.survive)
    rw [card_insert_of_notMem (show y ∉ (labels A).erase x from
      fun t => fresh (mem_erase.mp t).2)] at e
    have := pred_card_le_card_erase (s:=labels A) (a:=x)
    omega
  intro dup
  have e := card_le_card (insert_subset add (m.retain dup))
  rwa [card_insert_of_notMem fresh] at e

theorem Balance.safe (m : Balance A C x y) (sa : Safe B h A) (fresh : y ∉ labels A) :
    Safe B h C ∧ (labels A).card ≤ (labels C).card :=
  ⟨m.preserve sa (fun _ => fresh),(m.plus fresh).1⟩

theorem Adjusted.safe {A' C' : Fin n → E} (adj : Adjusted A C A' C' x y)
    (sa : Safe B h A) (sc : Safe B h C) (credit : ℕ) (small : credit ≤ 1)
    (lost : credit + 1 ≤ copies A x) :
    Safe B h A' ∧ Safe B h C' ∧
      (labels A).card + (labels C).card + credit ≤ (labels A').card + (labels C').card := by
  have paid {z} (m : Balance A A' x z) (fresh : z ∉ labels A) :
      (labels A).card + credit ≤ (labels A').card := by
    obtain ⟨a,b⟩ := m.plus fresh
    by_cases e : credit = 0
    · simpa [e] using a
    have := b (by omega)
    omega
  by_cases hit : y ∈ labels A
  swap
  · obtain ⟨m,rfl⟩ := adj.unused hit
    exact ⟨(m.safe sa hit).1,sc,by have := paid m hit; omega⟩
  obtain ⟨out,m,u⟩ := adj.used hit
  have source : y ∈ labels A \ labels C := mem_sdiff.mpr ⟨hit,out⟩
  refine ⟨m.preserve sa (fun q => endpoint_fresh source (sc.one q)),(u.safe sc out).1,?_⟩
  by_cases fresh : (endpoint A C y).1 ∉ labels A
  · have lo := paid m fresh
    have hi := (u.safe sc out).2
    omega
  have dup : 2 ≤ copies C (endpoint A C y).1 :=
    Nat.lt_of_not_ge fun few => fresh (endpoint_fresh source few)
  have hi := (u.plus out).2 dup
  by_cases e : credit = 0
  · have lo := pred_card_le_card_erase.trans (card_le_card m.survive)
    omega
  have lo := card_le_card (m.retain (by omega))
  omega

theorem HeavyProper.installed (hp : HeavyProper B G h) (bases : ∀ i, (B i).card = n)
    (rows : ∀ i, univ.image (fun j => G j i) = B i) (lock : Keeps L O G) :
    Installed B G O L h := by
  refine ⟨rows,lock,?_,?_⟩
  · intro j Q hot
    refine le_trans ?_ (Nat.le_add_right Q.card (2*h))
    apply card_le_card_of_injOn (G j)
    · exact fun _ u => (mem_filter.mp u).2
    intro i m r _ eq
    exact hp j i r (hot _ (mem_filter.mp m).2) eq
  intro x hot
  have count (f : Fin n → E) (inj : ∀ i j, f i = x → f j = x → i = j) :
      (if x ∈ labels f then 1 else 0 : ℕ) = copies f x := by
    have le := (copies_le f x).mpr inj
    split
    next m => have := (copies_pos ..).mpr m; omega
    next m => have := mt (copies_pos f x).mp m; omega
  have e : RotaHighGirth.freq (cols G) x = RotaHighGirth.freq B x := by
    unfold RotaHighGirth.freq
    rw [card_filter,card_filter]
    have lens : ∑ j, copies (G j) x = ∑ i, copies (fun j => G j i) x := by
      simp only [copies,card_filter]
      rw [sum_comm]
    refine Eq.trans ?_ (lens.trans ?_)
    · apply sum_congr rfl
      exact fun j _ => count (G j) fun i k u v =>
        hp j i k (u.symm ▸ hot) (u.trans v.symm)
    apply sum_congr rfl
    intro i _
    rw [← rows]
    exact (count (fun j => G j i) fun j k u v => rowOne rows bases i (u.trans v.symm)).symm
  rw [e]
  unfold light at hot
  omega

end RotaHighGirth.Growing.ESpread
