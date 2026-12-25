module
public import RotaHighGirth.SpreadColor

/-! Construct the reserved columns, using the same saturated matching
as the proof for unrestricted proper grids. -/
@[expose] public section
open Finset
open scoped Classical
namespace RotaHighGirth.Reserve

variable {E : Type*} [DecidableEq E] {n h q : ℕ} {B : Fin n → Finset E}

theorem forbidden (p : Parameters B h) (size : ∀ i, (B i).card = n) :
    ∃ F : Fin h → Finset E, (∀ j i, (B i ∩ F j).card ≤ h) ∧
      (∀ j e, e ∈ F j → freq B e + h ≤ n) ∧
      ∀ x y, 0 < freq B x → 0 < freq B y → freq B x + h ≤ n → freq B y + h ≤ n →
        h^3 ≤ 32 * n^2 * (univ.filter fun j => x ∈ F j ∧ y ∈ F j).card := by
  obtain ⟨k,r,hk,hk',hkr,hr⟩ := blocks p
  obtain ⟨f,hf⟩ := color p size hk hk'
  have hh := p.big
  have hs := p.small
  have hk0 : 0 < k := by by_contra! h';rw [Nat.eq_zero_of_le_zero h',zero_mul] at hk;omega
  let z : Fin k := ⟨0,hk0⟩
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((Fin k × Fin k) × Fin r) ≤ Fintype.card (Fin h) by
      simp [Fintype.card_prod,hkr])
  let a := Function.extend j Prod.fst (fun _ => (z,z))
  have ha (w : (Fin k × Fin k) × Fin r) : a (j w) = w.1 := by
    simp [a,Function.Injective.extend_apply j.injective]
  let U := univ.biUnion B
  let F := fun l => U.filter fun e =>
    freq B e + h ≤ n ∧ (f e = (a l).1 ∨ f e = (a l).2)
  refine ⟨F,?_,fun l _ he => (mem_filter.mp he).2.1,?_⟩
  · intro l i
    have hsub : B i ∩ F l ⊆ (B i).filter (fun e => f e = (a l).1) ∪
        (B i).filter (fun e => f e = (a l).2) := by
      intro e he
      obtain ⟨he,h⟩ := mem_inter.mp he
      rcases (mem_filter.mp h).2.2 with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he,h⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h1 := hf i (a l).1
    have h2 := hf i (a l).2
    omega
  · intro x y hfx hfy hx hy
    have hu (e : E) (he : 0 < freq B e) : e ∈ U := by
      obtain ⟨i,hi⟩ := card_pos.mp he
      exact mem_biUnion.mpr ⟨i,mem_filter.mp hi⟩
    let g (t : Fin r) := j ((f x,f y),t)
    have hsub : univ.image g ⊆ univ.filter fun l => x ∈ F l ∧ y ∈ F l := by
      intro l hl
      obtain ⟨t,_,rfl⟩ := mem_image.mp hl
      simp [F,g,ha,hu x hfx,hu y hfy,hx,hy]
    have hinj : Function.Injective g := fun _ _ h => congrArg Prod.snd (j.injective h)
    have he := card_le_card hsub
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at he
    exact hr.trans (Nat.mul_le_mul_left _ he)

/-- A Hall obstruction in a reserved round would force concentration. -/
theorem hall (p : Parameters B h) (size : ∀ i, (B i).card = n)
    {R : Fin n → Finset E} (sub : ∀ i, R i ⊆ B i)
    (row : ∀ i, (R i).card = q) (left : n < q + h)
    (F : Finset E) (hf : ∀ i, (B i ∩ F).card ≤ h)
    (s : Finset (Fin n)) : s.card ≤ (s.biUnion fun i => R i \ F).card := by
  let T := s.biUnion fun i => R i \ F
  by_contra! hsmall
  change T.card < s.card at hsmall
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hsmall)
  have retain (i : Fin n) (hi : i ∈ s) : n ≤ (B i ∩ T).card + 2*h := by
    have hsub : R i \ F ⊆ B i ∩ T := fun e he =>
      mem_inter.mpr ⟨sub i (mem_sdiff.mp he).1,mem_biUnion.mpr ⟨i,hi,he⟩⟩
    have h1 := card_le_card hsub
    rw [card_sdiff,row,inter_comm] at h1
    have h2 : (R i ∩ F).card ≤ h := (card_le_card (inter_subset_inter_right (sub i))).trans (hf i)
    omega
  have haway : n < s.card + 2*h := by
    have := retain a ha
    have : (B a ∩ T).card ≤ T.card := card_le_card inter_subset_right
    omega
  have hs : s.card ≤ n := by simpa using card_le_univ s
  have hn : n ≤ (T ∪ B a).card := by
    rw [← size a]; exact card_le_card subset_union_right
  obtain ⟨U,hTU,_,hU⟩ := exists_subsuperset_card_eq subset_union_left
    (show T.card ≤ n by omega) hn
  have up : outside B U ≤ s.card * (2*h) + sᶜ.card * n := by
    unfold outside
    rw [← sum_add_sum_compl s]
    apply Nat.add_le_add
    · rw [← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      have h1 := retain i hi
      have h2 : (B i ∩ T).card ≤ (B i ∩ U).card := card_le_card
        (fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).1,hTU (mem_inter.mp he).2⟩)
      rw [card_sdiff,size,inter_comm]
      omega
    · rw [← Nat.nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i _ => (card_le_card sdiff_subset).trans_eq (size i)
  rw [card_compl,Fintype.card_fin] at up
  have hi := Nat.mul_le_mul_right (2*h) hs
  have ho := Nat.mul_le_mul_right n (show n - s.card ≤ 2*h by omega)
  have hb := p.big
  have pos : 0 < h*n := Nat.mul_pos (by omega) (by omega)
  nlinarith only [p.far U hU,up,hi,ho,pos]


theorem rounds (p : Parameters B h) (size : ∀ i, (B i).card = n)
    {a : ℕ} (F : Fin a → Finset E) (hF : ∀ j i, (B i ∩ F j).card ≤ h)
    (light : ∀ j e, e ∈ F j → freq B e + h ≤ n)
    {R : Fin n → Finset E} (sub : ∀ i, R i ⊆ B i)
    (row : ∀ i, (R i).card = q) (col : ∀ e, freq R e ≤ q)
    (left : n + a = q + h) :
    ∃ G : Fin q → Fin n → E, (∀ j, Function.Injective (G j)) ∧
      (∀ i, univ.image (fun j => G j i) = R i) ∧
      ∀ j : Fin a, ∀ i, G (Fin.castLE (by have := p.small;omega) j) i ∉ F j := by
  induction a generalizing R q with
  | zero =>
    obtain ⟨G,inj,r⟩ := properGrid R q row col
    exact ⟨G,inj,r,fun j => Fin.elim0 j⟩
  | succ a ih =>
    have hs := p.small
    cases q with
    | zero => omega
    | succ q =>
      have allow (e : E) (he : e ∈ F 0) : freq R e < q + 1 := by
        have h : freq R e ≤ freq B e := card_le_card (fun i hi =>
          mem_filter.mpr ⟨mem_univ _,sub i (mem_filter.mp hi).2⟩)
        have he' := light 0 e he
        omega
      obtain ⟨f,hf,ha,force⟩ := saturatingMatching R (F 0) (Nat.succ_pos q)
        row col allow (hall p size sub row (by omega) (F 0) (hF 0))
      let R' := fun i => (R i).erase (f i)
      have drop (e : E) : freq R' e ≤ q := by
        have subset : (univ.filter fun i => e ∈ R' i) ⊆ (univ.filter fun i => e ∈ R i) :=
          fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hi).2).2⟩
        by_cases h : freq R e = q+1
        · obtain ⟨i,hi⟩ := force e h
          have strict : (univ.filter fun i => e ∈ R' i) ⊂ (univ.filter fun i => e ∈ R i) := by
            refine ⟨subset,fun bad => ?_⟩
            have := bad (show i ∈ univ.filter fun j => e ∈ R j by
              rw [← hi]; exact mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (ha i)).1⟩)
            simp [R',hi] at this
          have := card_lt_card strict
          unfold freq at *
          omega
        exact (card_le_card subset).trans (Nat.le_of_lt_succ (lt_of_le_of_ne (col e) h))
      obtain ⟨G,hG,r,avoid⟩ := ih (q := q) (R := R') (fun j => F j.succ)
        (fun j => hF _) (fun j => light _) (fun i => (erase_subset _ _).trans (sub i))
        (fun i => by simp [R',card_erase_of_mem (mem_sdiff.mp (ha i)).1,row]) drop (by omega)
      refine ⟨Fin.cases f G,?_,?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact hf
        | succ j => exact hG j
      · intro i
        have im : univ.image (fun j : Fin (q+1) => Fin.cases f G j i) =
            insert (f i) (univ.image fun j => G j i) := by
          ext e
          simp only [mem_image, mem_univ, true_and, mem_insert]
          constructor
          · rintro ⟨j,rfl⟩
            cases j using Fin.cases with
            | zero => exact Or.inl rfl
            | succ j => exact Or.inr ⟨j,rfl⟩
          · rintro (rfl|⟨j,rfl⟩)
            · exact ⟨0,rfl⟩
            · exact ⟨j.succ,rfl⟩
        rw [im,r]; exact insert_erase (mem_sdiff.mp (ha i)).1
      · intro j i
        cases j using Fin.cases with
        | zero => exact (mem_sdiff.mp (ha i)).2
        | succ j => exact avoid j i

theorem reserve (p : Parameters B h) (size : ∀ i, (B i).card = n) :
    ∃ (G : Fin n → Fin n → E) (D : Finset (Fin n)), Proper B G ∧ D.card = h ∧
      ∀ x y, 0 < freq B x → 0 < freq B y → freq B x + h ≤ n → freq B y + h ≤ n →
        h^3 ≤ 32*n^2 * (D.filter fun j => x ∉ cols G j ∧ y ∉ cols G j).card := by
  obtain ⟨F,hF,light,both⟩ := forbidden p size
  obtain ⟨G,inj,rows,ha⟩ := rounds p size F hF light (fun i => Subset.rfl) size
    (fun e => by simpa [freq] using card_le_univ (univ.filter fun i => e ∈ B i)) rfl
  let j : Fin h → Fin n := Fin.castLE (by have := p.small;omega)
  have hj : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (Fin.val (n := n)) eq)
  refine ⟨G,univ.image j,⟨inj,rows⟩,by simp [card_image_of_injective _ hj],?_⟩
  intro x y hx hy hfx hfy
  apply (both x y hx hy hfx hfy).trans
  apply Nat.mul_le_mul_left
  rw [← card_image_of_injective _ hj]
  apply card_le_card
  intro z hz
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  have miss (e : E) (he : e ∈ F l) : e ∉ cols G (j l) := by
    intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact ha l i he
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),miss x (mem_filter.mp hl).2.1,
    miss y (mem_filter.mp hl).2.2⟩

end RotaHighGirth.Reserve
