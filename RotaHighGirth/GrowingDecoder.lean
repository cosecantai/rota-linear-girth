module

public import RotaRectangular.Profiles
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Decoding a minimal violation of the permission tests

The rank law can be instantiated with the rank of occurrence copies.
A decoder can intersect all compatible coordinate sets. This avoids
iterating fundamental supports and constructing reduced flats separately
in every column.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular
open scoped Classical

variable {E : Type*} [DecidableEq E] {n : ℕ}
variable {ρ : Finset E → ℕ} {P : Fin n → Finset E}
variable {V U J K C A R W Γ O seed : Finset E} {b : E → E}

/-- A smallest-by-inclusion failure of the permission inequalities in
the finite matroid partition criterion. -/
structure Violation (ρ : Finset E → ℕ) (P : Fin n → Finset E) (V : Finset E) : Prop where
  bad : (∑ j, ρ (V ∩ P j)) < V.card
  minimal : ∀ U ⊂ V, U.card ≤ ∑ j, ρ (U ∩ P j)

theorem existsViolation (bad : (∑ j, ρ (V ∩ P j)) < V.card) :
    ∃ U ⊆ V, Violation ρ P U := by
  let fails := V.powerset.filter fun U => (∑ j, ρ (U ∩ P j)) < U.card
  have mem (U : Finset E) : U ∈ fails ↔ U ⊆ V ∧ (∑ j, ρ (U ∩ P j)) < U.card := by
    simp [fails]
  obtain ⟨U,h,minimal⟩ := fails.exists_min_image Finset.card ⟨V,(mem V).mpr ⟨Subset.rfl,bad⟩⟩
  obtain ⟨sub,fail⟩ := (mem U).mp h
  refine ⟨U, sub, fail, fun T hT => le_of_not_gt fun no => ?_⟩
  exact (card_lt_card hT).not_ge (minimal T ((mem T).mpr ⟨hT.1.trans sub,no⟩))

private theorem indepSubset (law : RankLaw ρ) (ind : ρ C = C.card) (sub : A ⊆ C) :
    ρ A = A.card := by
  have h := law.sub (C \ A) A
  rw [sdiff_union_of_subset sub,ind] at h
  have := law.bound (C \ A)
  have := law.bound A
  have := card_sdiff_add_card_eq_card sub
  omega

variable [Fintype E]

/-- One submodularity inequality gives the full rank drop. The surviving
permissions lie in both closures, while their union spans K and J. -/
theorem columnDrop (law : RankLaw ρ) (sub : U ⊆ V) (survive : U ⊆ cl ρ K)
    (gain : ρ K + J.card ≤ ρ (K ∪ J)) (p : Finset E) (common : J ⊆ cl ρ (V ∩ p)) :
    ρ (U ∩ p) + J.card ≤ ρ (V ∩ p) := by
  have meet : U ∩ p ⊆ cl ρ K ∩ cl ρ (V ∩ p) :=
    subset_inter (inter_subset_left.trans survive)
      ((inter_subset_inter sub Subset.rfl).trans (cl_contains ..))
  have join : K ∪ J ⊆ cl ρ K ∪ cl ρ (V ∩ p) :=
    union_subset_union (cl_contains ..) common
  have bound := (Nat.add_le_add (law.mono meet) (law.mono join)).trans
    (law.sub (cl ρ K) (cl ρ (V ∩ p)))
  rw [cl_rank law,cl_rank law] at bound
  omega

/-- Missing even one common coordinate produces a strictly smaller
violation. The argument only needs one column to show strict inclusion. -/
theorem Violation.noMiss (h : Violation ρ P V) (law : RankLaw ρ) (ell : Fin n)
    (sub : U ⊆ V) (loss : (V \ U).card ≤ n*J.card) (survive : U ⊆ cl ρ K)
    (gain : ρ K + J.card ≤ ρ (K ∪ J))
    (common : ∀ j, J ⊆ cl ρ (V ∩ P j)) : J = ∅ := by
  have drop (j : Fin n) := columnDrop law sub survive gain (P j) (common j)
  by_cases eq : U = V
  · have one := drop ell
    rw [eq] at one
    exact card_eq_zero.mp (by omega)
  have cut := h.minimal U (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  have sum := sum_le_sum (s := univ) fun j _ => drop j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
  have := card_sdiff_add_card_eq_card sub
  have := h.bad
  omega

/-- Intersecting two coordinate sets inside the same independent set
preserves exactly the occurrences spanned by both. -/
theorem closureMeet (law : RankLaw ρ) (ind : ρ C = C.card) (left : A ⊆ C) (right : R ⊆ C) :
    cl ρ A ∩ cl ρ R ⊆ cl ρ (A ∩ R) := by
  have bound := law.sub (cl ρ A) (cl ρ R)
  rw [cl_rank law,cl_rank law] at bound
  have union : ρ (A ∪ R) ≤ ρ (cl ρ A ∪ cl ρ R) :=
    law.mono (union_subset_union (cl_contains ..) (cl_contains ..))
  rw [indepSubset law ind (union_subset left right)] at union
  intro e he
  have inc : insert e (A ∩ R) ⊆ cl ρ A ∩ cl ρ R :=
    insert_subset he (inter_subset_inter (cl_contains ..) (cl_contains ..))
  have := law.mono inc
  have := law.mono (subset_insert e (A ∩ R))
  have := law.bound A
  have := law.bound R
  have := card_union_add_card_inter A R
  have := indepSubset law ind (inter_subset_left.trans left : A ∩ R ⊆ C)
  exact mem_cl.mpr (by omega)

/-- Inside any fixed basis C, each occurrence has a smallest spanning
set. Intersect a minimum-cardinality choice with any competing choice. -/
private theorem supportExists (law : RankLaw ρ) (ind : ρ C = C.card) {e : E}
    (he : e ∈ cl ρ C) :
    ∃ S ⊆ C, e ∈ cl ρ S ∧ ∀ A ⊆ C, e ∈ cl ρ A → S ⊆ A := by
  let choices := C.powerset.filter fun A => e ∈ cl ρ A
  have mem (A : Finset E) : A ∈ choices ↔ A ⊆ C ∧ e ∈ cl ρ A :=
    mem_filter.trans (and_congr_left' mem_powerset)
  obtain ⟨S,hs,opt⟩ := choices.exists_min_image Finset.card
    ⟨C,(mem C).mpr ⟨Subset.rfl,he⟩⟩
  obtain ⟨sc,span⟩ := (mem S).mp hs
  refine ⟨S,sc,span,fun A ac ha => ?_⟩
  have hit := closureMeet law ind sc ac (mem_inter.mpr ⟨span,ha⟩)
  have bound := opt (S ∩ A) ((mem _).mpr ⟨inter_subset_left.trans sc,hit⟩)
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left bound)

/-- A coordinate map can be fixed before seeing any permissions. Hall's
theorem on the support sets gives an injection on each input row. Every
basis coordinate then receives exactly n occurrences by counting. -/
theorem basisCoordinates (law : RankLaw ρ) {Q : Fin n → Finset E}
    (part : Partition univ Q) (rows : ∀ i, ρ (Q i) = (Q i).card)
    (ind : ρ C = C.card) (span : ∀ e, e ∈ cl ρ C) (size : Fintype.card E = n*C.card) :
    ∃ b : E → E, (∀ A ⊆ C, ∀ e ∈ cl ρ A, b e ∈ A) ∧
      (∀ x, (univ.filter fun e => b e = x).card ≤ n) ∧
      (∀ A ⊆ C, (univ.filter fun e => b e ∈ A).card = n*A.card) := by
  choose S _ reaches support using fun e => supportExists law ind (span e)
  have row (i : Fin n) : ∃ f : Q i → E, Function.Injective f ∧ ∀ x, f x ∈ S x.val := by
    apply (all_card_le_biUnion_card_iff_existsInjective' (fun x : Q i => S x.val)).mp
    intro X
    let Y := X.image Subtype.val
    have inside : Y ⊆ Q i := by
      intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact x.property
    have cover : Y ⊆ cl ρ (X.biUnion fun x => S x.val) := by
      intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact cl_mono law (subset_biUnion_of_mem _ hx) (reaches x.val)
    have bound := law.mono cover
    rw [cl_rank law,indepSubset law (rows i) inside] at bound
    have count : Y.card = X.card := card_image_of_injective _ Subtype.val_injective
    exact count.symm.trans_le (bound.trans (law.bound _))
  choose f inj hit using row
  choose owner owns using fun e => part.2 e (mem_univ _)
  let b (e : E) := f (owner e) ⟨e,(owns e).1⟩
  have chosen (A : Finset E) (ac : A ⊆ C) (e : E) (he : e ∈ cl ρ A) : b e ∈ A :=
    support e A ac he (hit (owner e) ⟨e,(owns e).1⟩)
  have val (e : E) (i : Fin n) (hi : e ∈ Q i) : f i ⟨e,hi⟩ = b e := by
    have eq := (owns e).2 i hi
    subst i
    rfl
  have fibers (x : E) : (univ.filter fun e => b e = x).card ≤ n := by
    rw [← Fintype.card_fin n, ← card_univ]
    apply card_le_card_of_injOn owner (fun _ _ => mem_univ _)
    intro e he g hg eq
    have gi : g ∈ Q (owner e) := by rw [eq]; exact (owns g).1
    exact congrArg Subtype.val (inj (owner e)
      ((val e _ (owns e).1).trans (((mem_filter.mp he).2.trans (mem_filter.mp hg).2.symm).trans
        (val g _ gi).symm)))
  have total : (∑ x ∈ C, (univ.filter fun e => b e = x).card) = ∑ _x ∈ C, n := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem
      (fun e _ => chosen C Subset.rfl e (span e)),card_univ,size]
    simp [mul_comm]
  have tight := (sum_eq_sum_iff_of_le (fun x _ => fibers x)).mp total
  refine ⟨b,chosen,fibers,fun A ac => ?_⟩
  rw [← sum_card_fiberwise_eq_card_filter, sum_const_nat (fun x hx => tight x (ac hx)), mul_comm]

/-- Extend an independent set using only elements of a specified source. -/
theorem augment (law : RankLaw ρ) (ind : ρ A = A.card) (D : Finset E) :
    ∃ S ⊆ D, Disjoint A S ∧ ρ (A ∪ S) = (A ∪ S).card ∧ D ⊆ cl ρ (A ∪ S) := by
  let choices := (D \ A).powerset.filter fun S => ρ (A ∪ S) = (A ∪ S).card
  have mem (S : Finset E) : S ∈ choices ↔ S ⊆ D \ A ∧ ρ (A ∪ S) = (A ∪ S).card :=
    mem_filter.trans (and_congr_left' mem_powerset)
  obtain ⟨S,hs,opt⟩ := choices.exists_max_image Finset.card
    ⟨∅,(mem _).mpr ⟨empty_subset _,by simpa using ind⟩⟩
  obtain ⟨sub,free⟩ := (mem S).mp hs
  refine ⟨S,sub.trans sdiff_subset,Disjoint.mono_right sub disjoint_sdiff,free,?_⟩
  intro e he
  by_contra miss
  have outside : e ∉ A ∪ S := fun h => miss (cl_contains _ _ h)
  have inc : ρ (A ∪ S) < ρ (insert e (A ∪ S)) :=
    (law.mono (subset_insert ..)).lt_of_ne (fun eq => miss (mem_cl.mpr eq.symm))
  have next : insert e S ∈ choices := by
    refine (mem _).mpr ⟨insert_subset (mem_sdiff.mpr
      ⟨he,fun h => outside (mem_union_left _ h)⟩) sub,?_⟩
    rw [union_insert]
    apply le_antisymm (law.bound _)
    rw [card_insert_of_notMem outside,← free]
    exact inc
  have := opt _ next
  rw [card_insert_of_notMem (show e ∉ S from fun h => outside (mem_union_right _ h))] at this
  omega

/-- The two basis updates in the record use the same exchange lemma.
The old basis C retains a prescribed part R and admits all of W. -/
theorem replace (law : RankLaw ρ) (ind : ρ C = C.card) (part : R ⊆ C)
    (free : ρ (R ∪ W) = (R ∪ W).card) :
    ∃ Z ⊆ C, Z.card ≤ W.card ∧ R ∪ W ⊆ C \ Z ∪ W ∧
      ρ (C \ Z ∪ W) = (C \ Z ∪ W).card ∧ C ⊆ cl ρ (C \ Z ∪ W) := by
  obtain ⟨Q,sub,_,eq,span⟩ := augment law free C
  let Z := C \ (R ∪ Q)
  have inc : R ∪ Q ⊆ C := union_subset part sub
  have same : C \ Z ∪ W = R ∪ W ∪ Q := by
    unfold Z
    rw [Finset.sdiff_sdiff_eq_self inc,union_right_comm]
  rw [← same] at eq span
  have zs : Z ⊆ C := sdiff_subset
  refine ⟨Z,zs,?_,by rw [same]; exact subset_union_left,eq,span⟩
  have h := law.mono span
  rw [ind,cl_rank law,eq] at h
  have := card_union_le (C \ Z) W
  have := card_sdiff_add_card_eq_card zs
  omega

/-- The column additions can be made disjoint from the recorded row B.
This provides the data used in the averaging step of Part I.1. -/
theorem additions (law : RankLaw ρ) {B : Finset E} (ind : ρ B = B.card)
    (V p : Finset E) :
    let T := B ∩ V
    let D := T \ cl ρ (V ∩ p)
    ∃ I ⊆ V ∩ p, Disjoint B I ∧ ρ (T \ D ∪ I) = (T \ D ∪ I).card ∧
      cl ρ (T \ D ∪ I) = cl ρ (V ∩ p) := by
  intro T D
  have sub : T \ D ⊆ B := sdiff_subset.trans inter_subset_left
  have span : T \ D ⊆ cl ρ (V ∩ p) := by
    intro x hx
    obtain ⟨xt,xd⟩ := mem_sdiff.mp hx
    exact of_not_not (fun no => xd (mem_sdiff.mpr ⟨xt,no⟩))
  obtain ⟨I,iv,disj,free,cover⟩ := augment law (indepSubset law ind sub) (V ∩ p)
  refine ⟨I,iv,?_,free,?_⟩
  · apply disjoint_right.mpr
    intro e ei eb
    have inside := cl_contains ρ _ (iv ei)
    exact disjoint_right.mp disj ei (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨eb,(mem_inter.mp (iv ei)).1⟩,fun bad => (mem_sdiff.mp bad).2 inside⟩)
  · have inc := union_subset span (iv.trans (cl_contains ..))
    exact Subset.antisymm ((cl_mono law inc).trans (cl_idem law _).subset)
      ((cl_mono law cover).trans (cl_idem law _).subset)

/-- Occurrences indexed by the retained coordinates, corrected by
the two exception lists. -/
def read (b : E → E) (Γ O A : Finset E) :=
  ((univ.filter fun e => b e ∈ A) \ Γ) ∪ O

@[simp] theorem mem_read {e : E} : e ∈ read b Γ O A ↔ (b e ∈ A ∧ e ∉ Γ) ∨ e ∈ O := by
  simp [read]

/-- The capacity of the fibers bounds the number of lost occurrences. -/
theorem readLoss (fibers : ∀ x, (univ.filter fun e => b e = x).card ≤ n)
    (Γ O A R : Finset E) :
    (read b Γ O R \ read b Γ O A).card ≤ n*(R \ A).card := by
  have lost : read b Γ O R \ read b Γ O A ⊆ univ.filter fun e => b e ∈ R \ A := by
    intro e he
    simp only [mem_sdiff,mem_read,mem_filter,mem_univ,true_and] at he ⊢
    tauto
  apply (card_le_card lost).trans
  rw [← sum_card_fiberwise_eq_card_filter]
  exact (sum_le_sum (fun x _ => fibers x)).trans_eq (by simp [mul_comm])

/-- A candidate needs only the recorded data and the rank function.
The ambient independent set C is the modified basis B'' in Part I.1. -/
structure Candidate (ρ : Finset E → ℕ) (b : E → E) (C W Γ O seed A : Finset E) : Prop where
  start : seed ⊆ A
  inside : A ⊆ C
  span : read b Γ O A ⊆ cl ρ (A ∪ W)

/-- Coordinate decoder. The permissions themselves are absent from its inputs. -/
noncomputable def decode (ρ : Finset E → ℕ) (b : E → E) (C W Γ O seed : Finset E) :=
  univ.filter fun e => ∀ A, Candidate ρ b C W Γ O seed A → e ∈ A

theorem Candidate.meet (h : Candidate ρ b C W Γ O seed A)
    (other : Candidate ρ b C W Γ O seed R) (law : RankLaw ρ)
    (ind : ρ C = C.card) (w : W ⊆ C) : Candidate ρ b C W Γ O seed (A ∩ R) := by
  refine ⟨subset_inter h.start other.start,inter_subset_left.trans h.inside,?_⟩
  rw [inter_union_distrib_right]
  apply Subset.trans _ (closureMeet law ind (union_subset h.inside w) (union_subset other.inside w))
  intro e he
  apply mem_inter.mpr
  constructor
  · apply h.span
    simp only [mem_read,mem_inter] at he ⊢
    tauto
  · apply other.span
    simp only [mem_read,mem_inter] at he ⊢
    tauto

/-- Common coordinates need not be inserted one at a time. Every
candidate must contain R, by applying the minimality test to its meet
with the true set R. -/
theorem decode_eq (law : RankLaw ρ) (h : Violation ρ P V) (ell : Fin n)
    (fibers : ∀ x, (univ.filter fun e => b e = x).card ≤ n)
    (ind : ρ C = C.card) (w : W ⊆ C) (disj : Disjoint R W)
    (actual : Candidate ρ b C W Γ O seed R) (restore : read b Γ O R = V)
    (common : ∀ j, R \ seed ⊆ cl ρ (V ∩ P j)) :
    decode ρ b C W Γ O seed = R := by
  apply Subset.antisymm
  · exact fun _ he => (mem_filter.mp he).2 R actual
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,fun A valid => ?_⟩
  have both := actual.meet valid law ind w
  let J := R \ (R ∩ A)
  let K := R ∩ A ∪ W
  let U := read b Γ O (R ∩ A)
  have sub : U ⊆ V := by
    rw [← restore]
    intro x hx
    simp only [U,mem_read,mem_inter] at hx ⊢
    tauto
  have loss : (V \ U).card ≤ n*J.card := by
    rw [← restore]
    exact readLoss fibers Γ O (R ∩ A) R
  have gain : ρ K + J.card ≤ ρ (K ∪ J) := by
    have inside : K ∪ J ⊆ C :=
      union_subset (union_subset both.inside w) (sdiff_subset.trans actual.inside)
    have separate : Disjoint K J := by
      apply disjoint_left.mpr
      intro x hx hj
      rcases mem_union.mp hx with hx|hx
      · exact (mem_sdiff.mp hj).2 hx
      exact disjoint_left.mp disj (mem_sdiff.mp hj).1 hx
    rw [indepSubset law ind inside,card_union_of_disjoint separate]
    exact Nat.add_le_add_right (law.bound K) _
  have missed (j : Fin n) : J ⊆ cl ρ (V ∩ P j) := by
    intro x hx
    obtain ⟨hr,ha⟩ := mem_sdiff.mp hx
    exact common j (mem_sdiff.mpr ⟨hr,fun hs => ha (both.start hs)⟩)
  have zero : J = ∅ := h.noMiss law ell sub loss both.span gain missed
  exact (mem_inter.mp ((sdiff_eq_empty_iff_subset.mp zero) he)).2

/-- The retained additions at the distinguished column and all recorded
deletions outside that column suffice for the decoder seed. -/
def start (D I : Fin n → Finset E) (ell : Fin n) :=
  I ell ∪ (univ.biUnion D \ D ell)

/-- Applying the decoder to the actual two correction lists and the
compressed column data recovers the violating set and every column flat.
No fundamental supports of the added entries are required. -/
theorem restore (law : RankLaw ρ) (h : Violation ρ P V) (ell : Fin n)
    {D I : Fin n → Finset E} {T : Finset E}
    (delete : ∀ j, D j = T \ cl ρ (V ∩ P j))
    (extend : ∀ j, cl ρ ((T \ D j) ∪ I j) = cl ρ (V ∩ P j))
    (fresh : Disjoint T (I ell)) (key : R = T \ D ell ∪ I ell)
    (fibers : ∀ x, (univ.filter fun e => b e = x).card ≤ n)
    (coords : ∀ e ∈ cl ρ R, b e ∈ R)
    (holes : Γ = (univ.filter fun e => b e ∈ R) \ (V ∩ cl ρ R))
    (outside : O = V \ cl ρ R)
    (chosen : W ⊆ O) (cover : O ⊆ cl ρ (R ∪ W))
    (ind : ρ C = C.card) (inc : R ∪ W ⊆ C) :
    let A := decode ρ b C W Γ O (start D I ell)
    let T' := A \ I ell ∪ D ell
    A = R ∧ read b Γ O A = V ∧ T' = T ∧
      ∀ j, cl ρ ((T' \ D j) ∪ I j) = cl ρ (V ∩ P j) := by
  have del (j : Fin n) : D j ⊆ T := by rw [delete]; exact sdiff_subset
  have retained : start D I ell ⊆ R := by
    rw [key]
    intro e he
    rcases mem_union.mp he with hi | hd
    · exact mem_union_right _ hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hd
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp a
    exact mem_union_left _ (mem_sdiff.mpr ⟨del j hj,b⟩)
  have common (j : Fin n) : R \ start D I ell ⊆ cl ρ (V ∩ P j) := by
    rw [key]
    intro e he
    obtain ⟨hr,ns⟩ := mem_sdiff.mp he
    obtain ⟨ht,ne⟩ := mem_sdiff.mp ((mem_union.mp hr).resolve_right
      (fun hi => ns (mem_union_left _ hi)))
    by_contra miss
    have hd : e ∈ D j := by rw [delete]; exact mem_sdiff.mpr ⟨ht,miss⟩
    exact ns (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨j,mem_univ _,hd⟩,ne⟩))
  have readback : read b Γ O R = V := by
    have inc : V ∩ cl ρ R ⊆ univ.filter fun e => b e ∈ R :=
      fun e he => mem_filter.mpr ⟨mem_univ _, coords e (mem_inter.mp he).2⟩
    rw [read, holes, outside, Finset.sdiff_sdiff_eq_self inc, union_comm, sdiff_union_inter]
  have span : read b Γ O R ⊆ cl ρ (R ∪ W) := by
    rw [readback]
    intro e he
    by_cases hr : e ∈ cl ρ R
    · exact cl_mono law subset_union_left hr
    apply cover
    rw [outside]
    exact mem_sdiff.mpr ⟨he,hr⟩
  have separate : Disjoint R W := by
    refine disjoint_left.mpr fun e er ew => ?_
    have eo := chosen ew
    rw [outside] at eo
    exact (mem_sdiff.mp eo).2 (cl_contains ρ R er)
  have decoded := decode_eq law h ell fibers ind (subset_union_right.trans inc) separate
    ⟨retained,subset_union_left.trans inc,span⟩ readback common
  have row : R \ I ell ∪ D ell = T := by
    rw [key]
    have clean : (T \ D ell ∪ I ell) \ I ell = T \ D ell := by
      ext e
      simp only [mem_sdiff,mem_union]
      have : e ∈ T → e ∉ I ell := fun he => disjoint_left.mp fresh he
      tauto
    rw [clean,sdiff_union_of_subset (del ell)]
  dsimp only
  rw [decoded,row]
  exact ⟨rfl,readback,rfl,extend⟩

/-- Coordinate maps are fixed simultaneously for every basis. -/
def Coordinates (ρ : Finset E → ℕ) (n : ℕ) (β : Finset E → E → E) : Prop :=
  ∀ C, ρ C = C.card → ρ C = ρ univ →
    (∀ A ⊆ C, ∀ e ∈ cl ρ A, β C e ∈ A) ∧
    (∀ x, (univ.filter fun e => β C e = x).card ≤ n) ∧
    (∀ A ⊆ C, (univ.filter fun e => β C e ∈ A).card = n*A.card)

theorem coordinatesExist (law : RankLaw ρ) {Q : Fin n → Finset E}
    (part : Partition univ Q) (rows : ∀ i, ρ (Q i) = (Q i).card)
    (size : Fintype.card E = n*ρ univ) : ∃ β, Coordinates ρ n β := by
  have pick (C : Finset E) : ∃ b : E → E, ρ C = C.card → ρ C = ρ univ →
      (∀ A ⊆ C, ∀ e ∈ cl ρ A, b e ∈ A) ∧
      (∀ x, (univ.filter fun e => b e = x).card ≤ n) ∧
      (∀ A ⊆ C, (univ.filter fun e => b e ∈ A).card = n*A.card) := by
    by_cases valid : ρ C = C.card ∧ ρ C = ρ univ
    · have span (e : E) : e ∈ cl ρ C :=
        mem_cl.mpr (le_antisymm ((law.mono (subset_univ _)).trans_eq valid.2.symm)
          (law.mono (subset_insert ..)))
      obtain ⟨b,hb⟩ := basisCoordinates law part rows valid.1 span
        (by rwa [← valid.1,valid.2])
      exact ⟨b,fun _ _ => hb⟩
    exact ⟨id,fun a b => (valid ⟨a,b⟩).elim⟩
  choose β hβ using pick
  exact ⟨β,hβ⟩

/-- The only inputs varying with the certificate are the chosen row B,
the column ell, the indexed D and I lists, and five correction lists.
No permission set occurs in this function. -/
noncomputable def unpack (ρ : Finset E → ℕ) (β : Finset E → E → E) (B : Finset E)
    (ell : Fin n) (D I : Fin n → Finset E) (Z₀ Γ O W Z : Finset E) :
    Finset E × (Fin n → Finset E) :=
  let B' := B \ Z₀ ∪ I ell
  let R := decode ρ (β B') (B' \ Z ∪ W) W Γ O (start D I ell)
  let T := R \ I ell ∪ D ell
  (read (β B') Γ O R, fun j => cl ρ (T \ D j ∪ I j))

/-- Every minimal violation admits a record with the actual correction
list sizes used in the counting argument. The row is arbitrary and the
distinguished column may be selected after all the additions are known. -/
theorem Violation.record (h : Violation ρ P V) (law : RankLaw ρ)
    {β : Finset E → E → E} (maps : Coordinates ρ n β)
    (B : Finset E) (ind : ρ B = B.card) (full : ρ B = ρ univ) :
    let F := fun j => cl ρ (V ∩ P j)
    let T := B ∩ V
    let D := fun j => T \ F j
    ∃ I : Fin n → Finset E,
      (∀ j, I j ⊆ V ∩ P j ∧ Disjoint B (I j) ∧ (T \ D j).card + (I j).card = ρ (F j)) ∧
      ∀ ell, ∃ Z₀ ⊆ B, Z₀.card ≤ (I ell).card ∧
        ∃ Γ, Γ.card + (V ∩ F ell).card = n*ρ (F ell) ∧
        ∃ W ⊆ V \ F ell, ∃ Z ⊆ B \ Z₀ ∪ I ell, Z.card ≤ W.card ∧
          unpack ρ β B ell D I Z₀ Γ (V \ F ell) W Z = (V,F) := by
  intro F T D
  choose I sub fresh free cover using fun j => additions law ind V (P j)
  have clean (j : Fin n) : Disjoint T (I j) := Disjoint.mono_left inter_subset_left (fresh j)
  have rank (j : Fin n) : ρ (F j) = (T \ D j ∪ I j).card := by
    change ρ (cl ρ (V ∩ P j)) = _
    rw [← cover j,cl_rank law]
    exact free j
  refine ⟨I,fun j => ⟨sub j,fresh j,?_⟩,fun ell => ?_⟩
  · rw [rank,card_union_of_disjoint (Disjoint.mono_left sdiff_subset (clean j))]
  let R := T \ D ell ∪ I ell
  obtain ⟨Z₀,z₀,cost,inc,ind',span'⟩ :=
    replace law ind (sdiff_subset.trans inter_subset_left : T \ D ell ⊆ B) (free ell)
  let B' := B \ Z₀ ∪ I ell
  have full' : ρ B' = ρ univ := by
    have bound := law.mono span'
    rw [full,cl_rank law] at bound
    exact le_antisymm (law.mono (subset_univ _)) bound
  obtain ⟨coord,fiber,counts⟩ := maps B' ind' full'
  have eq : cl ρ R = F ell := cover ell
  let O := V \ F ell
  let all := univ.filter fun e => β B' e ∈ R
  let Γ := all \ (V ∩ F ell)
  have contains : V ∩ F ell ⊆ all := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,coord R inc e (eq.symm.subset (mem_inter.mp he).2)⟩
  have holes : Γ.card + (V ∩ F ell).card = n*ρ (F ell) := by
    rw [rank ell]
    exact (card_sdiff_add_card_eq_card contains).trans (counts R inc)
  obtain ⟨W,w,_,aug,span⟩ := augment law (indepSubset law ind' inc) O
  obtain ⟨Z,z,cost',inc',ind'',_⟩ := replace law ind' inc aug
  refine ⟨Z₀,z₀,cost,Γ,holes,W,w,Z,z,cost',?_⟩
  obtain ⟨_,back,row,flats⟩ := restore (R := R) (T := T) (D := D) (I := I) (Γ := Γ)
    law h ell (fun _ => rfl) cover (clean ell) rfl fiber (coord R inc)
    (by rw [eq]) (by rw [eq]) w span ind'' inc'
  exact Prod.ext back (funext flats)

end RotaHighGirth.Growing.Permission
