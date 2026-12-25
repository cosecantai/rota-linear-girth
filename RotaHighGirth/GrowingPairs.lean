module

public import RotaHighGirth.GrowingRequestExtend
public import RotaHighGirth.GrowingSchedule
public import RotaHighGirth.GrowingBlocks

/-! Combine the omission blocks with residual extension. -/
@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset
variable {E : Type*} [DecidableEq E] {n k h q b l G U M : ℕ}
variable {B C R : Fin n → Finset E} {L : Fin n → Finset (Fin n)} {O : Fin n → Fin n → E}

/-- Only the originally requested label-column pairs need to be retained.
A label with few residual requests also had few before the reserved rounds. -/
theorem Schedule.residual (p : Schedule B C k h L O)
    {D : Finset (Fin n)} (near : n ≤ D.card+h)
    (size : ∀ i, (R i).card = D.card) (col : ∀ e, freq R e ≤ D.card)
    (spread : SpreadRows R (8*(50*h)+G*96)) (marks : Marked R D L O)
    (cap : M ≤ h) (short : G*96 ≤ 49*h)
    (pos : 0 < G) (space : 4*n ≤ G*U) (conflict : 4*k^2 ≤ G)
    (risk : n^2*G*(2*M)^96 < G^96)
    (room : 2*(U*(k+k*n/(M+1))) ≤ M+1)
    (load : U*(k+k*n/(M+1)) ≤ 50*h) :
    ∃ F : Fin n → Fin n → E, (∀ j ∈ D, Function.Injective (F j)) ∧
      (∀ i, D.image (fun j => F j i) = R i) ∧ (∀ j ∈ D, C j ⊆ cols F j) := by
  let K (j : Fin n) := (L j).filter fun i => O j i ∈ C j
  have sub (j : Fin n) : K j ⊆ L j := filter_subset _ _
  have eq (j : Fin n) : (K j).image (O j) = C j := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (p.keep j hx)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  have mk : Marked R D K O :=
    ⟨fun j hj i hi => marks.holds j hj i (sub j hi),
     fun j hj => (marks.inj j hj).mono (coe_subset.mpr (sub j)),
     fun j hj t ht i hi hl => marks.rowInj j hj t ht i (sub j hi) (sub t hl)⟩
  have bound (j : Fin n) (hj : j ∈ D) : (K j).card ≤ k := by
    rw [← card_image_iff.mpr (mk.inj j hj),eq]
    exact p.size j
  have lo (x : E) (hx : (requests D K O x).card ≤ M) : freq C x ≤ 10*h := by
    have inc : (univ.filter fun j => x ∈ C j) ⊆ requests D K O x ∪ Dᶜ := by
      intro j hj
      by_cases jd : j ∈ D
      · exact mem_union_left _ (mem_filter.mpr ⟨jd,by rw [eq]; exact (mem_filter.mp hj).2⟩)
      exact mem_union_right _ (mem_compl.mpr jd)
    have v := (card_le_card inc).trans (card_union_le _ _)
    rw [card_compl,Fintype.card_fin] at v
    unfold freq
    omega
  have light (i : Fin n) :
      (D.filter fun j => i ∈ K j ∧ (requests D K O (O j i)).card ≤ M).card ≤ k := by
    apply le_trans _ (p.lowRow i)
    apply card_le_card
    intro j hj
    obtain ⟨used,low⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,sub j used,lo _ low⟩
  have width : D.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have total : ∑ j ∈ D, (K j).card ≤ k*n := by
    apply (sum_le_sum bound).trans
    rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ width
  obtain ⟨F,inj,rows,held⟩ := extend mk width (by omega : n+G*96 ≤ D.card+50*h)
    size col spread (fun j hj => (card_filter_le ..).trans (bound j hj))
    light total pos space conflict risk room load
  refine ⟨F,inj,rows,fun j hj x hx => ?_⟩
  obtain ⟨i,hi⟩ := held x j hj (mem_filter.mpr ⟨hj,by rwa [eq]⟩)
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩

/-- A reserved column only loses its omission guarantee for a pair
through a mark on one of the two labels. -/
private theorem omissions (p : Schedule B C k h L O)
    {F : Fin n → Finset E} {S : Finset (Fin n)} {A : Fin n → Fin n → E} (ok : Proper B A)
    (preserved : ∀ j ∈ S, ∀ e ∈ F j, e ∈ cols A j → e ∈ (L j).image (O j))
    (pairs : ∀ x y, freq B x+h ≤ n → freq B y+h ≤ n →
      l+2*b ≤ (S.filter fun j => (∀ i, x ∈ B i → x ∈ F j) ∧
        (∀ i, y ∈ B i → y ∈ F j)).card) (bd : b ≤ 10*h)
    (x y : E) (lx : freq B x+h ≤ n) (ly : freq B y+h ≤ n)
    (sx : freq C x ≤ b) (sy : freq C y ≤ b) :
    l ≤ (S.filter fun j => x ∉ cols A j ∧ y ∉ cols A j).card := by
  let good := S.filter fun j => x ∉ cols A j ∧ y ∉ cols A j
  let blocked (e : E) := univ.filter fun j => e ∈ C j
  let test (e : E) (j : Fin n) := ∀ i, e ∈ B i → e ∈ F j
  have hit (e : E) (low : freq C e ≤ b) (j : Fin n) (hj : j ∈ S)
      (t : test e j) (mem : e ∈ cols A j) : j ∈ blocked e := by
    have m := mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have inside : A j i ∈ B i := by
      rw [← ok.2 i]
      exact mem_image.mpr ⟨j, mem_univ _,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, p.low _ (low.trans bd) j
      (preserved j hj _ (t i inside) mem)⟩
  have inc : S.filter (fun j => test x j ∧ test y j) ⊆ good ∪ (blocked x ∪ blocked y) := by
    intro j hj
    obtain ⟨m,tx,ty⟩ := mem_filter.mp hj
    by_cases a : x ∈ cols A j
    · exact mem_union_right _ (mem_union_left _ (hit x sx j m tx a))
    by_cases d : y ∈ cols A j
    · exact mem_union_right _ (mem_union_right _ (hit y sy j m ty d))
    exact mem_union_left _ (mem_filter.mpr ⟨m,a,d⟩)
  have bound : (blocked x ∪ blocked y).card ≤ b+b :=
    (card_union_le ..).trans (Nat.add_le_add sx sy)
  have count := (pairs x y lx ly).trans ((card_le_card inc).trans (card_union_le ..))
  change l ≤ good.card
  omega

/-- Produce a proper grid with the original requests and enough simultaneous
omissions in the small set of reserved columns. -/
theorem fill (size : ∀ i, (B i).card = n) (arr : ∀ i, univ.image (fun j => O j i) = B i)
    (inj : ∀ j, Set.InjOn (O j) (L j)) (cl : ∀ j, (L j).card ≤ k)
    (rw : ∀ i, (taken L i).card ≤ k) (spread : SpreadRows B (1000*h))
    (kh : k ≤ h) (scale : k*n ≤ h*h)
    (big : 2560000 ≤ h) (cube : n^2 ≤ h^3) (small : 1000*h ≤ n)
    (colors : 5*n ≤ q*h) (qsmall : q ≤ n) (bd : b ≤ 10*h)
    (slots : q*q*(l+2*b) < h) (cap : M ≤ h) (short : G*96 ≤ 49*h)
    (pos : 0 < G) (space : 4*n ≤ G*U) (conflict : 4*k^2 ≤ G)
    (risk : n^2*G*(2*M)^96 < G^96)
    (room : 2*(U*(k+k*n/(M+1))) ≤ M+1)
    (load : U*(k+k*n/(M+1)) ≤ 50*h) :
    ∃ A : Fin n → Fin n → E, ∃ S : Finset (Fin n),
      Proper B A ∧ (∀ j, (L j).image (O j) ⊆ cols A j) ∧ S.card = q*q*(l+2*b) ∧
      ∀ x y, freq B x+h ≤ n → freq B y+h ≤ n →
        freq (fun j => (L j).image (O j)) x ≤ b →
        freq (fun j => (L j).image (O j)) y ≤ b →
        l ≤ (S.filter fun j => x ∉ cols A j ∧ y ∉ cols A j).card := by
  have hn : 0 < n := by omega
  obtain ⟨J,P,p⟩ := schedule (rowsFromMask size arr inj) arr kh (by omega) scale hn cl rw
  obtain ⟨S,F,sz,bound,rare,pairs⟩ := makeBlocks big cube hn size colors qsmall
    (by omega : q*q*(l+2*b) ≤ n)
  let T := Sᶜ
  have ts : T.card = n-S.card := by rw [show T = Sᶜ from rfl,card_compl,Fintype.card_fin]
  have near : n ≤ T.card + h := by omega
  have ds : univ \ T = S := by simp [T]
  have initial : SpreadRows B (8*(50*h)+G*96+(univ \ T).card) := by
    intro V hv
    exact (Nat.mul_le_mul_right n (by rw [ds]; omega : 8*(50*h)+G*96+(univ \ T).card ≤ 1000*h)).trans
      (spread V hv)
  have rowSize (i : Fin n) : (B i).card = (univ : Finset (Fin n)).card := by
    rw [size,card_univ,Fintype.card_fin]
  have colSize (e : E) : freq B e ≤ (univ : Finset (Fin n)).card := card_filter_le ..
  obtain ⟨A,proper,rows,kept,omitF⟩ := reservePairs (subset_univ T)
    (by simp) near (by omega) rowSize colSize (by omega) initial p.marks p.col p.row p.bound
    _ F p.keep (fun j _ => bound j)
    (fun j _ e he => by have := rare j e he; omega)
    (fun _ mk si co sp => p.residual near si co sp mk cap short pos space conflict risk room load)
  have pg : Proper B A := ⟨fun j => proper j (mem_univ _),rows⟩
  rw [ds] at omitF
  exact ⟨A,S,pg,fun j => kept j (mem_univ _),sz,omissions p pg omitF pairs bd⟩

end RotaHighGirth.Growing.Request
