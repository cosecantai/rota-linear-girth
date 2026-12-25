module

public import RotaHighGirth.Bounded

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical

variable {E : Type*} [DecidableEq E] {M : Matroid E} {n : ℕ}
variable {B : Fin n → Finset E}

/-- Total number of occurrences outside a proposed concentration set. -/
def outside (B : Fin n → Finset E) (U : Finset E) :=
  ∑ i, (B i \ U).card

/-- The spread assumption with integer arithmetic. The total outside n labels
must be at least 10⁴ n^(9/5), equivalently its fifth power at least 10²⁰ n⁹. -/
def Spread (B : Fin n → Finset E) : Prop :=
  ∀ U : Finset E, U.card = n → 10^20 * n^9 ≤ (outside B U)^5

/-- Parameters for the reserved columns and local-search estimate. -/
structure Parameters (B : Fin n → Finset E) (h : ℕ) : Prop where
  big : 10 ≤ h
  small : 1000*h ≤ n
  power : 400*n^4 ≤ h^5
  far : ∀ U : Finset E, U.card = n → 1000*h*n ≤ outside B U

private theorem floorBound {d : ℕ} (hn : 0 < n) (high : 10^20 * n^9 ≤ d^5)
    (low : d ≤ n*n) :
    let h := d/(1000*n)
    10 ≤ h ∧ 1000*h ≤ n ∧ 400*n^4 ≤ h^5 ∧ 1000*h*n ≤ d := by
  let h := d/(1000*n)
  have hn' : 0 < n^5 := Nat.pow_pos hn
  have hn4 : 1 ≤ n^4 := Nat.pow_pos hn
  have big : 2000*n ≤ d := by
    by_contra! small
    have h₁ := Nat.pow_le_pow_left small.le 5
    have h₂ := Nat.mul_le_mul_right (n^5) hn4
    nlinarith only [high,h₁,h₂,hn']
  have h₁ : 1000*h*n ≤ d := by
    rw [mul_comm 1000, mul_assoc]
    exact Nat.div_mul_le_self _ _
  have h₂ : 1000*h ≤ n := Nat.le_of_mul_le_mul_right (h₁.trans low) hn
  have h₃ : d < (1000*n) * (h+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₄ : d ≤ 2000*h*n := by nlinarith only [big,h₃]
  have h₅ : 400*n^4 ≤ h^5 := by
    apply Nat.le_of_mul_le_mul_right _ hn'
    have h₆ := Nat.pow_le_pow_left h₄ 5
    nlinarith only [high,h₆,Nat.zero_le (n^9)]
  have h₆ : 10 ≤ h := by
    have h₇ := Nat.pow_le_pow_left (show h ≤ n by omega) 4
    have h₈ := Nat.mul_le_mul_left h h₇
    by_contra! bad
    have h₉ := Nat.mul_le_mul_right (n^4) (show h ≤ 10 by omega)
    nlinarith only [h₅,h₈,h₉,hn4]
  exact ⟨h₆,h₂,h₅,h₁⟩

theorem parametersExist (hn : 0 < n) (size : ∀ i, (B i).card = n)
    (spread : Spread B) : ∃ h, Parameters B h := by
  let j : Fin n := ⟨0,hn⟩
  have ex : ∃ d, ∃ U : Finset E, U.card = n ∧ outside B U = d := ⟨_,B j,size j,rfl⟩
  obtain ⟨U,sU,hu⟩ := Nat.find_spec ex
  have low : outside B U ≤ n*n := by
    have le := sum_le_sum (s := univ) (fun i _ =>
      (card_le_card (show B i \ U ⊆ B i from sdiff_subset)).trans_eq (size i))
    simpa [outside] using le
  obtain ⟨h₁,h₂,h₃,h₄⟩ := floorBound hn (spread U sU) low
  refine ⟨_,h₁,h₂,h₃,fun V sv => h₄.trans ?_⟩
  rw [hu]
  exact Nat.find_min' ex ⟨V,sv,rfl⟩

/-- The local numerical contradiction for the light-pair argument. -/
theorem spreadImpossible {u v w h S : ℕ} (hh : 10 ≤ h)
    (hu : h ≤ u) (hv : h ≤ v) (hw : w ≤ n)
    (joint : 1000*n ≤ (w+3)*h) (hn : h ≤ n)
    (lower : u*v ≤ S+2*v+u)
    (upper : w*S ≤ 3*S + (n+3*w)*(v+1)+(n+2*w)*u) : False := by
  have h₁ := Nat.mul_le_mul_right v (show 10 ≤ u by omega)
  have h₂ := Nat.mul_le_mul_left u (show 10 ≤ v by omega)
  have half : u*v ≤ 2*S := by omega
  have h₃ := Nat.mul_le_mul_right S joint
  have h₄ := Nat.mul_le_mul_right h upper
  have h₅ := Nat.mul_le_mul_right S hn
  have h₆ := Nat.mul_le_mul_right ((v+1)*h) hw
  have h₇ := Nat.mul_le_mul_right (u*h) hw
  have h₈ := Nat.mul_le_mul_right (v*n) hu
  have h₉ := Nat.mul_le_mul_right (u*n) hv
  have ha := Nat.mul_le_mul_right n half
  have hb := Nat.mul_le_mul_right (n*h) (show 1 ≤ v by omega)
  have pos := Nat.mul_pos (show 0 < n by omega) (show 0 < S by omega)
  nlinarith only [h₃,h₄,h₅,h₆,h₇,h₈,h₉,ha,hb,pos]

theorem Scene.noSpread (S : Scene M B) (rk : M.eRank = n) (hg : HighGirth M n)
    {h : ℕ} (p : Parameters B h) (many : 100*h ≤ S.fan.I.card)
    (joint : h^3 * S.fan.I.card ≤
      32*n^2 * ((∑ j, (S.fan.missing (cols S.grid j)).card) + 120*n)) : False := by
  have hh := p.big
  have hsmall := p.small
  have hn : 0 < n := by omega
  let k := fun j => (S.fan.missing (cols S.grid j)).card
  obtain ⟨j,_,hmax⟩ := exists_max_image univ k ⟨⟨0,hn⟩,mem_univ _⟩
  have le : ∑ i, k i ≤ n * k j := by simpa using sum_le_sum hmax
  have avg : 1000*n ≤ k j*h := by
    have a := Nat.mul_le_mul_left (h^4) many
    have b := Nat.mul_le_mul_right h joint
    have c := Nat.mul_le_mul_left (n^2*h) le
    have d := Nat.mul_le_mul_right (n^3) (show h ≤ n by omega)
    have e := p.power
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n^3 from Nat.pow_pos hn)
    dsimp [k] at c ⊢
    nlinarith only [a,b,c,d,e,Nat.zero_le (n^4)]
  have pos : 0 < k j := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at avg
    omega
  obtain ⟨F,⟨D⟩,nt,nk,nd⟩ :=
    (S.support j (card_pos.mp pos)).orient rk hg (l := h) (by omega)
  have hu : h ≤ F.I.card := by omega
  have hw : (F.missing (cols S.grid j)).card ≤ n := by
    apply le_trans _ F.size.le
    exact card_le_card ((filter_subset _ _).trans (F.src.trans sdiff_subset))
  have hw' : 1000*n ≤ ((F.missing (cols S.grid j)).card+3)*h :=
    avg.trans (Nat.mul_le_mul_right h nk)
  have low := D.lower rk hg
  have big : F.I.card < D.total := by
    have hu' := Nat.mul_le_mul_right (cols S.grid j \ F.B).card (hh.trans hu)
    have hv' := Nat.mul_le_mul_left F.I.card (hh.trans nd)
    omega
  exact spreadImpossible hh hu nd hw hw' (by omega) low (D.upper rk hg big)

/-- Local input proved by lightConstruction in SpreadSelection. This is the
pair-omission estimate of Lemma 5.2 for the family in Lemma 5.3. -/
def LightConstruction (M : Matroid E) (B : Fin n → Finset E) : Prop :=
  ∀ h, Parameters B h → (∀ G, Proper B G → ∃ j, ¬M.IsBase (cols G j)) →
    ∃ S : Scene M B, 100*h ≤ S.fan.I.card ∧ h^3 * S.fan.I.card ≤
      32*n^2 * ((∑ j, (S.fan.missing (cols S.grid j)).card) + 120*n)

theorem spreadOfLight (hn : 3 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (spread : Spread B) (build : LightConstruction M B) :
    Full M B := by
  obtain ⟨h,p⟩ := parametersExist (by omega) (fun i => baseSize rk (rows i)) spread
  by_contra bad
  unfold Full at bad
  push Not at bad
  obtain ⟨S,many,joint⟩ := build h p bad
  exact S.noSpread rk hg p many joint

theorem concentrationOfLight (hn : 3 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (build : LightConstruction M B) (bad : ¬Full M B) :
    ∃ U : Finset E, U.card = n ∧ (outside B U)^5 < 10^20 * n^9 := by
  have h : ¬Spread B := fun sp => bad (spreadOfLight hn rk rows hg sp build)
  unfold Spread at h
  push Not at h
  exact h

end RotaHighGirth
