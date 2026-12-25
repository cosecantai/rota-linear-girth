module
public import RotaHighGirth.ELightStarter

/-! Execute both heavy cycles. The first rotation puts the transported
heavy label in the donor, so the remaining four exchanges are identical
in both cases. -/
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

structure Raw (L : Fin n → Finset (Fin n)) (G V : Grid n E)
    (X Y D F K U i j t r : Fin n) : Prop where
  edit : Edit L G V 12
  off : ∀ c ∉ ({X,Y,D,F,K,U} : Finset (Fin n)), V c = G c
  target : X ≠ Y → D ≠ X → Balance (G X) (V X) (G X i) (G Y i)
  donor : Balance (G Y) (V Y) (G Y i) (G F j)
  first : Balance (G F) (V F) (G F j) (G K t)
  middle : Balance (G K) (V K) (G K t) (G U r)
  last : Balance (G U) (V U) (G U r) (G D r)
  endCol : Balance (G D) (V D) (G D r) (if D = X then G Y i else G X i)
  sameY : ∀ v ∉ ({i,j} : Finset (Fin n)), V Y v = G Y v
  sameF : ∀ v ∉ ({j,t} : Finset (Fin n)), V F v = G F v
  sameK : ∀ v ∉ ({t,r} : Finset (Fin n)), V K v = G K v

set_option maxHeartbeats 800000 in
theorem rawChain (ch : Chain B G L a h Z W x i j R Y D F K U P Q S t r)
    (freeX : i ∉ L X) (freeY : i ∉ L Y) (zx : X ∈ Z) (zy : Y ∈ Z) (zd : D ∈ Z)
    (dy : D ≠ Y)
    (mode : (D = X ∧ j = i ∧ G X i = x) ∨
      (D ≠ X ∧ j ≠ i ∧ i ∉ L D ∧ j ∉ L Y ∧ G D i = x ∧ G Y j = x)) :
    ∃ V, Raw L G V X Y D F K U i j t r := by
  have freeD : i ∉ L D := mode.elim (fun e => e.1.symm ▸ freeX) fun m => m.2.2.1
  have freeJ : j ∉ L Y := mode.elim (fun e => e.2.1.symm ▸ freeY) fun m => m.2.2.2.1
  have dx : G D i = x := mode.elim (fun e => e.1.symm ▸ e.2.2) fun m => m.2.2.2.2.1
  obtain ⟨V,s⟩ := starter freeX freeY freeD dy G
  have yx : V Y j = x := by
    rcases mode with ⟨_,e,_⟩|m
    · rw [e,s.atY,dx]
    rw [s.same Y j m.2.1,m.2.2.2.2.2]
  have p := ch.relay
  have fx : F ≠ X := fun e => ch.f (e.symm ▸ zx)
  have fy : F ≠ Y := fun e => ch.f (e.symm ▸ zy)
  have kx : K ≠ X := fun e => ch.k (e.symm ▸ zx)
  have ky : K ≠ Y := fun e => ch.k (e.symm ▸ zy)
  have v := ch.u
  simp only [mem_insert,not_or] at v
  obtain ⟨uf,uk,nz⟩ := v
  have ux : U ≠ X := fun e => nz (e.symm ▸ zx)
  have uy : U ≠ Y := fun e => nz (e.symm ▸ zy)
  have ud : U ≠ D := fun e => nz (e.symm ▸ zd)
  have vf := s.off F fx fy p.FD
  have vk := s.off K kx ky p.KD
  have vu := s.off U ux uy ud
  let A := exch V Y F j
  let C := exch A F K t
  let H := exch C K D r
  have ak : A K = G K := (exchOff ky p.FK.symm).trans vk
  have hu : H U = G U := (exchOff uk ud).trans ((exchOff uf uk).trans
    ((exchOff uy uf).trans vu))
  have cd : C D = V D := (exchOff p.FD.symm p.KD.symm).trans (exchOff dy p.FD.symm)
  have atx : A F t = x := by simp [A,exch,p.ti,vf,p.labelF]
  have crx : C K r = x := by simp [C,exch,p.tr.symm,ak,p.labelK]
  have cdr : C D r = G D r := by rw [cd,s.same D _ ch.ri]
  have hkr : H K r = G D r := by simp [H,exch,cdr]
  refine ⟨exch H K U r,(((s.edit.trans (Edit.exch V freeJ p.first.1)).trans
    (Edit.exch A p.moveF p.middle.1)).trans (Edit.exch C p.moveK p.last.1)).trans
    (Edit.exch H p.moveK ch.last.1),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro c m
    simp only [mem_insert,mem_singleton,not_or] at m
    obtain ⟨cx,cy,cd',cf,ck,cu⟩ := m
    exact (exchOff ck cu).trans ((exchOff ck cd').trans ((exchOff cf ck).trans
      ((exchOff cy cf).trans (s.off c cx cy cd'))))
  · intro xy d
    have off : exch H K U r X = V X := (exchOff kx.symm ux.symm).trans
      ((exchOff kx.symm d.symm).trans ((exchOff fx.symm kx.symm).trans (exchOff xy fx.symm)))
    rw [off]
    exact s.target xy d
  · have off : exch H K U r Y = A Y := (exchOff ky.symm uy.symm).trans
      ((exchOff ky.symm dy.symm).trans (exchOff fy.symm ky.symm))
    rw [off]
    apply s.donor.trans
    simpa only [yx,dx,vf] using exchLeft V Y F j
  · have off : exch H K U r F = C F := (exchOff p.FK (Ne.symm uf)).trans (exchOff p.FK p.FD)
    rw [off]
    have b₁ : Balance (G F) (A F) (G F j) x := by simpa only [vf,yx] using exchRight V Y F j
    exact b₁.trans (by simpa only [atx,ak] using exchLeft A F K t)
  · have b₁ : Balance (G K) (C K) (G K t) x := by simpa only [ak,atx] using exchRight A F K t
    have b₂ : Balance (C K) (H K) x (G D r) := by simpa only [crx,cdr] using exchLeft C K D r
    exact (b₁.trans b₂).trans (by simpa only [hkr,hu] using exchLeft H K U r)
  · simpa only [hu,hkr] using exchRight H K U r
  · rw [exchOff p.KD.symm ud.symm]
    apply s.dest.join
    have b := exchRight C K D r
    rw [cdr,crx,cd] at b
    rw [dx]
    exact b
  · intro c m
    simp only [mem_insert,mem_singleton,not_or] at m
    have off : exch H K U r Y = A Y := (exchOff ky.symm uy.symm).trans
      ((exchOff ky.symm dy.symm).trans (exchOff fy.symm ky.symm))
    rw [off]
    simp [A,exch,m.2,s.same Y c m.1]
  · intro c m
    simp only [mem_insert,mem_singleton,not_or] at m
    have off : exch H K U r F = C F := (exchOff p.FK (Ne.symm uf)).trans (exchOff p.FK p.FD)
    rw [off]
    simp [C,A,exch,m.1,m.2,vf]
  intro c m
  simp only [mem_insert,mem_singleton,not_or] at m
  simp [H,C,exch,m.1,m.2,ak]

end RotaHighGirth.Growing.ESpread
