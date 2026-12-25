module
public import RotaHighGirth.ELightRaw

/-! Apply the three disjoint optional helper paths to a heavy cycle. -/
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

set_option maxHeartbeats 800000 in
theorem chainResult (ch : Chain B G L a h Z W x i j R Y D F K U P Q S t r)
    (freeX : i ∉ L X) (freeY : i ∉ L Y) (zx : X ∈ Z) (zy : Y ∈ Z) (zd : D ∈ Z)
    (dy : D ≠ Y)
    (mode : (D = X ∧ j = i ∧ G X i = x) ∨
      (D ≠ X ∧ j ≠ i ∧ i ∉ L D ∧ j ∉ L Y ∧ G D i = x ∧ G Y j = x)) :
    ∃ V, ChainResult L G V a X Y D F K U P Q S i j t r := by
  obtain ⟨V,m⟩ := rawChain ch freeX freeY zx zy zd dy mode
  have p := ch.p
  have q := ch.q
  have s := ch.s
  have u := ch.u
  simp only [mem_insert,not_or] at p q s u
  obtain ⟨pu,pf,pk,pz⟩ := p
  obtain ⟨qp,qu,qf,qk,qz⟩ := q
  obtain ⟨sq,sp,su,sf,sk,sz⟩ := s
  have dis (w : Fin n) (nz : w ∉ Z) (d : w ≠ U) (e : w ≠ F) (f : w ≠ K) :
      V w = G w ∧ (∀ c ∈ Z, c ≠ w) := by
    have g (c) (hc : c ∈ Z) : c ≠ w := fun eq => nz (eq ▸ hc)
    exact ⟨m.off w (by simp [Ne.symm (g X zx),Ne.symm (g Y zy),Ne.symm (g D zd),d,e,f]),g⟩
  obtain ⟨op,np⟩ := dis P pz pu pf pk
  obtain ⟨oq,nq⟩ := dis Q qz qu qf qk
  obtain ⟨os,ns⟩ := dis S sz su sf sk
  have fy : F ≠ Y := fun e => ch.f (e.symm ▸ zy)
  have ky : K ≠ Y := fun e => ch.k (e.symm ▸ zy)
  obtain ⟨A,e₁,y,o₁⟩ := patch ch.firstTest (np Y zy) m.donor m.sameY op
  have af := o₁ F fy (Ne.symm pf)
  have aq := (o₁ Q (nq Y zy).symm qp).trans oq
  obtain ⟨C,e₂,f,o₂⟩ := patch (V:=A) ch.midTest (Ne.symm qf)
    (by rw [af]; exact m.first) (by rw [af]; exact m.sameF) aq
  have ck := (o₂ K ch.relay.FK.symm (Ne.symm qk)).trans (o₁ K ky (Ne.symm pk))
  have cs := (o₂ S sf sq).trans ((o₁ S (ns Y zy).symm sp).trans os)
  obtain ⟨H,e₃,k,o₃⟩ := patch (V:=C) ch.lastTest (Ne.symm sk)
    (by rw [ck]; exact m.middle) (by rw [ck]; exact m.sameK) cs
  have fixed (c) (nY : c ≠ Y) (nF : c ≠ F) (nK : c ≠ K) (nP : c ≠ P)
      (nQ : c ≠ Q) (nS : c ≠ S) : H c = V c :=
    (o₃ c nK nS).trans ((o₂ c nF nQ).trans (o₁ c nY nP))
  refine ⟨H,(((m.edit.trans e₁).trans e₂).trans e₃).weaken (by omega),
    ?_,?_,?_,?_,k,?_,?_⟩
  · intro c hc
    simp only [mem_insert,mem_singleton,not_or] at hc
    obtain ⟨ax,ay,ad,bf,bk,bu,bp,bq,bs⟩ := hc
    exact (fixed c ay bf bk bp bq bs).trans (m.off c (by simp [ax,ay,ad,bf,bk,bu]))
  · intro xy d
    rw [fixed X xy (fun e => ch.f (e ▸ zx)) (fun e => ch.k (e ▸ zx)) (np X zx) (nq X zx) (ns X zx)]
    exact m.target xy d
  · rw [o₃ Y ky.symm (ns Y zy),o₂ Y fy.symm (nq Y zy),
      o₃ P pk (Ne.symm sp),o₂ P pf (Ne.symm qp)]
    exact y
  · rw [o₃ F ch.relay.FK (Ne.symm sf),o₃ Q qk (Ne.symm sq)]
    exact f
  · rw [fixed U (fun e => u.2.2 (e.symm ▸ zy)) u.1 u.2.1 (Ne.symm pu) (Ne.symm qu) (Ne.symm su)]
    exact m.last
  rw [fixed D dy ch.relay.FD.symm ch.relay.KD.symm (np D zd) (nq D zd) (ns D zd)]
  exact m.endCol

end RotaHighGirth.Growing.ESpread
