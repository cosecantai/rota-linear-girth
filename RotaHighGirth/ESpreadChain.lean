module
public import RotaHighGirth.ESpreadDirect

/-! The two long rotations share a single loss pattern. When the heavy
label starts at X, the final receiver D coincides with X. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n b h l a H : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E} {L : Fin n → Finset (Fin n)}
  {X Y D F K U P Q S i j t r : Fin n} {Z W Z' W' : Finset (Fin n)}
  {c : Choices n}

variable {N : Grid n E} {R : Fin n} {x : E}

theorem Scheme.memOpt (l P : Fin n) (e : Prop) [Decidable e] :
    l ∈ opt (decide e) P ↔ l=P ∧ e := by
  by_cases h : e <;> simp [opt,h]

private theorem capEight (Y D F K U P Q S : Fin n) :
    ({Y,D,F,K,U,P,Q,S} : Finset (Fin n)).card ≤ 8 := by
  repeat' first | exact le_rfl | apply (card_insert_le _ _).trans; apply Nat.succ_le_succ

set_option maxHeartbeats 1200000 in
theorem Ready.chain (d : Ready M B O L V G X Y i Z W Z' W')
    (ch : Chain B G L a h (insert D Z') W' x i j R Y D F K U P Q S t r)
    (dy : D ≠ Y) (mark : G D i = x)
    (mode : (D=X ∧ j=i) ∨ (D ∉ Z' ∧ G Y j=x ∧ G X i ∉ cols G D))
    (res : ChainResult L G N a X Y D F K U P Q S i j t r)
    (budget : 12+6*a ≤ b) (D₀ : Fin n) (dummy : D ≠ X → D₀=D) :
    ∃ s : Scheme, Executes M B O L V G X Y i Z W b (D₀,F,K,U,P,Q,S) s := by
  let s : Scheme := (if D=X then 1 else 2,decide (G F j ∈ cols G Y),
    decide (G K t ∈ cols G F),decide (G U r ∈ cols G K))
  let c : Choices n := (D₀,F,K,U,P,Q,S)
  let T := s.receivers Y c
  let p := s.origin V X Y c
  let src := if D=X then Y else D
  have mem (l) : l ∈ T ↔ l=Y ∨ (l=D ∧ D≠X) ∨ l=F ∨ l=K ∨ l=U ∨
      (l=P ∧ G F j ∈ cols G Y) ∨ (l=Q ∧ G K t ∈ cols G F) ∨ (l=S ∧ G U r ∈ cols G K) := by
    by_cases e : D=X
    · simp [T,s,c,Scheme.receivers,e,Scheme.memOpt]
    simp [T,s,c,Scheme.receivers,dummy e,e,Scheme.memOpt]
  have yr := (mem Y).mpr (.inl rfl)
  have fr := (mem F).mpr (.inr (.inr (.inl rfl)))
  have kr := (mem K).mpr (.inr (.inr (.inr (.inl rfl))))
  have ur := (mem U).mpr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have f := ch.f
  have k := ch.k
  have un := ch.u
  have pn := ch.p
  have qn := ch.q
  have sn := ch.s
  simp only [mem_insert,not_or] at f k un pn qn sn
  obtain ⟨fd,fz⟩ := f
  obtain ⟨kd,kz⟩ := k
  obtain ⟨uf,uk,ud,uz⟩ := un
  obtain ⟨pu,pf,pk,pd,pz⟩ := pn
  obtain ⟨qp,qu,qf,qk,qd,qz⟩ := qn
  obtain ⟨sq,sp,su,sf,sk,sd,sz⟩ := sn
  have dx (ne : D≠X) : D ∉ Z' ∧ G Y j=x ∧ G X i ∉ cols G D :=
    mode.resolve_left (fun m => ne m.1)
  have dr : D ∈ insert X T := by
    by_cases ne : D=X
    · exact mem_insert.mpr (.inl ne)
    exact mem_insert_of_mem ((mem D).mpr (.inr (.inl ⟨rfl,ne⟩)))
  have sr : src ∈ insert X T := by
    unfold src; split
    · exact mem_insert_of_mem yr
    exact dr
  have ej : G src i = G Y j := by
    unfold src; split
    · rename_i e
      rw [(mode.resolve_right (fun z => z.1 (e.symm ▸ d.zx))).2]
    exact mark.trans (dx ‹_›).2.1.symm
  have et : G D i = G F t := mark.trans ch.relay.labelF.symm
  have er : G D i = G K r := mark.trans ch.relay.labelK.symm
  have allowed (l) (hl : l ∈ T) : l=Y ∨ l ∉ Z' := by
    rcases (mem l).mp hl with e|⟨e,h⟩|e|e|e|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · exact .inl e
    · exact .inr (e.symm ▸ (dx h).1)
    · exact .inr (e.symm ▸ fz)
    · exact .inr (e.symm ▸ kz)
    · exact .inr (e.symm ▸ uz)
    · exact .inr (e.symm ▸ pz)
    · exact .inr (e.symm ▸ qz)
    exact .inr (e.symm ▸ sz)
  obtain ⟨nx,clean,same⟩ := d.clear allowed
  have neq (l) (hz : l ∉ Z') : l ≠ X ∧ l ≠ Y :=
    ⟨fun e => hz (e.symm ▸ d.zx),fun e => hz (e.symm ▸ d.zy)⟩
  obtain ⟨fx,fy⟩ := neq F fz
  obtain ⟨kx,ky⟩ := neq K kz
  obtain ⟨ux,uy⟩ := neq U uz
  obtain ⟨px,py⟩ := neq P pz
  obtain ⟨qx,qy⟩ := neq Q qz
  obtain ⟨sx,sy⟩ := neq S sz
  have fk := ch.relay.FK
  let v := if D=X then r else i
  have tar : Balance (G X) (N X) (G X v) (G Y i) := by
    by_cases e : D=X
    · simpa [v,e] using res.endCol
    simpa [v,e] using res.target d.distinct e
  refine ⟨s,d.pack (R:=T) (p:=p) res.edit budget ?_ nx clean ?_ same tar ?_ ?_ ?_⟩
  · apply le_trans _ (capEight Y D F K U P Q S)
    apply card_le_card
    intro l hl
    rcases (mem l).mp hl with e|⟨e,_⟩|e|e|e|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  · intro l hl
    obtain ⟨ne,off⟩ := not_or.mp (mt mem_insert.mpr hl)
    by_cases e : l=P
    · subst l
      exact (res.donor.unused (fun z => off ((mem P).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,z⟩))))))))).2
    by_cases e' : l=Q
    · subst l
      exact (res.first.unused (fun z => off ((mem Q).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,z⟩)))))))))).2
    by_cases e'' : l=S
    · subst l
      exact (res.middle.unused (fun z => off ((mem S).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨rfl,z⟩))))))))))).2
    apply res.off
    have ld : l ≠ D := fun eq => hl (eq.symm ▸ dr)
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne,fun h => off (h.symm ▸ yr),ld,fun h => off (h.symm ▸ fr),fun h => off (h.symm ▸ kr),
      fun h => off (h.symm ▸ ur),e,e',e''⟩
  · unfold v; split
    · exact .inr ch.allowed
    exact .inl rfl
  · by_cases e : D=X
    · rw [show p X = ⟨X,K,X,id⟩ by simp [p,s,c,Scheme.origin,e]]
      exact ⟨mem_insert_self ..,kr,mem_insert_self ..,r,by simpa [e] using er,
        fun _ h => ch.allowed (d.skip h),by simp [v,e]⟩
    rw [show p X = ⟨Y,Y,X,id⟩ by simp [p,s,c,Scheme.origin,e]]
    exact ⟨mem_insert_of_mem yr,yr,mem_insert_self ..,i,rfl,fun _ => d.common,by simp [v,e]⟩
  intro l hl
  rcases (mem l).mp hl with e|⟨e,h⟩|e|e|e|⟨e,hit⟩|⟨e,hit⟩|⟨e,hit⟩ <;> subst l
  · rw [show p Y = ⟨Y,Y,Y,id⟩ by simp [p,s,c,Scheme.origin,d.distinct.symm]]
    obtain ⟨_,bal,out⟩ := res.donor.receive (d.proper.injective P)
    exact basicReceipt bal out (mem_insert_of_mem yr) yr yr d.distinct.symm rfl
  · rw [show p D = ⟨D,K,D,id⟩ by simp [p,s,c,Scheme.origin,h,dy,dummy h]]
    have bal : Balance (G D) (N D) (G D r) (G X i) := by simpa [h] using res.endCol
    exact basicReceipt bal (dx h).2.2 dr kr hl h er
  · rw [show p F = ⟨src,Y,F,id⟩ by
          by_cases e : D=X
          · simp [p,s,c,src,Scheme.origin,e,fx,fy,Ne.symm pf]
          simp [p,s,c,src,Scheme.origin,e,fx,fy,Ne.symm pf,fd,dummy e]]
    obtain ⟨_,bal,out⟩ := res.first.receive (d.proper.injective Q)
    exact basicReceipt bal out sr yr fr fx ej
  · rw [show p K = ⟨D,F,K,id⟩ by
          by_cases e : D=X
          · simp [p,s,c,Scheme.origin,e,kx,ky,Ne.symm pk,fk.symm]
          simp [p,s,c,Scheme.origin,e,kx,ky,Ne.symm pk,fk.symm,kd,dummy e]]
    obtain ⟨_,bal,out⟩ := res.middle.receive (d.proper.injective S)
    exact basicReceipt bal out dr fr kr kx et
  · rw [show p U = ⟨D,K,U,id⟩ by
          by_cases e : D=X
          · simp [p,s,c,Scheme.origin,e,ux,uy,Ne.symm pu,uf,uk]
          simp [p,s,c,Scheme.origin,e,ux,uy,Ne.symm pu,uf,uk,ud,dummy e]]
    exact basicReceipt res.last ch.absent dr kr ur ux er
  · rw [show p P = ⟨src,Y,F,Scheme.decode V Y P⟩ by
          by_cases e : D=X
          · simp [p,s,c,src,Scheme.origin,e,px,py]
          simp [p,s,c,src,Scheme.origin,e,px,py,pd,dummy e]]
    exact helperReceipt d same res.donor hit yr hl sr yr fr fx ej
  · rw [show p Q = ⟨D,F,K,Scheme.decode V F Q⟩ by
          by_cases e : D=X
          · simp [p,s,c,Scheme.origin,e,qx,qy,qp,qf,qk,qu]
          simp [p,s,c,Scheme.origin,e,qx,qy,qp,qf,qk,qu,qd,dummy e]]
    exact helperReceipt d same res.first hit fr hl dr fr kr kx et
  rw [show p S = ⟨D,K,U,Scheme.decode V K S⟩ by
        by_cases e : D=X
        · simp [p,s,c,Scheme.origin,e,sx,sy,sp,sf,sk,su,sq]
        simp [p,s,c,Scheme.origin,e,sx,sy,sp,sf,sk,su,sq,sd,dummy e]]
  exact helperReceipt d same res.middle hit kr hl dr kr ur ux er

end RotaHighGirth.Growing.ESpread
