/-
Adapted from `Formal/Ready.lean`, which specializes `Legato.freakOp` of OpenAI's library
(`YM`, Apache License 2.0, commit 3456e5e7).
-/
import YMFlowBridge.Statements.Params
import YMFlowBridge.Statements.Group
import Ready

/-!
# Proof of T1

The sheet and the floor are those of `YM.HS.supplied` (`Ready.lean:23-48`). Above a floor the bar is chosen first:
`Bar.exists_above` is applied with `B₀` in place of `2`, and the family comes from `fixed_prefix` and
`prefix_family_with`, which keep `F.bar = D.value`.
-/

namespace Bridge.T1

open Filter Lattice YM YM.HS YM.RG YM.RG.Supply YM.RG.Shoot
open YM.PhysicalNext YM.PhysicalNext.Repeat YM.Push.PriceCompiler

theorem proof (n : ℕ) (h0a : T0a.Stmt) : T1.Stmt n := by
  have hG : (G n).Simple := h0a n
  obtain ⟨K,hpen,hK⟩ := YM.Axial.viable (G n) 1 one_pos
  let ord : ThroughLaunch.Orders := ⟨4, max 6, max 2, fun _ => 100⟩
  have hd : ThroughLaunch.Draft ord :=
    ⟨le_rfl,fun _ _ h => max_le_max le_rfl h,fun _ _ h => max_le_max le_rfl h,
      fun _ _ _ => le_rfl,fun _ => by norm_num [ord],fun _ => le_rfl,fun _ => le_rfl⟩
  obtain ⟨tab⟩ := Luna.Tableau.access 300 (q:=2) (by norm_num)
  obtain ⟨t,_,_,ht⟩ := Jams.ball_on (q:=2) (s:=1) (r:=1) le_rfl one_pos le_rfl one_pos
  obtain ⟨s,T,_,_,hs,hfirst,τ,_,get⟩ := Legato.freakOp hG hK hd
    (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => le_rfl) tab ht (fun _ => le_rfl)
  let p := (ThroughLaunch.bountyV s T τ).p
  obtain ⟨m,hm⟩ := arbitrary_first p hG
  refine ⟨p,hfirst.first,(congrArg KernelChoices.penalty hs).trans hpen,m,?_⟩
  intro L hL hodd B₀
  obtain ⟨w,hw⟩ := hm L hL hodd
  rw [← hw]
  obtain ⟨_,go⟩ := get τ le_rfl
  obtain ⟨wages,pay⟩ := go w
  let e : Next.Scheduling.Exchange := ⟨0,0,1,1,1,0,0,by norm_num⟩
  obtain ⟨_,post⟩ := pay wages le_rfl
    (fun _ _ => ⟨1,0,1,1,le_rfl,one_pos,one_pos⟩) (fun _ _ => e)
  obtain ⟨θ,_,cont⟩ := post (fun _ => 1) (fun _ => one_pos)
  let delays : Delays θ := ⟨fun _ => 0,fun _ _ => 0,fun _ => 1,fun _ => 1⟩
  let menu : JointLoad.Clockwork.Menu :=
    ⟨Push.SectorMeasure.Chi.canonical,1,0,0,0,0,0,0,one_pos,le_rfl⟩
  obtain ⟨V,_,produce⟩ := cont (fun _ _ => menu) (fun _ _ => ⟨40,0,1,le_rfl⟩) delays
  let cutoff (j : ℕ) :=
    max (V.betaEntry j) (max (Flux.chargeRate (p.profile j))
      (Flux.chargeRate (p.profile p.first)))
  let later : Delays θ := { V with betaEntry := cutoff }
  have inc : DelayLe V later := ⟨fun _ => le_max_left ..,le_rfl,le_rfl,le_rfl⟩
  obtain ⟨D,hD⟩ := Bar.exists_above later B₀
  let initial : Wait D := ⟨fun _ => 0,fun _ _ => 0,fun _ => by simp,0⟩
  obtain ⟨B,_,obtainFactor⟩ := produce later inc D initial
  obtain ⟨M,hM⟩ := fixed_prefix hG B
  obtain ⟨F,hF,_⟩ := prefix_family_with B M hM (by
    intro W high win per a ok divs
    obtain ⟨_,X,hX,_,data,_⟩ := obtainFactor W high win per a ok divs
    obtain ⟨_,_,_,_,_,_,_,roof,_⟩ := data
    obtain ⟨songs⟩ := Roof.Lyrics.licenses roof
    rw [← hX]
    exact ⟨songs.tunes,fun _ _ => songs.supplier hG⟩)
  exact ⟨F, hF ▸ hD⟩

end Bridge.T1
