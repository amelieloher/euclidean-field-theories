import Supply
import YM.FullVolume.Phases.Grand
import YM.FullVolume.C.Songbook

/-!
The kernel and schedule are chosen from the Wilson existence construction.
This proof specializes the quantifiers of Legato.freakOp directly. It
keeps one sheet for all sufficiently large odd ratios, then one period
floor for all prefix lengths for each of those ratios.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Lattice RG RG.Supply RG.Shoot
open PhysicalNext PhysicalNext.Repeat Push.PriceCompiler
open scoped Topology

variable {G : Gauge}

theorem supplied (hG : G.Simple) : ∃ p : Sheet G, Supplied p := by
  obtain ⟨K,hpen,hK⟩ := YM.Axial.viable G 1 one_pos
  let ord : ThroughLaunch.Orders := ⟨4, max 6, max 2, fun _ => 100⟩
  have hd : ThroughLaunch.Draft ord :=
    ⟨le_rfl,fun _ _ h => max_le_max le_rfl h,fun _ _ h => max_le_max le_rfl h,
      fun _ _ _ => le_rfl,fun _ => by norm_num [ord],fun _ => le_rfl,fun _ => le_rfl⟩
  obtain ⟨tab⟩ := Luna.Tableau.access 300 (q:=2) (by norm_num)
  obtain ⟨t,_,_,ht⟩ := Jams.ball_on (q:=2) (s:=1) (r:=1) le_rfl one_pos le_rfl one_pos
  obtain ⟨s,T,_,_,hs,hfirst,τ,_,get⟩ := Legato.freakOp hG hK hd
    (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => le_rfl) tab ht (fun _ => le_rfl)
  let p := (ThroughLaunch.bountyV s T τ).p
  obtain ⟨n,hn⟩ := arbitrary_first p hG
  refine ⟨p,hfirst.first,(congrArg KernelChoices.penalty hs).trans hpen,n,?_⟩
  intro L hL hodd
  obtain ⟨w,hw⟩ := hn L hL hodd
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
  obtain ⟨D,_⟩ := Bar.exists_above later 2
  let initial : Wait D := ⟨fun _ => 0,fun _ _ => 0,fun _ => by simp,0⟩
  obtain ⟨B,_,obtainFactor⟩ := produce later inc D initial
  suffices existsPaid : ∃ F : PrefixFamily p (w.L p.first), ∀ b i,
      later.betaEntry ((F.levels b).clock.J (i+1)) ≤ H (F.levels b) i by
    obtain ⟨F,paid⟩ := existsPaid
    exact ⟨F,delayed_of_paid (W:=later) hG (fun _ => le_max_right ..) F paid⟩
  refine prefix_family_paid hG B ?_
  intro W high win per a ok divs
  obtain ⟨_,X,hX,_,data,_⟩ := obtainFactor W high win per a ok divs
  obtain ⟨_,_,_,_,_,_,_,roof,_⟩ := data
  obtain ⟨songs⟩ := Roof.Lyrics.licenses roof
  rw [← hX]
  exact ⟨songs.tunes,fun _ _ => songs.supplier hG⟩

/-- Wilson weak flow for the defining SU(n+2) representation. -/
theorem SU.flow (n : ℕ) : SU.HSFlow n := SU.assemble (supplied (SU.simple n))

#print axioms supplied
#print axioms SU.flow

end YM.HS
