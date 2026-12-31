module

public import SigmaModel.Statements.JoinCont.PathAssembly
public import SigmaModel.Proofs.JoinCont.DeleteOne.EnergyIsometry

/-!
# Replacing a flat continuum patch for DelSampleJoin

When the profile support has a buffer inside a constant disk, its energy adds
to that of the unchanged field, P2:L4509–4511.
-/

public section

namespace SigmaModel.DelSampleJoin

open Set MeasureTheory JoinContDeleteOne
open scoped Topology

/-- Add the difference between a supported profile and its exterior value. -/
@[expose] def flatPatch (v w : JoinContField) (b : Amb 3) : JoinContField :=
  fun x => v x + (w x - b)

theorem flatPatch_eqOn_inside {v w : JoinContField} {b : Amb 3} {S : Set E2}
    (hflat : EqOn v (fun _ => b) S) : EqOn (flatPatch v w b) w S := by
  intro x hx
  simp [flatPatch, hflat hx]

theorem flatPatch_eqOn_outside {v w : JoinContField} {b : Amb 3} {S : Set E2}
    (hprofile : EqOn w (fun _ => b) S) : EqOn (flatPatch v w b) v S := by
  intro x hx
  simp [flatPatch, hprofile hx]

theorem flatPatch_regular {R r ρ : ℝ} {z : E2} {v w : JoinContField} {b : Amb 3}
    (hr : r < ρ) (hv : JoinContRegular R v)
    (hw : JoinContRegular R w) (hflat : EqOn v (fun _ => b) (Metric.ball z ρ))
    (hprofile : EqOn w (fun _ => b) (Metric.closedBall z r)ᶜ) :
    JoinContRegular R (flatPatch v w b) := by
  refine ⟨hv.1.add (hw.1.sub contDiffOn_const), fun x hx => ?_⟩
  by_cases hxb : x ∈ Metric.ball z ρ
  · rw [flatPatch_eqOn_inside hflat hxb]
    exact hw.2 x hx
  · have hxo : x ∈ (Metric.closedBall z r)ᶜ :=
      fun hm => hxb (Metric.closedBall_subset_ball hr hm)
    rw [flatPatch_eqOn_outside hprofile hxo]
    exact hv.2 x hx

theorem flatPatch_energy {R r ρ a : ℝ} {z : E2} {v w : JoinContField} {b : Amb 3}
    (hr : r < ρ) (ha : a < R + 2) (hv : JoinContRegular R v)
    (hw : JoinContRegular R w) (hflat : EqOn v (fun _ => b) (Metric.ball z ρ))
    (hprofile : EqOn w (fun _ => b) (Metric.closedBall z r)ᶜ) :
    joinContEnergy (flatPatch v w b) (joinContDisk a) =
      joinContEnergy v (joinContDisk a) + joinContEnergy w (joinContDisk a) := by
  have he (x : E2) : insertionEnergyDensity (flatPatch v w b) x =
      insertionEnergyDensity v x + insertionEnergyDensity w x := by
    by_cases hx : x ∈ Metric.ball z ρ
    · have hnh := Metric.isOpen_ball.mem_nhds hx
      rw [joinCont_density_congr Metric.isOpen_ball (flatPatch_eqOn_inside hflat) hx,
        insertionEnergyDensity_eq_zero_of_eventuallyEq_const (hflat.eventuallyEq_of_mem hnh),
        zero_add]
    · have hx' : x ∈ (Metric.closedBall z r)ᶜ :=
        fun hm => hx (Metric.closedBall_subset_ball hr hm)
      have hopen : IsOpen (Metric.closedBall z r)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      rw [joinCont_density_congr hopen (flatPatch_eqOn_outside hprofile) hx',
        insertionEnergyDensity_eq_zero_of_eventuallyEq_const
          (hprofile.eventuallyEq_of_mem (hopen.mem_nhds hx')), add_zero]
  unfold joinContEnergy
  simp_rw [he]
  exact integral_add (joinCont_density_int ha hv Subset.rfl) (joinCont_density_int ha hw Subset.rfl)

end SigmaModel.DelSampleJoin

