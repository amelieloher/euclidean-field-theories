module

public import SigmaModel.Proofs.Step.MaskChangeDisk.EnergyTests
public import SigmaModel.Proofs.Step.DiskSums.RawTests

/-! Assembling the tests for RestoredMaskChangeDiskSums, L7005–L7033. -/

public section

namespace SigmaModel.MaskChangeDisk

open Classical

private theorem shift_bound {n : ℕ} {X₀ : StepData} {D : BulkPart ℂ n}
    {e v : Amb n} (h : IsFrame e v)
    (hg : ‖(X₀.restoration D h).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4) :
    ‖(X₀.restoration D h).shift‖ ≤ X₀.b / 4 := by
  change ‖(X₀.b : ℂ) + (X₀.restoration D h).shift - (X₀.b : ℂ)‖ ≤ X₀.b / 4 at hg
  simpa only [add_sub_cancel_left] using hg

theorem make_tests {n : ℕ} {Cl : StepClass} {X₀ : StepData}
    (hCl : Cl.IsValid) (hSmooth : RawSmoothAt n X₀)
    (hEnergy : EnergySlopesAt n X₀) (hGeom : GeometryAt Cl X₀)
    {D : ℂ → BulkPart ℂ n} {r : ℕ} {δ κ : ℝ} {U : Set ℂ}
    (hopen : IsOpen U) (hadm : ∀ z ∈ U, X₀.Admits r δ κ (D z) true)
    (hJ : DiskSmoothJets Periods.plane X₀.u' r U (fun z => (X₀.onPlane (D z)).smoothOut))
    {e v : Amb n} (h : IsFrame e v) (a : ℂ) (ha : a ∈ U)
    (hguard : ∀ z ∈ U, (X₀.restoration (D z) h).RawTestsSummable ∧
      ‖(X₀.restoration (D z) h).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4) :
    Tests X₀ D h U := by
  have hr : 2 ≤ r := by rcases (hadm a ha).order with hr | hr <;> omega
  have hraw (z : ℂ) (hz : z ∈ U) :
      (X₀.onPlane (D z)).smoothOut.IsRegular Periods.plane r X₀.M' X₀.u' 0
        (X₀.eps ^ (1 / 4 : ℝ)) := hSmooth (D z) r δ κ (hadm z hz)
  refine ⟨fun Y P E => (DiskSums.raw_test_holo h hr hGeom.1 hJ hraw Y (P, E)).1,
    (fun Y P E μ => (DiskSums.raw_test_holo h hr hGeom.1 hJ hraw Y (P, E)).2 μ), ?_,

    (fun z hz => shift_bound (X₀ := X₀) (D := D z) h (hguard z hz).2),
    energy_slopes_fixed hEnergy (D 0) h,
    energy_changes_fixed hCl hGeom (D 0) h⟩
  intro a' ha'
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp hopen a' ha'
  have hC : Metric.closedBall a' (d / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  obtain ⟨hv, hs⟩ := DiskSums.raw_test_majorants h hr hGeom.1 hJ hraw
    (by linarith : 0 < d / 2) hC
  exact ⟨d / 2 / 2, by positivity,
    (Metric.ball_subset_ball (by linarith : d / 2 / 2 ≤ d / 2)).trans
      (Metric.ball_subset_closedBall.trans hC), hv, hs⟩

end SigmaModel.MaskChangeDisk


