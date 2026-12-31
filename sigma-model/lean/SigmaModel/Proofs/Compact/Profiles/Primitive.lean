module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth primitives on open intervals, for the profiles in P2:L895, L1101. -/

public section

open MeasureTheory Set

namespace SigmaModel.CompactProfiles

theorem primitive_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ}
    (ho : IsOpen s) (hc : s.OrdConnected) (hf : ContinuousOn f s)
    {a x : ℝ} (ha : a ∈ s) (hx : x ∈ s) :
    HasDerivAt (fun u => ∫ v in a..u, f v) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hc.uIcc_subset ha hx)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter ho _ hx)
    (hf.continuousAt (ho.mem_nhds hx))

theorem primitive_smoothOn {f : ℝ → ℝ} {s : Set ℝ}
    (ho : IsOpen s) (hc : s.OrdConnected) (hf : ContDiffOn ℝ (↑(⊤ : ENat)) f s)
    {a : ℝ} (ha : a ∈ s) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (fun u => ∫ v in a..u, f v) s := by
  have hd := fun x hx => primitive_hasDerivAt ho hc hf.continuousOn ha (x := x) hx
  apply (contDiffOn_infty_iff_derivWithin ho.uniqueDiffOn).mpr
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, hf.congr ?_⟩
  intro x hx
  rw [derivWithin_of_isOpen ho hx, (hd x hx).deriv]

end SigmaModel.CompactProfiles

