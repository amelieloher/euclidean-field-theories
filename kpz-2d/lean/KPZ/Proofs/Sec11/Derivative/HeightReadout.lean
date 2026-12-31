module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Sec11.Kernels.Scale
import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.Derivative.StartMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! # Centering the starting height and reading the smoothed normalizer -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

private theorem side_pos {Cw : ℝ} (S : KernelScale Cw) : 0 < S.side :=
  (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge

private theorem smoothed_add_const {s : ℝ} (hs : 0 < s) {h : Height}
    {C : ℝ} (hC : ∀ z, |h z| ≤ C) (b : ℝ) (x : Plane) :
    smoothedHeight s (h + ContinuousMap.const Plane b : Height) x = smoothedHeight s h x + b := by
  have hp := HeightHeat.average_pos hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) x
  simp only [smoothedHeight, ContinuousMap.add_apply, ContinuousMap.const_apply, Real.exp_add,
    ← mul_assoc, integral_mul_const, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]

private theorem center_eq_add (l : ℝ≥0∞) (h : Height) :
    center l h = h + ContinuousMap.const Plane (-cellMean l h) := by
  ext x
  exact sub_eq_add_neg _ _

/-- Centering subtracts the cell mean from the smoothed height. -/
public theorem smoothedHeight_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) (s : ℝ) (hs : 0 < s) (x : Plane) :
    smoothedHeight s (center l h) x = smoothedHeight s h x - cellMean l h := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  rw [center_eq_add, smoothed_add_const hs hC, sub_eq_add_neg]

/-- The total derivative mass for the centered starting height has the same
deterministic centering as the starting height itself. -/
public theorem ae_centered_initialMass_one {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) {s t : ℝ} (hst : s < t) (y : Plane) :
    ∀ᵐ ω ∂S.P,
      initialMass η S.d S.v S.ξ (Icc s t) s (t + 1) y (fun ω' => center S.side (S.H s ω')) 1 ω =
        ENNReal.ofReal (Real.exp (smoothedHeight 1 (S.H t ω) y - cellMean S.side (S.H s ω))) := by
  have hd := S.window.d_pos
  have hv := S.window.v_pos.le
  have hdl := KernelEstimates.cutoff_le_side S.toKernelScale
  have hbasic := (flowBasic η S.d S.v S.side hd hv hdl S.side_lt S.Ω S.P S.ξ S.white s t hst.le).2.2.1
  have hper := LimitHeights.periodic_ae S s
  have hcenter : ∀ᵐ ω ∂S.P, IsPeriodic S.side (center S.side (S.H s ω)) :=
    hper.mono fun ω hω a ha x => by
      change S.H s ω (x + a) - cellMean S.side (S.H s ω) =
        S.H s ω x - cellMean S.side (S.H s ω)
      rw [hω a ha x]
  have htot := ae_initialMass_one (η := η) hd hv hdl S.side_lt S.white hst one_pos y _ hcenter
  filter_upwards [htot, hbasic, hper, S.stationary.flow s t hst,
    LimitHeights.periodic_ae S t] with ω htot hbasic hper hflow hpert
  rw [htot, center_eq_add, (hbasic (S.H s ω) hper).2.1, ← hflow]
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic (side_pos S.toKernelScale)
    S.side_lt (h := S.H t ω) hpert
  rw [smoothed_add_const one_pos hC, sub_eq_add_neg]

end KPZ.DerivativeProof
