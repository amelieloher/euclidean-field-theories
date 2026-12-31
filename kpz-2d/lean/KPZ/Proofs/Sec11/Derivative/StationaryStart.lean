module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
public import KPZ.Statements.Sec11.Limit
public import KPZ.Proofs.Foundations.Flow.Future.Shift
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.StationaryShift.Geometry

/-! # The starting shape and the future noise in coordinates relative to the start

The centered shape at any deterministic start time has the stationary law and is
independent of the future.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

variable {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw)

/-- The shifted noise remains regular white noise. -/
public theorem shifted_start_white (s : ℝ) :
    IsRegularWhiteNoise S.side (Future.shiftNoiseToZero S.ξ s) S.P :=
  StationaryShift.shifted_regular (LimitHeights.side_pos S) S.white (-s) 0

/-- The centered start has the required periodicity and zero cell mean. -/
public theorem centered_start_support (s : ℝ) :
    ∀ᵐ ω ∂S.P, IsPeriodic S.side (center S.side (S.H s ω)) ∧
      cellMean S.side (center S.side (S.H s ω)) = 0 :=
  StationaryProof.start_support (LimitHeights.side_pos S) S.side_lt S.stationaryMeasure
    (LimitHeights.centered_measurable S s) (S.heightLaw s)

/-- The centered start is independent of the noise after time zero in shifted coordinates. -/
public theorem centered_start_indep (s : ℝ) :
    Indep (MeasurableSpace.comap (fun ω => center S.side (S.H s ω)) inferInstance)
      (noiseSigma (Future.shiftNoiseToZero S.ξ s) (Ici 0 ×ˢ univ)) S.P :=
  indep_of_indep_of_le_right (Pullback.past_indep S.white (S.stationary.past s))
    ((Future.shift_white_and_sigma (LimitHeights.side_pos S) S.white.toIsWhiteNoise s).2)

/-- Starting the removal from the centered height supplies the required stationary law. -/
public theorem centered_start_center_law (s : ℝ) :
    S.P.map (fun ω => center S.side (center S.side (S.H s ω))) = S.μ := by
  rw [← S.heightLaw s]
  apply Measure.map_congr
  filter_upwards [centered_start_support S s] with ω hω
  ext x
  change center S.side (S.H s ω) x - cellMean S.side (center S.side (S.H s ω)) =
    center S.side (S.H s ω) x
  rw [hω.2, sub_zero]

end KPZ.DerivativeProof
