module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sanity

/-! Positivity of the autocorrelation and its circular average. -/

open MeasureTheory

namespace KPZ

/-- The circular average of the rescaled autocorrelation is nonnegative. -/
public theorem circleProfile_nonneg (η : Mollifier) (x : Plane) : 0 ≤ circleProfile η x := by
  unfold circleProfile
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity)
    (fun _ _ => resolvent_rescale_autocorr_nonneg η _))

public theorem autocorr_zero_pos (η : Mollifier) : 0 < η.autocorr 0 := by
  have hs : HasCompactSupport (fun x : Plane => η x * η x) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 (1 / 8)) Metric.isClosed_closedBall
      fun x hx => by
        have h : η x = 0 := Function.notMem_support.mp fun h => hx (η.support_subset h)
        rw [h, zero_mul]
  have hc : Continuous (fun x : Plane => η x * η x) :=
    η.contDiff.continuous.mul η.contDiff.continuous
  have he : η.autocorr 0 = ∫ x, η x * η x := by
    simp only [Mollifier.autocorr, MeasureTheory.convolution, zero_sub, neg_neg,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [he, integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (η.nonneg x) (η.nonneg x))
    (hc.integrable_of_hasCompactSupport hs)]
  have h := (integral_pos_iff_support_of_nonneg η.nonneg η.integrable).1
    (η.integral_eq_one.symm ▸ zero_lt_one)
  convert h using 2
  ext x
  simp only [Function.mem_support, mul_self_ne_zero]

end KPZ
