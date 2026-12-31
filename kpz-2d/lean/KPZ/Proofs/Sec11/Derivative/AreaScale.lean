module

public import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sanity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The area prefactor is subexponential in the fluctuation scale -/

open Filter
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- A fixed multiple of the area scale is negligible at the exponential scale. -/
public theorem eventually_area_le_exp {η : Mollifier} {Cw : ℝ} {S : ℕ → KernelScale Cw}
    (hS : IsJointScaling η S) {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, C * (S n).radius η ^ 2 ≤ Real.exp (ε * (S n).size η (S n).T) := by
  by_cases hC : 0 < C
  · have hsmall := (Real.isLittleO_log_id_atTop.const_mul_right (half_pos hε).ne').eventuallyLE
    filter_upwards [eventually_log_time_small hS hG hC (half_pos hε),
      (size_tendsto hS hG).eventually hsmall, hS.1.eventually_gt_atTop 0] with n hn hn' hT
    let A := (S n).size η (S n).T
    let T := (S n).T
    have hA : 0 < A := zero_lt_one.trans_le
      (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp T)
    have hR : (S n).radius η ^ 2 = T * A := Real.sq_sqrt (mul_nonneg hT.le hA.le)
    have hlo : Real.log A ≤ (ε / 2) * A := by
      change ‖Real.log A‖ ≤ ‖(ε / 2) * A‖ at hn'
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (half_pos hε).le hA.le)] at hn'
      exact (le_abs_self _).trans hn'
    rw [hR, ← mul_assoc, ← Real.exp_log (mul_pos (mul_pos hC hT) hA),
      Real.log_mul (mul_pos hC hT).ne' hA.ne', Real.exp_le_exp]
    exact (add_le_add ((le_abs_self _).trans hn) hlo).trans_eq (by ring)
  · exact Filter.Eventually.of_forall fun n =>
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) (sq_nonneg _)).trans (Real.exp_pos _).le

/-- The area scale diverges, so the inverse length tends to zero. -/
public theorem radius_tendsto_atTop {η : Mollifier} {Cw : ℝ} {S : ℕ → KernelScale Cw}
    (hS : IsJointScaling η S) :
    Tendsto (fun n => (S n).radius η) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp hS.1)
  filter_upwards [hS.1.eventually_ge_atTop (0 : ℝ)] with n hn
  change Real.sqrt (S n).T ≤ Real.sqrt ((S n).T * (S n).size η (S n).T)
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hn
    (one_le_twoEndedGrowthSize η (S n).v (S n).Pp (S n).d (S n).ξp (S n).T))

/-- The tails supplied by stationary removal vanish at exponential thresholds. -/
public theorem ennreal_exp_neg_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => ENNReal.ofReal (Real.exp (-(ε * a n)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.exp (-(ε * a n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (ha.const_mul_atTop hε)
  have he : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  exact he.comp ht

end KPZ.DerivativeProof
