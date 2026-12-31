module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1112.Free.Symbol
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The kernels of the equation of the observation

Paper `paper/phi44eps.tex`, lines 3912–3929. The rate `α d_u / u` is integrable on `(r,∞)`, and `D_r - D_R = ∫_r^R α d_u K_u du/u` (from line 201). The entries of `D_R` tend to zero as
`R → ∞`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.ObsInnovation

variable {ε r R u : ℝ}

/-- The rate `α d_u / u`. -/
@[expose] noncomputable def rate (ε u : ℝ) : ℝ := alphaExp ε * cutMass ε u / u

theorem rate_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hu : 0 < u) : 0 ≤ rate ε u :=
  div_nonneg (mul_nonneg (by unfold alphaExp; linarith [hε.1]) (FreeField.cutMass_pos (by linarith [hε.2]) hu).le) hu.le

theorem continuousOn_rate (ε : ℝ) : ContinuousOn (rate ε) (Ioi 0) := by
  unfold rate cutMass
  exact (continuousOn_const.mul ((continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt hu)).div_const _)).div continuousOn_id fun u hu => ne_of_gt hu

theorem integrableOn_rate (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) : IntegrableOn (rate ε) (Ioi r) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-alphaExp ε - 1)) (Ioi r) := integrableOn_Ioi_rpow_of_lt (by unfold alphaExp; linarith [hε.1]) hr
  refine IntegrableOn.congr_fun (Integrable.const_mul h1 (alphaExp ε / Real.Gamma (1 - alphaExp ε / 2))) (fun u hu => ?_) measurableSet_Ioi
  have hu0 : 0 < u := hr.trans hu
  simp only [rate, cutMass]
  rw [Real.rpow_sub_one hu0.ne']
  ring

/-- `∫_r^∞ α d_u du/u = d_r` (line 3924). -/
theorem lintegral_rate (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) : ∫⁻ u in Ioi r, ‖rate ε u‖ₑ = ENNReal.ofReal (cutMass ε r) := by
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have h1 : ∫⁻ u in Ioi r, ‖rate ε u‖ₑ = ∫⁻ u in Ioi r, ENNReal.ofReal (rate ε u) :=
    setLIntegral_congr_fun measurableSet_Ioi fun u hu => Real.enorm_of_nonneg (rate_nonneg hε (hr.trans hu))
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rate hε hr) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u hu => rate_nonneg hε (hr.trans hu)))]
  congr 1
  have h2 : ∫ u in Ioi r, rate ε u = ∫ u in Ioi r, alphaExp ε / Real.Gamma (1 - alphaExp ε / 2) * u ^ (-alphaExp ε - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [rate, cutMass]
    rw [Real.rpow_sub_one (hr.trans hu).ne']
    ring
  rw [h2, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr, cutMass, sub_add_cancel]
  field_simp

theorem smoothingKernel_nonneg (u : ℝ) (x : Site) : 0 ≤ smoothingKernel u x := Kernels.heatKernel_nonneg (sq_nonneg u) x

theorem hasSum_smoothingKernel (u : ℝ) (x : Site) : HasSum (fun y => smoothingKernel u (x - y)) 1 :=
  (Equiv.subLeft x).hasSum_iff.2 (Kernels.hasSum_heatKernel (sq_nonneg u))

theorem continuous_smoothingKernel (x : Site) : Continuous fun u => smoothingKernel u x := (Kernels.continuous_heatKernel x).comp (continuous_pow 2)

theorem hasDerivAt_cutKernel (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hu : 0 < u) (x : Site) : HasDerivAt (fun r => cutKernel ε r x) (-(rate ε u * smoothingKernel u x)) u := by
  refine ((cutKernelMass ε hε.1 (by linarith [hε.2]) u hu).2.2 x).congr_deriv ?_
  unfold rate
  ring

theorem continuousOn_cutKernel (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (x : Site) : ContinuousOn (fun r => cutKernel ε r x) (Ioi 0) :=
  fun _ hu => (hasDerivAt_cutKernel hε hu x).continuousAt.continuousWithinAt

/-- The covariance `α d_u K_u / u` of the noise per unit of length. -/
theorem continuousOn_density (ε : ℝ) (x : Site) : ContinuousOn (fun u => rate ε u * smoothingKernel u x) (Ioi 0) :=
  (continuousOn_rate ε).mul (continuous_smoothingKernel x).continuousOn

theorem intervalIntegrable_density (hr : 0 < r) (hrR : r ≤ R) (x : Site) : IntervalIntegrable (fun u => rate ε u * smoothingKernel u x) volume r R := by
  refine ((continuousOn_density ε x).mono ?_).intervalIntegrable
  rw [uIcc_of_le hrR]
  exact fun u hu => hr.trans_le hu.1

/-- `D_r - D_R = ∫_r^R α d_u K_u du/u`. -/
theorem integral_density (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) (hrR : r ≤ R) (x : Site) :
    ∫ u in r..R, rate ε u * smoothingKernel u x = cutKernel ε r x - cutKernel ε R x := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := R) (f := fun r => cutKernel ε r x) (f' := fun u => -(rate ε u * smoothingKernel u x))
    (fun u hu => by
      rw [uIcc_of_le hrR] at hu
      exact hasDerivAt_cutKernel hε (hr.trans_le hu.1) x) (intervalIntegrable_density hr hrR x).neg
  rw [intervalIntegral.integral_neg] at h1
  linarith

theorem hasSum_cutKernel (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) (x : Site) : HasSum (fun y => cutKernel ε r (x - y)) (cutMass ε r) :=
  (Equiv.subLeft x).hasSum_iff.2 (cutKernelMass ε hε.1 (by linarith [hε.2]) r hr).2.1

theorem tendsto_cutMass (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : Tendsto (cutMass ε) atTop (𝓝 0) := FreeField.tendsto_cutMass_atTop hε.1

/-- The entries of `D_R` tend to zero. -/
theorem tendsto_cutKernel (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (h0 : ∀ R x, 0 < R → 0 ≤ cutKernel ε R x) (x : Site) : Tendsto (fun R => cutKernel ε R x) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun R hR => h0 R x hR) ((eventually_gt_atTop 0).mono fun R hR => ?_) (FreeField.tendsto_cutMass_atTop hε.1)
  exact le_hasSum (cutKernelMass ε hε.1 (by linarith [hε.2]) R hR).2.1 x fun y _ => h0 R y hR

end Phi44Eps.Proofs.ObsInnovation
