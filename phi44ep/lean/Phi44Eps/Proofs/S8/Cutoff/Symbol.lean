module

public import Phi44Eps.Statements.S8.GaussianCutoff
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The symbol of `A + D_R`

The target is `cutoffSymbol` (`paper/phi44eps.tex`, e.crit.F, line 2484). The kernel `D_R` is the function `cutMultiplier ε R` of `-Δ` by Fubini, its Fourier series converges to this function, and
`s^{α/2} + D̂_R(s) = R^{-α} F(R² s)` is the second formula in (e.crit.Fode) after the substitution `t → R² t`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Cutoff

/-- The Fourier series of a summable kernel `F(-Δ)` with a continuous `F`, in its real form. -/
theorem hasSum_laplaceKernel_mul_cos {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hs : Summable (laplaceKernel F)) (p : Space) :
    HasSum (fun x => laplaceKernel F x * Real.cos (momentumDot p x)) (F (lapSymbol p)) := by
  have h := (Fourier.summable_latticeFourier hs p).hasSum
  have h2 : (∑' x, (laplaceKernel F x : ℂ) * Complex.exp (-(momentumDot p x : ℂ) * Complex.I)) = (F (lapSymbol p) : ℂ) :=
    latticeFourier.2.2.2.1 F hF hs p
  rw [h2] at h
  have h3 := Complex.hasSum_re h
  rw [Complex.ofReal_re] at h3
  refine h3.congr_fun fun x => ?_
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The display (e.crit.F). -/
theorem symbol_eq {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    s ^ (alphaExp ε / 2) + cutMultiplier ε R s = R ^ (-alphaExp ε) * cutoffProfile ε (R ^ 2 * s) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hpow (γ : ℝ) : (R ^ 2) ^ γ = R ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  have h1 : R ^ (-alphaExp ε) * (R ^ 2 * s) ^ (alphaExp ε / 2) = s ^ (alphaExp ε / 2) := by
    rw [Real.mul_rpow hR2.le hs, hpow, ← mul_assoc, ← Real.rpow_add hR]
    rw [show -alphaExp ε + 2 * (alphaExp ε / 2) = 0 by ring, Real.rpow_zero, one_mul]
  have h2 := integral_comp_mul_left_Ioi' (fun t => Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)) 1 hR2
  have h3 : ∫ t in Ioi (1 : ℝ), Real.exp (-(R ^ 2 * t) * s) * (R ^ 2 * t) ^ (-1 - alphaExp ε / 2) =
      (R ^ 2) ^ (-1 - alphaExp ε / 2) * ∫ t in Ioi (1 : ℝ), Real.exp (-t * (R ^ 2 * s)) * t ^ (-1 - alphaExp ε / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.mul_rpow hR2.le (zero_le_one.trans (le_of_lt ht)), show -(R ^ 2 * t) * s = -t * (R ^ 2 * s) by ring]
    ring
  have h4 : R ^ 2 * (R ^ 2) ^ (-1 - alphaExp ε / 2) = R ^ (-alphaExp ε) := by
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  rw [h3, mul_one, smul_eq_mul, ← mul_assoc, h4] at h2
  rw [cutoffProfile_eq hε hε1 (by positivity), mul_add, h1, cutMultiplier, ← h2]
  ring

theorem cutMultiplier_eq {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    cutMultiplier ε R s = R ^ (-alphaExp ε) * cutoffProfile ε (R ^ 2 * s) - s ^ (alphaExp ε / 2) := by
  rw [← symbol_eq hε hε1 hR hs, add_sub_cancel_left]

theorem continuousOn_cutMultiplier {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (cutMultiplier ε R) (Ici 0) := by
  have hβ : 0 ≤ alphaExp ε / 2 := by linarith [(half_alphaExp_bounds hε hε1).1]
  have hc : Continuous fun s => R ^ (-alphaExp ε) * cutoffProfile ε (R ^ 2 * s) - s ^ (alphaExp ε / 2) :=
    (continuous_const.mul ((continuous_cutoffProfile hε hε1).comp (continuous_const.mul continuous_id))).sub (Real.continuous_rpow_const hβ)
  exact hc.continuousOn.congr fun s hs => cutMultiplier_eq hε hε1 hR hs

/-- `D_R` is the function `cutMultiplier ε R` of `-Δ`. -/
theorem cutKernel_eq_laplaceKernel {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R) (x : Site) :
    cutKernel ε R x = laplaceKernel (cutMultiplier ε R) x := by
  obtain ⟨hβ, _⟩ := half_alphaExp_bounds hε hε1
  have hR2 : 0 < R ^ 2 := by positivity
  have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) :=
    isFiniteMeasure_restrict.mpr Fourier.isCompact_brillouinZone.measure_lt_top.ne
  have hω : Measurable lapSymbol := Fourier.continuous_lapSymbol.measurable
  have hx : Measurable fun p : Space => momentumDot p x := (Fourier.continuous_momentumDot x).measurable
  have hj : Integrable (fun z : ℝ × Space => Real.exp (-z.1 * lapSymbol z.2) * Real.cos (momentumDot z.2 x) * z.1 ^ (-1 - alphaExp ε / 2))
      ((volume.restrict (Ioi (R ^ 2))).prod (volume.restrict brillouinZone)) := by
    have hdom := (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by linarith) hR2).mul_prod
      (integrable_const (1 : ℝ) (μ := (volume : Measure Space).restrict brillouinZone))
    have hpos : ∀ᵐ z ∂((volume.restrict (Ioi (R ^ 2))).prod ((volume : Measure Space).restrict brillouinZone)), R ^ 2 < z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (hpos.mono fun z hz => ?_)
    have hz0 : 0 < z.1 := hR2.trans hz
    have hp : 0 ≤ z.1 ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg hz0.le _
    have he : Real.exp (-z.1 * lapSymbol z.2) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hz0.le (Fourier.lapSymbol_nonneg z.2))
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
    exact mul_le_of_le_one_left hp ((mul_le_mul he (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hinner (t : ℝ) : heatKernel t x * t ^ (-1 - alphaExp ε / 2) = (2 * Real.pi)⁻¹ ^ 3 *
      ∫ p in brillouinZone, Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x) * t ^ (-1 - alphaExp ε / 2) := by
    rw [integral_mul_const, heatKernel, laplaceKernel, mul_assoc]
  have htime (p : Space) : ∫ t in Ioi (R ^ 2), Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x) * t ^ (-1 - alphaExp ε / 2) =
      (∫ t in Ioi (R ^ 2), Real.exp (-t * lapSymbol p) * t ^ (-1 - alphaExp ε / 2)) * Real.cos (momentumDot p x) := by
    simp_rw [mul_right_comm _ (Real.cos _)]
    rw [integral_mul_const]
  rw [cutKernel]
  simp_rw [hinner]
  rw [integral_const_mul, integral_integral_swap hj]
  simp_rw [htime]
  rw [laplaceKernel]
  simp_rw [cutMultiplier, mul_assoc (subordConst ε)]
  rw [integral_const_mul]
  ring

theorem summable_cutKernel {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R) : Summable (cutKernel ε R) :=
  (cutKernelMass ε hε (by linarith) R hR).2.1.summable

end Cutoff

open Cutoff

/-- **The symbol of `A + D_R`** (`Phi44Eps.CutoffSymbol.Stmt`, line 2484). -/
theorem cutoffSymbol : Phi44Eps.CutoffSymbol.Stmt := by
  intro ε hε hε1 R hR
  have hs := summable_cutKernel hε hε1 hR
  have hk : cutKernel ε R = laplaceKernel (cutMultiplier ε R) := funext (cutKernel_eq_laplaceKernel hε hε1 hR)
  refine ⟨hs, congrFun hk, fun p => ?_, fun s h => symbol_eq hε hε1 hR h⟩
  rw [hk] at hs ⊢
  exact (hasSum_laplaceKernel_mul_cos (continuousOn_cutMultiplier hε hε1 hR) hs p).tsum_eq

end Phi44Eps.Proofs
