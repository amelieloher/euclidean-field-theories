module

public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Statements.S8.GaussianComparison
public import Phi44Eps.Proofs.S8.Coefficient.Radial
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Coupling.Identity
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.Cutoff.Kernel
import Phi44Eps.Proofs.S8.Cutoff.Neumann
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Phi44Eps.Proofs.S8.Profile.Weights

/-!
# The coefficient of the flow as a value of a convolution

Paper `paper/phi44eps.tex`, lines 2582–2591. By (e.flow.beta) `β_R = 18 α R^{-ε} d_R (K_R G_R³)(0) = 18 α F(0)^{-2} R³ (K_R (d_R G_R)³)(0)`, since `R^{-ε} d_R^{-2} = F(0)^{-2} R³`.
For the Gaussian field the last factor is `(2π)⁻³ ∫ e^{-R²ω₂(p)} (F(0)/F(R²ω₂(p)))³ dp`, by (e.crit.F).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.Coefficient

private theorem siteConvPow_three (f : Site → ℝ) : siteConvPow f 3 = siteConv (siteConv f f) f := by
  rw [siteConvPow, siteConvPow, siteConvPow_one]

theorem summable_siteConvPow_three {f : Site → ℝ} (hf : Summable f) : Summable (siteConvPow f 3) := by
  rw [siteConvPow_three]
  exact Comparison.summable_siteConv (Comparison.summable_siteConv hf hf) hf

/-- (e.flow.beta) in the form of line 2585. -/
theorem runningBeta_eq {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    runningBeta ε g lam R = 18 * alphaExp ε * (cutoffProfile ε 0 ^ 2)⁻¹ * R ^ 3 *
      siteConv (smoothingKernel R) (siteConvPow (fun y => cutMass ε R * twoPoint (cutLaw ε g lam R 0) y) 3) 0 := by
  obtain ⟨hs, -, hb, -⟩ := couplingEquationIdentity ε g lam R hp hR hχ
  have hF := (Cutoff.cutoffProfile_zero_pos hp.1 (hp.2.1.trans (by norm_num))).ne'
  have hc := hs.chi_pos.ne'
  set u := profileWeight ε g lam R with hu
  set y := runningMass ε g lam R with hy
  have eG : (fun z => cutMass ε R * twoPoint (cutLaw ε g lam R 0) z) = fun z => y * u z := by
    funext z
    rw [hy, hu, runningMass, profileWeight]
    field_simp
  have e3 : siteConvPow (fun z => y * u z) 3 = fun z => y ^ 3 * siteConv (siteConv u u) u z := by
    rw [siteConvPow_three]
    simp only [Comparison.siteConv_const_mul_left, Comparison.siteConv_const_mul_right]
    funext z
    ring
  have e0 : siteConv (smoothingKernel R) (siteConv (siteConv u u) u) 0 = ∑' x, smoothingKernel R x * siteConv (siteConv u u) u x := by
    rw [siteConv, ← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [Equiv.neg_apply, FlowRunning.smoothingKernel_neg, zero_sub, neg_neg]
  have ey : y = cutoffProfile ε 0 * scaledChi ε g lam R := by
    rw [hy, runningMass_eq_mul_scaledChi, cutMass_eq_mul_cutoffProfile, Real.one_rpow, one_mul]
  have et : ∑' x, R ^ 3 * smoothingKernel R x * siteConv (siteConv u u) u x = R ^ 3 * ∑' x, smoothingKernel R x * siteConv (siteConv u u) u x := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x => mul_assoc _ _ _
  rw [hb, eG, e3, Comparison.siteConv_const_mul_right]
  dsimp only
  rw [e0, et, ey]
  field_simp

/-! ### The Gaussian field -/

private theorem siteConv_laplaceKernel {F H : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (sF : Summable (laplaceKernel F)) (hH : ContinuousOn H (Ici 0)) :
    siteConv (laplaceKernel H) (laplaceKernel F) = laplaceKernel fun s => F s * H s := by
  funext x
  rw [← (Cutoff.hasSum_laplaceKernel_mul hF sF (Cutoff.integrableOn_comp_lapSymbol hH) x).tsum_eq, siteConv]
  exact tsum_congr fun y => mul_comm _ _

/-- The Gaussian value (line 2588). -/
theorem gaussian_value {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R) :
    siteConv (smoothingKernel R) (siteConvPow (fun y => cutMass ε R * gaussianCutKernel ε R y) 3) 0 =
      (2 * Real.pi)⁻¹ ^ 3 * (cutoffProfile ε 0 ^ 3 * ∫ p in brillouinZone, radialShape ε (R ^ 2 * lapSymbol p)) := by
  set Q : ℝ → ℝ := fun s => cutMass ε R * (Cutoff.cutSymbol ε R s)⁻¹ with hQ
  have cQ : ContinuousOn Q (Ici 0) := continuousOn_const.mul (Cutoff.continuousOn_inv_cutSymbol hε hε1 hR)
  have eQ : (fun y => cutMass ε R * gaussianCutKernel ε R y) = laplaceKernel Q := by
    funext y
    rw [Cutoff.gaussianCutKernel_eq, laplaceKernel, laplaceKernel, mul_left_comm, ← integral_const_mul]
    simp only [hQ, mul_assoc]
  have sQ : Summable (laplaceKernel Q) := eQ ▸ (Cutoff.summable_gaussianCutKernel hε hε1 hR).mul_left _
  have e2 : siteConv (laplaceKernel Q) (laplaceKernel Q) = laplaceKernel fun s => Q s * Q s := siteConv_laplaceKernel cQ sQ cQ
  have e3 : siteConvPow (laplaceKernel Q) 3 = laplaceKernel fun s => Q s * (Q s * Q s) := by
    rw [siteConvPow_three, e2]
    exact siteConv_laplaceKernel cQ sQ (cQ.mul cQ)
  have s3 : Summable (laplaceKernel fun s => Q s * (Q s * Q s)) := e3 ▸ summable_siteConvPow_three sQ
  have eK : smoothingKernel R = laplaceKernel fun s => Real.exp (-R ^ 2 * s) := rfl
  rw [eQ, e3, eK, siteConv_laplaceKernel (F := fun s => Q s * (Q s * Q s)) (cQ.mul (cQ.mul cQ)) s3 (by fun_prop), laplaceKernel, ← integral_const_mul (cutoffProfile ε 0 ^ 3)]
  congr 1
  refine setIntegral_congr_fun Fourier.measurableSet_brillouinZone fun p _ => ?_
  have hs := Fourier.lapSymbol_nonneg p
  have hr : (0 : ℝ) < R ^ (-alphaExp ε) := Real.rpow_pos_of_pos hR _
  have hF := profile_pos hε hε1 (mul_nonneg (sq_nonneg R) hs)
  have hq : Q (lapSymbol p) = cutoffProfile ε 0 * (cutoffProfile ε (R ^ 2 * lapSymbol p))⁻¹ := by
    rw [hQ]
    dsimp only
    rw [Cutoff.cutSymbol, Cutoff.symbol_eq hε hε1 hR hs, cutMass_eq_mul_cutoffProfile]
    field_simp
  rw [hq, Fourier.momentumDot_zero_right, Real.cos_zero, radialShape, neg_mul]
  field_simp

end Phi44Eps.Proofs.Coefficient
