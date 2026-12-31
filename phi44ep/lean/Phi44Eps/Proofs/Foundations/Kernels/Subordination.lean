module

public import Phi44Eps.Statements.Foundations.P1a.Kernels
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Subordination

The target is `kineticSubordination` (`paper/phi44eps.tex`, e.subordination, line 173): the formula for one number, `s^β = β/Γ(1-β) ∫₀^∞ (1 - e^{-ts}) t^{-1-β} dt` with
`β = α/2`, and Fubini over the Brillouin zone, where the symbol of `-Δ` is at most `12`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Kernels

private theorem lapSymbol_le (p : Space) : lapSymbol p ≤ 12 := by
  unfold lapSymbol
  rw [Fin.sum_univ_three]
  linarith [Real.neg_one_le_cos (p 0), Real.neg_one_le_cos (p 1), Real.neg_one_le_cos (p 2)]

/-- `δ₀(x) - p_t(x)` as an integral over the Brillouin zone. -/
private theorem delta_sub_heatKernel (t : ℝ) (x : Site) : (if x = 0 then 1 else 0) - heatKernel t x =
    (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, (1 - Real.exp (-t * lapSymbol p)) * Real.cos (momentumDot p x) := by
  have hint (r : ℝ) : IntegrableOn (fun p => Real.exp (-r * lapSymbol p) * Real.cos (momentumDot p x)) brillouinZone :=
    ((Real.continuous_exp.comp (continuous_const.mul Fourier.continuous_lapSymbol)).mul
      (Real.continuous_cos.comp (Fourier.continuous_momentumDot x))).continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone
  rw [← heatKernel_zero x, heatKernel, heatKernel, laplaceKernel, laplaceKernel, ← mul_sub, ← integral_sub (hint 0) (hint t)]
  congr 2
  funext p
  rw [neg_zero, zero_mul, Real.exp_zero, sub_mul]

/-- The integrand of the subordination formula is integrable on `(0,∞) × [-π,π]³`. -/
private theorem integrable_joint {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (x : Site) :
    Integrable (fun z : ℝ × Space => (1 - Real.exp (-z.1 * lapSymbol z.2)) * Real.cos (momentumDot z.2 x) * z.1 ^ (-1 - β))
      ((volume.restrict (Ioi 0)).prod (volume.restrict brillouinZone)) := by
  have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) :=
    isFiniteMeasure_restrict.mpr Fourier.isCompact_brillouinZone.measure_lt_top.ne
  have hdom := (integrableOn_min_mul_rpow hβ hβ1 (M := 12) (by norm_num)).mul_prod
    (integrable_const (1 : ℝ) (μ := (volume : Measure Space).restrict brillouinZone))
  have hω : Measurable lapSymbol := Fourier.continuous_lapSymbol.measurable
  have hx : Measurable fun p : Space => momentumDot p x := (Fourier.continuous_momentumDot x).measurable
  have hpos : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod ((volume : Measure Space).restrict brillouinZone)), 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (hpos.mono fun z hz => ?_)
  have hp : 0 ≤ z.1 ^ (-1 - β) := by positivity
  have h0 := one_sub_exp_nonneg (Fourier.lapSymbol_nonneg z.2) hz.le
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg h0, mul_one]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)).trans (one_sub_exp_le_min (lapSymbol_le z.2) hz.le)) hp

end Kernels

open Kernels

/-- **Subordination** (`Phi44Eps.KineticSubordination.Stmt`, line 173). -/
theorem kineticSubordination : Phi44Eps.KineticSubordination.Stmt := by
  intro ε hε hε1 x
  set β := alphaExp ε / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef, alphaExp]; linarith
  have hβ1 : β < 1 := by rw [hβdef, alphaExp]; linarith
  have hG : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hj := integrable_joint hβ hβ1 x
  have hinner (t : ℝ) : ((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - β) = (2 * Real.pi)⁻¹ ^ 3 *
      ∫ p in brillouinZone, (1 - Real.exp (-t * lapSymbol p)) * Real.cos (momentumDot p x) * t ^ (-1 - β) := by
    rw [delta_sub_heatKernel, integral_mul_const, mul_assoc]
  have htime (p : Space) : ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * lapSymbol p)) * Real.cos (momentumDot p x) * t ^ (-1 - β) =
      Real.Gamma (1 - β) / β * (lapSymbol p ^ β * Real.cos (momentumDot p x)) := by
    simp_rw [mul_right_comm _ (Real.cos _)]
    rw [integral_mul_const, integral_one_sub_exp hβ hβ1 (Fourier.lapSymbol_nonneg p), mul_assoc]
  simp_rw [hinner]
  refine ⟨hj.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap hj]
  simp_rw [htime]
  rw [integral_const_mul, kineticKernel, laplaceKernel, subordConst, ← hβdef]
  field_simp

end Phi44Eps.Proofs
