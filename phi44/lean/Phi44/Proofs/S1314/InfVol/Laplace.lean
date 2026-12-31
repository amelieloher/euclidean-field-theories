module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace transforms of bounded kernel sums

The convergence and differentiation in Lemma 13.7, paper lines 4687–4691,
use the mass bound on the Fourier sum and its first time moment.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44.Proofs.InfVol

/-- Lebesgue measure on positive times. -/
abbrev timeMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- The Laplace transform, using the parameter s of paper line 4685. -/
def laplace (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t, (Real.exp (-s * t) : ℂ) * f t ∂timeMeasure

/-- The derivative of the Laplace transform in s. -/
def laplaceDerivative (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t, ((-t * Real.exp (-s * t) : ℝ) : ℂ) * f t ∂timeMeasure

private theorem integrable_time_exp (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t => t ^ n * Real.exp (-s * t)) timeMeasure := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hs
  simpa only [timeMeasure, IntegrableOn, Real.rpow_natCast, Real.rpow_one, pow_one, neg_mul] using h

private theorem exp_integrand_bound {f : ℝ → ℂ}
    (hf : ∀ᵐ t ∂timeMeasure, ‖f t‖ ≤ 1) {s a : ℝ} (ha : a ≤ s) (n : ℕ) :
    ∀ᵐ t ∂timeMeasure,
      ‖((t ^ n * Real.exp (-s * t) : ℝ) : ℂ) * f t‖ ≤ t ^ n * Real.exp (-a * t) := by
  filter_upwards [hf, ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht ht0
  have hpos : 0 ≤ t := (show 0 < t from ht0).le
  have he : Real.exp (-s * t) ≤ Real.exp (-a * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hpos)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ t ^ n * Real.exp (-s * t) * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he (pow_nonneg hpos n)

/-- Differentiate the transform at any positive Laplace parameter. -/
theorem hasDerivAt_laplace {f : ℝ → ℂ} (hm : AEStronglyMeasurable f timeMeasure)
    (hb : ∀ᵐ t ∂timeMeasure, ‖f t‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (laplace f) (laplaceDerivative f s) s := by
  let F (a t : ℝ) := (Real.exp (-a * t) : ℂ) * f t
  let G (a t : ℝ) := ((-t * Real.exp (-a * t) : ℝ) : ℂ) * f t
  have hF a : AEStronglyMeasurable (F a) timeMeasure :=
    (show Continuous (fun t : ℝ => (Real.exp (-a * t) : ℂ)) by fun_prop).aestronglyMeasurable.mul hm
  have hG a : AEStronglyMeasurable (G a) timeMeasure :=
    (show Continuous (fun t : ℝ => ((-t * Real.exp (-a * t) : ℝ) : ℂ)) by fun_prop).aestronglyMeasurable.mul hm
  have hI : Integrable (F s) timeMeasure :=
    (integrable_time_exp 0 hs).mono' (hF s) (by
      simpa only [F, pow_zero, one_mul] using exp_integrand_bound hb le_rfl 0 (s := s))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioi (s / 2)) (F := F) (F' := G) (bound := fun t => t ^ 1 * Real.exp (-(s / 2) * t))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall hF) hI (hG s) ?_
    (integrable_time_exp 1 (by positivity)) ?_).2
  · filter_upwards [hb, ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht ht0
    intro a ha
    have hpos : 0 ≤ t := (show 0 < t from ht0).le
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (show s / 2 ≤ a from ha.le)) hpos)
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hpos,
      abs_of_pos (Real.exp_pos _), pow_one]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans
      (by simpa using mul_le_mul_of_nonneg_left hexp hpos)
  · refine Eventually.of_forall fun t a _ => ?_
    have h := ((hasDerivAt_id a).neg.mul_const t).exp.ofReal_comp.mul_const (f t)
    simpa only [F, G, Pi.neg_apply, id_eq, neg_mul, one_mul, mul_comm (Real.exp _)] using h

/-- Dominated convergence for the Laplace integral and its first time moment. -/
theorem tendsto_laplace_moment {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ → ℂ} {F : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (f i) timeMeasure)
    (hb : ∀ᶠ i in l, ∀ᵐ t ∂timeMeasure, ‖f i t‖ ≤ 1)
    (hl : ∀ᵐ t ∂timeMeasure, Tendsto (fun i => f i t) l (𝓝 (F t))) (n : ℕ) :
    Tendsto (fun i => ∫ t, ((t ^ n * Real.exp (-s * t) : ℝ) : ℂ) * f i t ∂timeMeasure) l
      (𝓝 (∫ t, ((t ^ n * Real.exp (-s * t) : ℝ) : ℂ) * F t ∂timeMeasure)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => t ^ n * Real.exp (-s * t))
  · exact hm.mono fun i hi =>
      (show Continuous (fun t : ℝ => ((t ^ n * Real.exp (-s * t) : ℝ) : ℂ)) by fun_prop).aestronglyMeasurable.mul hi
  · exact hb.mono fun _ hi => exp_integrand_bound hi le_rfl n
  · exact integrable_time_exp n hs
  · exact hl.mono fun t ht => ht.const_mul _

end Phi44.Proofs.InfVol
