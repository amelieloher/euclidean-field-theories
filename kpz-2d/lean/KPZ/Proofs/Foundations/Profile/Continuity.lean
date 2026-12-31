module

import KPZ.Proofs.DiskProblem.Potential
import KPZ.Proofs.Sec08.MomentKernels.Potential
public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Continuity of the path profile

The covariance formula turns convergence into a time integral. The diagonal covariance
bounds the integrand even when the periodized translates overlap.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.Profile

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}

private theorem potential_bounds (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (x : Plane) :
    0 ≤ periodize l (pairPotential η d v) x ∧
      periodize l (pairPotential η d v) x ≤ periodize l (pairPotential η d v) 0 := by
  let f := periodize l (rescale d η)
  have hn (z : Plane) : 0 ≤ f z :=
    tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (η.nonneg _)
  have hh (a b : Plane) : IntegrableOn (fun y => f (a - y) * f (b - y)) (cell l) :=
    integrableOn_cell_prod hl (contDiff_rescale η d) (fun _ => rescale_vanishes η hd) a b
  have hx0 := integral_cell_rescale η hd hl v x 0
  rw [sub_zero] at hx0
  have hxx := integral_cell_rescale η hd hl v x x
  rw [sub_self] at hxx
  rw [← hx0, ← hxx]
  refine ⟨mul_nonneg (integral_nonneg fun y => mul_nonneg (hn _) (hn _)) hv,
    mul_le_mul_of_nonneg_right ?_ hv⟩
  have h := integral_mono (hh x 0) (((hh x x).add (hh 0 0)).div_const 2) (fun y => by
    change f (x - y) * f (0 - y) ≤ (f (x - y) * f (x - y) + f (0 - y) * f (0 - y)) / 2
    nlinarith only [sq_nonneg (f (x - y) - f (0 - y))])
  simp only [Pi.add_apply, integral_div, integral_add (hh x x) (hh 0 0)] at h
  have hz := integral_cell_rescale η hd hl 1 0 0
  have hx := integral_cell_rescale η hd hl 1 x x
  simp only [mul_one, sub_self] at hz hx
  have he : (∫ y in cell l, f (0 - y) * f (0 - y)) =
      ∫ y in cell l, f (x - y) * f (x - y) := hz.trans hx.symm
  rw [he, add_self_div_two] at h
  exact h

theorem continuous_profile (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I : Set ℝ} (hi : MeasurableSet I) (hm : volume I < ⊤) :
    Continuous (pathProfile η d v l I) := by
  rw [continuous_iff_continuousAt]
  intro X
  let μ : Measure ℝ := volume.restrict I
  let W := periodize l (pairPotential η d v)
  have hw := KPZ.moments_continuous_periodized_pairPotential η hd (v := v) hl
  have hcov (Y Z : Path) :
      ⟪pathProfile η d v l I Y, pathProfile η d v l I Z⟫_ℝ = ∫ r, W (Y r - Z r) ∂μ := by
    rw [inner_profile η hd hv hl hi hm hi hm, inter_self]
  have hlim : Tendsto (fun Y : Path => ∫ r, W (Y r - X r) ∂μ) (𝓝 X)
      (𝓝 (∫ _ : ℝ, W 0 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => W 0)
      (Eventually.of_forall fun Y => (hw.comp (Y.continuous.sub X.continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun Y => ae_of_all _ fun r => ?_)
      (integrableOn_const hm.ne) (ae_of_all _ fun r => ?_)
    · have h := potential_bounds η hd hv hl (Y r - X r)
      exact (Real.norm_of_nonneg h.1).trans_le h.2
    · have he : Tendsto (fun Y : Path => Y r) (𝓝 X) (𝓝 (X r)) :=
        (continuous_eval_const r).continuousAt
      have hsub : Tendsto (fun Y : Path => Y r - X r) (𝓝 X) (𝓝 (0 : Plane)) := by
        simpa only [sub_self] using he.sub (tendsto_const_nhds (x := X r))
      exact hw.continuousAt.tendsto.comp hsub
  have hsq (Y : Path) :
      ‖pathProfile η d v l I Y - pathProfile η d v l I X‖ ^ 2 =
        2 * ((∫ _ : ℝ, W 0 ∂μ) - ∫ r, W (Y r - X r) ∂μ) := by
    rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, hcov Y Y, hcov X X, hcov Y X]
    simp only [sub_self]
    ring
  have hh : Tendsto (fun Y : Path => ‖pathProfile η d v l I Y - pathProfile η d v l I X‖ ^ 2)
      (𝓝 X) (𝓝 0) := by
    simpa only [hsq, sub_self, mul_zero] using
      ((tendsto_const_nhds (x := ∫ _ : ℝ, W 0 ∂μ)).sub hlim).const_mul 2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

end KPZ.Foundations.Profile
