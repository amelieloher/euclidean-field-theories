module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollification on `ℝ^X`

`mollKernel X j` is a smooth nonnegative function with integral one and support in the ball of radius `1/(j+1)`, and `moll j g` is its convolution with `g`. For a locally integrable `g` the functions
`moll j g` are smooth and converge to `g` almost everywhere (Lebesgue). For a Lipschitz function the derivative of `moll j g` is the mollified derivative (Rademacher).
Ported in part from `Phi44/Frontier/W40A/Moll.lean` (the formalization of the four-dimensional model, archive v1), where the function is differentiable everywhere.
-/

public section

open MeasureTheory Filter Topology Convolution ContinuousLinearMap
open scoped ContDiff NNReal

namespace Phi44Eps.Proofs.FormDomain

variable {X : Type*} [Fintype X]

private noncomputable def mollBump (X : Type*) [Fintype X] (j : ℕ) : ContDiffBump (0 : X → ℝ) :=
  ⟨1 / ((j : ℝ) + 1), 2 * (1 / ((j : ℝ) + 1)), by positivity, by
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith only [this]⟩

/-- The kernel of the mollification. -/
noncomputable def mollKernel (X : Type*) [Fintype X] (j : ℕ) : (X → ℝ) → ℝ := (mollBump X j).normed volume

theorem mollKernel_nonneg (j : ℕ) (t : X → ℝ) : 0 ≤ mollKernel X j t := (mollBump X j).nonneg_normed t

theorem mollKernel_contDiff (j : ℕ) : ContDiff ℝ ∞ (mollKernel X j) := (mollBump X j).contDiff_normed

theorem mollKernel_hasCompactSupport (j : ℕ) : HasCompactSupport (mollKernel X j) := (mollBump X j).hasCompactSupport_normed

theorem mollKernel_integrable (j : ℕ) : Integrable (mollKernel X j) := (mollBump X j).integrable_normed

theorem mollKernel_integral (j : ℕ) : ∫ t, mollKernel X j t = 1 := (mollBump X j).integral_normed

/-- The mollified function. -/
noncomputable def moll (j : ℕ) (g : (X → ℝ) → ℝ) (p : X → ℝ) : ℝ := ∫ t, mollKernel X j t * g (p - t)

private theorem moll_eq (j : ℕ) (g : (X → ℝ) → ℝ) : moll j g = mollKernel X j ⋆[lsmul ℝ ℝ, volume] g := rfl

theorem moll_eq_swap (j : ℕ) (g : (X → ℝ) → ℝ) (p : X → ℝ) : moll j g p = ∫ t, mollKernel X j (p - t) * g t := by
  rw [moll_eq, convolution_lsmul_swap]
  rfl

theorem moll_integrable (j : ℕ) {g : (X → ℝ) → ℝ} (hg : LocallyIntegrable g) (p : X → ℝ) : Integrable fun t => mollKernel X j t * g (p - t) :=
  (mollKernel_hasCompactSupport j).convolutionExists_left (lsmul ℝ ℝ) (mollKernel_contDiff j).continuous hg p

theorem moll_contDiff (j : ℕ) {g : (X → ℝ) → ℝ} (hg : LocallyIntegrable g) : ContDiff ℝ ∞ (moll j g) :=
  (mollKernel_hasCompactSupport j).contDiff_convolution_left (lsmul ℝ ℝ) (mollKernel_contDiff j) hg

theorem moll_hasCompactSupport (j : ℕ) {g : (X → ℝ) → ℝ} (hg : HasCompactSupport g) : HasCompactSupport (moll j g) :=
  (mollKernel_hasCompactSupport j).convolution (lsmul ℝ ℝ) hg

theorem moll_abs_le (j : ℕ) {g : (X → ℝ) → ℝ} {K : ℝ} (hK : ∀ q, |g q| ≤ K) (p : X → ℝ) : |moll j g p| ≤ K := by
  have h := norm_integral_le_of_norm_le ((mollKernel_integrable (X := X) j).mul_const K) (f := fun t => mollKernel X j t * g (p - t)) (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollKernel_nonneg j t)]
    exact mul_le_mul_of_nonneg_left (hK _) (mollKernel_nonneg j t))
  rwa [integral_mul_const, mollKernel_integral, one_mul, Real.norm_eq_abs] at h

/-- The mollified functions converge almost everywhere. -/
theorem moll_ae_tendsto {g : (X → ℝ) → ℝ} (hg : LocallyIntegrable g) : ∀ᵐ p : X → ℝ, Tendsto (fun j => moll j g p) atTop (𝓝 (g p)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := fun j => mollBump X j) (l := atTop) (K := 2) ?_ (Eventually.of_forall fun _ => le_rfl) hg
  simpa only [mollBump, mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

/-- The derivative of a mollified Lipschitz function is the mollified derivative. -/
theorem moll_fderiv (j : ℕ) {g : (X → ℝ) → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (p v : X → ℝ) : fderiv ℝ (moll j g) p v = moll j (fun q => fderiv ℝ g q v) p := by
  have hm : Measurable fun a => mollKernel X j a • fderiv ℝ g (p - a) :=
    (mollKernel_contDiff j).continuous.measurable.smul ((measurable_fderiv ℝ g).comp (measurable_const.sub measurable_id))
  have hd : ∀ᵐ a : X → ℝ, DifferentiableAt ℝ g (p - a) :=
    (Measure.measurePreserving_sub_left (volume : Measure (X → ℝ)) p).quasiMeasurePreserving.ae hg.ae_differentiableAt
  obtain ⟨hi, h⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure (X → ℝ))) (𝕜 := ℝ) (x₀ := p) (s := Set.univ)
    (F := fun x a => mollKernel X j a * g (x - a)) (F' := fun a => mollKernel X j a • fderiv ℝ g (p - a)) (bound := fun a => mollKernel X j a * L) univ_mem
    (Eventually.of_forall fun x => (moll_integrable j hg.continuous.locallyIntegrable x).aestronglyMeasurable) (moll_integrable j hg.continuous.locallyIntegrable p) hm.aestronglyMeasurable
    (Eventually.of_forall fun a => by
      refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
      have h₀ : 0 ≤ mollKernel X j a * L := mul_nonneg (mollKernel_nonneg j a) L.2
      rw [Real.coe_nnabs, abs_of_nonneg h₀, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (mollKernel_nonneg j a), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mollKernel_nonneg j a)
      simpa [Real.dist_eq] using hg.dist_le_mul (x - a) (y - a))
    ((mollKernel_integrable j).mul_const _)
    (hd.mono fun a ha => by
      have h₁ : HasFDerivAt (fun x : X → ℝ => g (x - a)) (fderiv ℝ g (p - a)) p := (hasFDerivAt_comp_sub a).2 ha.hasFDerivAt
      exact h₁.const_mul _)
  have h' : HasFDerivAt (moll j g) (∫ a, mollKernel X j a • fderiv ℝ g (p - a)) p := h
  rw [h'.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

/-- The derivative of the mollified function falls on the kernel. -/
theorem moll_fderiv_kernel (j : ℕ) {g : (X → ℝ) → ℝ} (hg : LocallyIntegrable g) (p v : X → ℝ) : fderiv ℝ (moll j g) p v = ∫ t, fderiv ℝ (mollKernel X j) (p - t) v * g t := by
  have hk : ContDiff ℝ 1 (mollKernel X j) := (mollKernel_contDiff j).of_le (by simp)
  have h := (mollKernel_hasCompactSupport j).hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk hg p
  have hi := ((mollKernel_hasCompactSupport (X := X) j).fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL (X → ℝ)) (hk.continuous_fderiv one_ne_zero) hg p
  rw [moll_eq, h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi, ← integral_sub_left_eq_self _ _ p]
  simp

theorem moll_congr (j : ℕ) {g g' : (X → ℝ) → ℝ} (h : g =ᵐ[volume] g') : moll j g = moll j g' := by
  funext p
  rw [moll_eq_swap, moll_eq_swap]
  exact integral_congr_ae (h.mono fun t ht => by simp only [ht])

/-- Mollification preserves order. -/
theorem moll_monotone (j : ℕ) {g : (X → ℝ) → ℝ} (hg : LocallyIntegrable g) (hm : Monotone g) : Monotone (moll j g) := fun p q hpq =>
  integral_mono (moll_integrable j hg p) (moll_integrable j hg q) fun t => mul_le_mul_of_nonneg_left (hm (sub_le_sub_right hpq t)) (mollKernel_nonneg j t)

end Phi44Eps.Proofs.FormDomain
