module

public import Phi44Eps.Proofs.Foundations.Reversible.Flow.KernelFlow
import Phi44Eps.Proofs.Foundations.Reversible.Flow.Cutoff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximation of bounded and compact diffusion tests

Smooth convolution and spatial cutoffs supply the approximations of the tests.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ContinuousLinearMap InnerProductSpace Set Filter
open scoped Gradient NNReal Topology ContDiff Convolution

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem semigroupC1b_of_compact {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    SemigroupC1b f := by
  refine ⟨hf, hc.exists_bound_of_continuous hf.continuous, ?_⟩
  have hGc : HasCompactSupport (∇ f) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ _).symm)
  exact hGc.exists_bound_of_continuous
    (Energy.contDiff_gradient hf (m := 0) (by simp)).continuous

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def semigroupApproxBump (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
    by
      have h : 0 < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) h]
      linarith⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem semigroupApproxBump_tendsto :
    Tendsto (fun n => (semigroupApproxBump (E := E) n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit [CompleteSpace E] in
private theorem semigroupConvolution_bump_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {f : E → F} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (x : E) : ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤ C := by
  have hc : Continuous (fun y => φ.normed volume y • f (x - y)) :=
    (φ.continuous_normed (μ := volume)).smul (hf.comp (continuous_const.sub continuous_id))
  have hi : Integrable (fun y => φ.normed volume y * C) :=
    (φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed).mul_const _
  have hb (y : E) : ‖φ.normed volume y • f (x - y)‖ ≤ φ.normed volume y * C := by
    rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (hC _) (φ.nonneg_normed y)
  rw [convolution_def]
  change ‖∫ y, φ.normed volume y • f (x - y)‖ ≤ C
  have he : (∫ y, φ.normed volume y * C) = C := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  rw [← he]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ hb)

private theorem semigroupConvolution_bump_gradient (φ : ContDiffBump (0 : E))
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : E) :
    ∇ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] ∇ f) x := by
  have hp : LocallyIntegrable (φ.normed volume) :=
    (φ.continuous_normed (μ := volume)).locallyIntegrable
  have hd := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hp hf x
  apply (toDual ℝ E).injective
  rw [toDual_gradient, hd.fderiv]
  ext v
  rw [convolution_precompR_apply _ hp (hc.fderiv ℝ) (hf.continuous_fderiv (by simp))]
  have hi : Integrable (fun y => φ.normed volume y • ∇ f (x - y)) :=
    ((φ.continuous_normed (μ := volume)).smul
      ((Energy.contDiff_gradient hf (m := 0) (by simp)).continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right)
  have he := ((innerSL ℝ v).integral_comp_comm hi).symm
  simp only [convolution_def, lsmul_apply, smul_eq_mul, ← inner_gradient_left,
    toDual_apply_apply, innerSL_apply_apply] at *
  calc
    _ = ∫ y, ⟪v, φ.normed volume y • ∇ f (x - y)⟫_ℝ := by
      exact integral_congr_ae (ae_of_all _ fun y => by
        simp only [real_inner_smul_right, real_inner_comm v])
    _ = _ := he.symm.trans (real_inner_comm _ _)

theorem semigroupApprox_compact_c1 {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖∇ f x‖ ≤ D) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ C ∧ ‖∇ (g n) x‖ ≤ D) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      ∀ x, Tendsto (fun n => ∇ (g n) x) atTop (𝓝 (∇ f x)) := by
  let φ (n : ℕ) := semigroupApproxBump (E := E) n
  let g (n : ℕ) := (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hG := (Energy.contDiff_gradient hf (m := 0) (by simp)).continuous
  have he (n : ℕ) (x : E) :
      ∇ (g n) x = ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] ∇ f) x :=
    semigroupConvolution_bump_gradient (φ n) hf hc x
  refine ⟨g, fun n => ⟨(φ n).hasCompactSupport_normed.contDiff_convolution_left _
    (φ n).contDiff_normed hf.continuous.locallyIntegrable,
    (φ n).hasCompactSupport_normed.convolution _ hc⟩, ?_, ?_, ?_⟩
  · intro n x
    exact ⟨semigroupConvolution_bump_bound (φ n) hf.continuous hC x,
      (he n x).symm ▸ semigroupConvolution_bump_bound (φ n) hG hD x⟩
  · exact fun x => ContDiffBump.convolution_tendsto_right_of_continuous
      semigroupApproxBump_tendsto hf.continuous x
  · intro x
    simp_rw [he]
    exact ContDiffBump.convolution_tendsto_right_of_continuous semigroupApproxBump_tendsto hG x

theorem semigroupApprox_bounded_continuous {f : E → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ C) ∧ ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨χ, hχc, hχb, _, hχ⟩ := semigroupCompactCutoffs (E := E)
  let φ (n : ℕ) := semigroupApproxBump (E := E) n
  let u (n : ℕ) := (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  let g (n : ℕ) (x : E) := χ n x * u n x
  refine ⟨g, fun n => ⟨(hχc n).1.mul ((φ n).hasCompactSupport_normed.contDiff_convolution_left _
    (φ n).contDiff_normed hf.locallyIntegrable), (hχc n).2.mul_right⟩, ?_, ?_⟩
  · intro n x
    change ‖χ n x * u n x‖ ≤ C
    rw [norm_mul, Real.norm_of_nonneg (hχb n x).1]
    exact (mul_le_mul (hχb n x).2 (semigroupConvolution_bump_bound (φ n) hf hC x)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro x
    refine (ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := (volume : Measure E)) semigroupApproxBump_tendsto hf x).congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh := hχ n x (hN.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
    simp only [g, hh.eq_of_nhds, one_mul, u, φ]

end Phi44Eps.Proofs.Reversible.Flow
