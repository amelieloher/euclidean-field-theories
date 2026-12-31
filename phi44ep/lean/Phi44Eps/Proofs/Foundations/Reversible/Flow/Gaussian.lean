module

public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Gaussian increments of the variance-two diffusion

At elapsed time `t` the noise is a standard Gaussian vector scaled by `√(2t)`.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Phi44Eps.Proofs.Reversible.Flow

variable {ι : Type*} [Fintype ι]

theorem semigroupGaussian_scale (r : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => r • z) =
      Wiener.gaussianVec ι (NNReal.mk (r ^ 2) (sq_nonneg r)) := by
  let μ : ι → Measure ℝ := fun _ => gaussianReal 0 1
  let S : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  let M : (ι → ℝ) → (ι → ℝ) := fun z i => r * z i
  have hS : Measurable S := PiLp.continuous_toLp 2 _ |>.measurable
  have hM : Measurable M := Measurable.of_eval fun i =>
    measurable_const.mul (measurable_pi_apply i)
  have he : (fun z : EuclideanSpace ℝ ι => r • z) ∘ S = S ∘ M := rfl
  rw [← Wiener.gaussianVec_one, Wiener.gaussianVec]
  change ((Measure.pi μ).map S).map (fun z => r • z) = _
  have hr : Measurable (fun z : EuclideanSpace ℝ ι => r • z) :=
    (continuous_const_smul r).measurable
  rw [Measure.map_map hr hS, he, ← Measure.map_map hS hM]
  have hpi : (Measure.pi μ).map M =
      Measure.pi (fun _ : ι => gaussianReal 0 (NNReal.mk (r ^ 2) (sq_nonneg r))) := by
    rw [show M = fun z i => (fun x : ℝ => r * x) (z i) from rfl,
      Measure.pi_map_pi (f := fun (_ : ι) (x : ℝ) => r * x) (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
    congr 1
    funext i
    simpa [μ, Real.toNNReal_of_nonneg (sq_nonneg r)] using
      (gaussianReal_map_const_mul (μ := 0) (v := 1) r)
  rw [hpi, Wiener.gaussianVec]

theorem semigroupWiener_noise_law (t : ℝ≥0) :
    (Wiener.wienerMeasure ι).map (fun w => Real.sqrt 2 • w t) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => Real.sqrt (2 * (t : ℝ)) • z) := by
  have h1 := semigroupGaussian_scale (ι := ι) (Real.sqrt (t : ℝ))
  have he1 : NNReal.mk (Real.sqrt (t : ℝ) ^ 2) (sq_nonneg _) = t :=
    NNReal.eq (Real.sq_sqrt t.2)
  rw [he1] at h1
  rw [show (fun w : Wiener.WienerPath ι => Real.sqrt 2 • w t) =
      (fun z : EuclideanSpace ℝ ι => Real.sqrt 2 • z) ∘ (fun w => w t) from rfl,
    ← Measure.map_map (continuous_const_smul _).measurable (continuous_eval_const t).measurable,
    Wiener.map_eval_wienerMeasure, Real.toNNReal_coe, ← h1,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  congr 1
  funext z
  rw [Function.comp_apply, smul_smul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem semigroupGaussian_inner_mul (u v : EuclideanSpace ℝ ι) :
    (∫ z, ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ ι)) = ⟪u, v⟫_ℝ := by
  have h := covarianceBilin_apply IsGaussian.memLp_two_id u v
    (μ := stdGaussian (EuclideanSpace ℝ ι))
  rw [covarianceBilin_stdGaussian] at h
  change ⟪u, v⟫_ℝ = _ at h
  simpa only [id_eq, integral_id_stdGaussian, sub_zero] using h.symm

end Phi44Eps.Proofs.Reversible.Flow
