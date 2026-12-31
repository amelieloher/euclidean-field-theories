module

public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.GaussianMean
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Gaussian identity in Proposition 7.13

Paper lines 1460–1463. The derivative of the Gaussian expectation
differentiates the integrand in the directions of the mean columns.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- A coarse derivative of a one-factor Gaussian cumulant is the
expectation of the fine derivative in the mean directions. -/
public theorem ordFive_gaussian_identity
    (hcoarse : JointCumulant.DerivCoarse.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hGE : ∀ z', HessianGE c (conditionalPotential b V z'))
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (L : TorusField N →L[ℝ] TorusField (b * N))
    (hLaw : ∀ z', conditionalLaw b V z' =
      (multivariateGaussian (WithLp.toLp 2 (L z')) S).map WithLp.ofLp)
    (F : TorusField (b * N) → ℝ) (hF : HasBoundedHigherDerivs F)
    (k : ℕ) (z' : TorusField N) (ys : Fin k → TorusSite N) :
    jointCumulant (conditionalLaw b V z')
      (Fin.append (fun _ : Fin 1 => F) (fun i z => (blockAvg b N *ᵥ z) (ys i))) =
      ∫ z, iteratedFDeriv ℝ k F z (fun i => L (Pi.single (ys i) 1)) ∂conditionalLaw b V z' := by
  let μ := (multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * N))) S).map WithLp.ofLp
  have hμeq : conditionalLaw b V 0 = μ := by
    simpa only [map_zero, WithLp.toLp_zero] using hLaw 0
  have hprob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hsm : ContDiff ℝ 2 (conditionalPotential b V (0 : TorusField N)) := by
    unfold conditionalPotential
    refine (hV.contDiff.of_le (by simp)).add (contDiff_const.mul (ContDiff.sum fun y _ => ?_))
    have hL : ContDiff ℝ 2 (fun z : TorusField (b * N) => (blockAvg b N *ᵥ z) y) :=
      ((ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap).contDiff
    exact (hL.sub contDiff_const).pow 2
  obtain ⟨_, _, hMom⟩ := hexp (TorusSite (b * N)) (conditionalPotential b V (0 : TorusField N)) c hc hsm (hGE 0)
  have he : Integrable (fun z : TorusField (b * N) => Real.exp (2 * ‖z‖)) μ := by
    rw [← hμeq]
    exact hMom 2
  have hμ₂ : Integrable (fun z : TorusField (b * N) => (1 + ‖z‖) ^ 2) μ := by
    refine he.mono' (by exact ((continuous_const.add continuous_norm).pow 2).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), two_mul, Real.exp_add, ← pow_two]
    exact pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp ‖z‖) 2
  let G := fun z' => jointCumulant (conditionalLaw b V z') (fun _ : Fin 1 => F)
  have hG (z' : TorusField N) : G z' = ∫ x, F (x + L z') ∂μ := by
    unfold G
    rw [jointCumulant_fin_one, hLaw, ordFive_gaussian_translate]
    have hmap : Measurable (fun x : TorusField (b * N) => L z' + x) :=
      (continuous_const.add continuous_id).measurable
    rw [integral_map hmap.aemeasurable hF.contDiff.continuous.aestronglyMeasurable]
    simp only [add_comm (L z'), μ]
  obtain ⟨_, hGs, hD⟩ := hcoarse b N V c hc hV hGE 1 le_rfl (fun _ => F)
    (fun _ => ordFive_hasExpGrowth hF)
  have heq : G = fun z' => ∫ x, F (x + L z') ∂μ := funext hG
  change ContDiff ℝ ∞ G at hGs
  rw [heq] at hGs
  calc
    _ = derivEntry k G z' ys := (hD k z' ys).2.symm
    _ = ∫ x, iteratedFDeriv ℝ k F (x + L z') (fun i => L (Pi.single (ys i) 1)) ∂μ := by
      rw [heq]
      exact ordFive_integral_shift hμ₂ L hF hGs k z' _
    _ = _ := by
      rw [hLaw, ordFive_gaussian_translate]
      have hmap : Measurable (fun x : TorusField (b * N) => L z' + x) :=
        (continuous_const.add continuous_id).measurable
      have hcont : Continuous fun x => iteratedFDeriv ℝ k F x (fun i => L (Pi.single (ys i) 1)) :=
        (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp
          (hF.contDiff.continuous_iteratedFDeriv (by simp))
      rw [integral_map hmap.aemeasurable hcont.aestronglyMeasurable]
      simp only [add_comm (L z'), μ]

end Phi44.Proofs
