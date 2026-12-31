module

public import Phi44.Proofs.S1011.Cum.Posterior
public import Phi44.Defs.S1011.Chains
public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Statements.Foundations.S7.ReferenceChain
import Phi44.Proofs.S1011.Cum.PosteriorShift
import Phi44.Proofs.S1011.Cum.GaussianReconstruct
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating the Gaussian posterior

The tower identity needed for the two terms in equation 3659.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44.Proofs.Cum

theorem refGamma_posSemidef (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (hC : (refCov b m (b * N) ν t).PosDef) :
    (refGamma b m N ν t).PosSemidef := by
  let T := blockAvg b N
  have hT : (Tᵀ * T).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T
  exact (hC.inv.add_posSemidef hT).inv.posSemidef

theorem refLaw_posterior_tower (hquad : GibbsLaw.quadratic.Stmt) (hchain : ReferenceChain.Stmt)
    (b : ℕ) [NeZero b] (hb : Odd b) (m N : ℕ) [NeZero N] (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * N) ν t).PosDef)
    (hD : (refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t)).PosDef)
    (F : TorusField (b * N) → ℝ) (hFm : Measurable F) (hFi : Integrable F (refLaw b m (b * N) ν t)) :
    let V := fun x => 1 / 2 * (x ⬝ᵥ ((refCov b m (b * N) ν t)⁻¹ *ᵥ x))
    Integrable (condExp b V F) (refLaw b (m + 1) N ν ((b : ℝ) ^ 2 * t)) ∧
      (∫ z, condExp b V F z ∂refLaw b (m + 1) N ν ((b : ℝ) ^ 2 * t)) =
        ∫ x, F x ∂refLaw b m (b * N) ν t := by
  let J := refJ b m N ν t
  let Γ := refGamma b m N ν t
  let γ : Measure (TorusField (b * N)) := (multivariateGaussian 0 Γ).map WithLp.ofLp
  let μ := refLaw b m (b * N) ν t
  let μ' := refLaw b (m + 1) N ν ((b : ℝ) ^ 2 * t)
  have : IsProbabilityMeasure μ' := by
    unfold μ' refLaw
    infer_instance
  have : IsProbabilityMeasure γ := by
    unfold γ
    infer_instance
  let A (p : TorusField N × TorusField (b * N)) := p.2 + J *ᵥ p.1
  have hA : Measurable A := measurable_snd.add
    (J.mulVecLin.toContinuousLinearMap.continuous.measurable.comp measurable_fst)
  have he : (μ'.prod γ).map A = μ :=
    gaussian_field_reconstruct Γ _ J _ (refGamma_posSemidef b m N ν t hC)
      hD.posSemidef hC.posSemidef (hchain b hb N m ν t hν ht).2.1
  have hpair : Integrable (F ∘ A) (μ'.prod γ) := by
    apply Integrable.comp_measurable _ hA
    rwa [he]
  have hcond (z : TorusField N) :
      condExp b (fun x => 1 / 2 * (x ⬝ᵥ ((refCov b m (b * N) ν t)⁻¹ *ᵥ x))) F z =
        ∫ x, (F ∘ A) (z, x) ∂γ := by
    unfold condExp
    rw [conditionalLaw_reference hquad b m N ν t hC,
      gaussian_field_translate _ (J *ᵥ z), integral_map (measurable_add_const _).aemeasurable
        hFm.aestronglyMeasurable]
    rfl
  dsimp only
  rw [funext hcond]
  refine ⟨hpair.integral_prod_left, ?_⟩
  rw [← integral_prod _ hpair]
  change (∫ p, F (A p) ∂μ'.prod γ) = ∫ x, F x ∂μ
  rw [← integral_map hA.aemeasurable hFm.aestronglyMeasurable, he]

end Phi44.Proofs.Cum
