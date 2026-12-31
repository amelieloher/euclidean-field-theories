module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coordinate integration by parts for the critical flow

An integrable test and its coordinate derivative can be paired with the
score of a normalisable Gibbs density (paper line 2942).
-/

open MeasureTheory

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Integration by parts with a real test, including the integrability
conditions on all three factors used in the Lebesgue integral identity. -/
public theorem criticalFlow_gibbsParts {H F : (X → ℝ) → ℝ} (x : X)
    (hH : Differentiable ℝ H) (hμ : HasGibbsDensity H) (hF : Differentiable ℝ F)
    (hFi : Integrable F (gibbsLaw H)) (hDi : Integrable (sitePartial x F) (gibbsLaw H))
    (hSi : Integrable (fun z => sitePartial x H z * F z) (gibbsLaw H)) :
    (∫ z, sitePartial x F z ∂gibbsLaw H) =
      ∫ z, sitePartial x H z * F z ∂gibbsLaw H := by
  let w (z : X → ℝ) := Real.exp (-H z)
  have weight (G : (X → ℝ) → ℝ) (hG : Integrable G (gibbsLaw H)) :
      Integrable (fun z => w z * G z) := by
    simpa only [w, smul_eq_mul] using (integrable_tilted_iff hμ.1 G).mp hG
  have hw (z : X → ℝ) : sitePartial x w z = -(w z * sitePartial x H z) := by
    unfold sitePartial
    rw [show fderiv ℝ w z = _ from ((hH z).hasFDerivAt.neg.exp).fderiv]
    simp only [w, smul_apply, smul_eq_mul, neg_apply, Pi.neg_apply, mul_neg]
  have hwF : Integrable (fun z => sitePartial x w z * F z) := by
    have heq : (fun z => sitePartial x w z * F z) =
        -(fun z => w z * (sitePartial x H z * F z)) := by
      funext z
      rw [hw, Pi.neg_apply, neg_mul, mul_assoc]
    rw [heq]
    exact (weight _ hSi).neg
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hwF
    (weight _ hDi) (weight _ hFi) (fun z _ => (hH z).neg.exp) (fun z _ => hF z)
  change (∫ z, w z * sitePartial x F z) = -(∫ z, sitePartial x w z * F z) at he
  simp only [hw, neg_mul, mul_assoc, integral_neg, neg_neg] at he
  simp only [gibbsLaw, integral_tilted, smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (_ * ·) he

end Phi44.Proofs
