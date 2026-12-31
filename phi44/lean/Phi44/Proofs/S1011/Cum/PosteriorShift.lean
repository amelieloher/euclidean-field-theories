module

public import Phi44.Proofs.S1011.Cum.Posterior
public import Phi44.Defs.S1011.Chains
import Phi44.Proofs.S1011.Cum.ShiftJet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Translating the reference posterior

The reference conditional mean of a translated function in
Lemma 11.7, paper lines 3726–3728.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder ContDiff

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- A translated Gaussian on the field representation is the image of
the centered Gaussian under addition of its mean. -/
theorem gaussian_field_translate {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (u : X → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 u) S).map WithLp.ofLp =
      ((multivariateGaussian 0 S).map WithLp.ofLp).map (fun x => x + u) := by
  let L : EuclideanSpace ℝ X ≃L[ℝ] (X → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let M := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  change (multivariateGaussian (WithLp.toLp 2 u) S).map L =
    ((multivariateGaussian 0 S).map L).map (fun x => x + u)
  unfold multivariateGaussian
  rw [Measure.map_map L.continuous.measurable (by fun_prop),
    Measure.map_map L.continuous.measurable (by fun_prop),
    Measure.map_map (measurable_add_const u) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, zero_add, map_add]
  change u + L (M x) = L (M x) + u
  exact add_comm _ _

/-- The covariance of the posterior is independent of the coarse field.
Only its mean is translated. -/
theorem condExp_reference_translate (hquad : GibbsLaw.quadratic.Stmt)
    (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (hC : (refCov b m (b * N) ν t).PosDef) (H : TorusField (b * N) → ℝ)
    (hH : Measurable H) (z v : TorusField N) :
    let V := fun x => 1 / 2 * (x ⬝ᵥ ((refCov b m (b * N) ν t)⁻¹ *ᵥ x))
    condExp b V H (z + v) = condExp b V (fun x => H (x + refJ b m N ν t *ᵥ v)) z := by
  dsimp only
  unfold condExp
  rw [conditionalLaw_reference hquad b m N ν t hC, conditionalLaw_reference hquad b m N ν t hC,
    gaussian_field_translate _ (refJ b m N ν t *ᵥ (z + v)),
    gaussian_field_translate _ (refJ b m N ν t *ᵥ z)]
  have hm : Measurable (fun x => H (x + refJ b m N ν t *ᵥ v)) :=
    hH.comp (measurable_add_const _)
  rw [integral_map (measurable_add_const _).aemeasurable hH.aestronglyMeasurable,
    integral_map (measurable_add_const _).aemeasurable hm.aestronglyMeasurable]
  simp only [Matrix.mulVec_add, add_assoc]

/-- A reference posterior expectation of an exponentially bounded
observable is measurable and has exponential growth in the coarse field. -/
theorem condExp_reference_growth (hquad : GibbsLaw.quadratic.Stmt)
    (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (hC : (refCov b m (b * N) ν t).PosDef) (H : TorusField (b * N) → ℝ)
    (hH : Measurable H) {K a : ℝ} (hK : ∀ x, |H x| ≤ K * Real.exp (a * ‖x‖)) :
    let V := fun x => 1 / 2 * (x ⬝ᵥ ((refCov b m (b * N) ν t)⁻¹ *ᵥ x))
    Measurable (condExp b V H) ∧
      ∃ B d : ℝ, ∀ z, |condExp b V H z| ≤ B * Real.exp (d * ‖z‖) := by
  let L : TorusField N →L[ℝ] TorusField (b * N) :=
    (refJ b m N ν t).mulVecLin.toContinuousLinearMap
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * N))) (refGamma b m N ν t)
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite (b * N) => ℝ)
  let μ : Measure (TorusField (b * N)) := γ.map E
  let _ : IsGaussian μ := isGaussian_map_equiv E
  have hexp := integrable_exp_norm_gaussian μ |a|
  have hform (z : TorusField N) :
      condExp b (fun x => 1 / 2 * (x ⬝ᵥ ((refCov b m (b * N) ν t)⁻¹ *ᵥ x))) H z =
        ∫ x, H (x + L z) ∂μ := by
    unfold condExp
    rw [conditionalLaw_reference hquad b m N ν t hC, gaussian_field_translate,
      integral_map (measurable_add_const _).aemeasurable hH.aestronglyMeasurable]
    rfl
  dsimp only
  rw [funext hform]
  constructor
  · have hm : Measurable (fun p : TorusField N × TorusField (b * N) => H (p.2 + L p.1)) :=
      hH.comp (measurable_snd.add (L.continuous.measurable.comp measurable_fst))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  · refine ⟨|K| * (∫ x, Real.exp (|a| * ‖x‖) ∂μ), |a| * ‖L‖, fun z => ?_⟩
    rw [← Real.norm_eq_abs]
    have hbound (x : TorusField (b * N)) :
        ‖H (x + L z)‖ ≤ (|K| * Real.exp (|a| * ‖L‖ * ‖z‖)) * Real.exp (|a| * ‖x‖) := by
      rw [Real.norm_eq_abs]
      refine (hK _).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _)).trans ?_)
      have hscale : a * ‖x + L z‖ ≤ |a| * ‖x‖ + |a| * ‖L‖ * ‖z‖ := calc
        _ ≤ |a| * ‖x + L z‖ := mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)
        _ ≤ |a| * (‖x‖ + ‖L‖ * ‖z‖) := mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add le_rfl (L.le_opNorm z))) (abs_nonneg _)
        _ = _ := by ring
      rw [mul_assoc, ← Real.exp_add, add_comm (|a| * ‖L‖ * ‖z‖)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hscale) (abs_nonneg _)
    have hInt := norm_integral_le_of_norm_le
      (hexp.const_mul (|K| * Real.exp (|a| * ‖L‖ * ‖z‖))) (Filter.Eventually.of_forall hbound)
    rw [integral_const_mul] at hInt
    simpa only [mul_right_comm |K|] using hInt

end Phi44.Proofs.Cum
