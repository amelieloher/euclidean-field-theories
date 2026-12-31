module

public import Phi44Eps.Statements.Foundations.FndB.GammaTwo
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrals of homogeneous functions

Paper `paper/phi44eps.tex`, line 8058. The target is `homogeneousIntegral`. In the variable `u = log t` the measure `dt/t` on `(0,∞)` is the Lebesgue measure
(`lintegral_inv_eq_exp`), so its invariance under dilations and under `t ↦ 1/t` is the invariance of the Lebesgue measure. With `H` the indicator function of `(0,1]` in this
variable, `∬ Q(q) G(f(q)) H(u + log |q|) du dq` is computed in two orders.

Also public, for the other files of this folder: `lintegral_eq_smul` (dilations of a Haar measure) and `lintegral_inv_eq_exp`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace GammaTwo

/-- The scaling of a Haar measure. -/
theorem lintegral_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂μ = .ofReal (c ^ Module.finrank ℝ E) * ∫⁻ x, F (c • x) ∂μ := by
  have h : ∫⁻ x, F (c • x) ∂μ = .ofReal ((c ^ Module.finrank ℝ E)⁻¹) * ∫⁻ x, F x ∂μ := by
    rw [← lintegral_map hF (measurable_const_smul c), Measure.map_addHaar_smul μ hc.ne', lintegral_smul_measure, abs_of_pos (by positivity), smul_eq_mul]
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- The measure `dt/t` in the variable `u = log t`. -/
theorem lintegral_inv_eq_exp (G : ℝ → ℝ≥0∞) : ∫⁻ t in Ioi (0 : ℝ), G t * .ofReal t⁻¹ = ∫⁻ u : ℝ, G (Real.exp u) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    fun t => G t * .ofReal t⁻¹
  rw [image_univ, Real.range_exp, setLIntegral_univ] at h
  rw [h]
  refine lintegral_congr fun u => ?_
  rw [abs_of_pos (Real.exp_pos u), mul_comm (G _), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos u).le, mul_inv_cancel₀ (Real.exp_pos u).ne', ENNReal.ofReal_one, one_mul]

private theorem lintegral_exp_neg_mul (G : ℝ → ℝ≥0∞) {x : ℝ} (hx : 0 < x) : ∫⁻ u : ℝ, G (Real.exp (-u) * x) = ∫⁻ t in Ioi (0 : ℝ), G t * .ofReal t⁻¹ := by
  rw [lintegral_inv_eq_exp, ← lintegral_sub_left_eq_self (fun u => G (Real.exp u)) (Real.log x)]
  refine lintegral_congr fun u => ?_
  rw [sub_eq_neg_add, Real.exp_add, Real.exp_log hx]

/-- The cut-off in the logarithmic variable. -/
private noncomputable def cut (u : ℝ) : ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator 1 u

private theorem measurable_cut : Measurable cut := measurable_one.indicator measurableSet_Ioc

private theorem lintegral_cut (a : ℝ) : ∫⁻ u, cut (u + a) = 1 := by
  rw [lintegral_add_right_eq_self cut a]
  simp [cut, lintegral_indicator_one measurableSet_Ioc]

private theorem finrank_pair : Module.finrank ℝ (Space × Space) = 6 := by simp [Module.finrank_prod]

private theorem ae_ne_zero : ∀ᵐ q : Space × Space, q ≠ 0 := by
  have : (volume : Measure (Space × Space)) {0} = 0 := by
    rw [Measure.volume_eq_prod]; exact measure_singleton 0
  exact compl_mem_ae_iff.2 this

end GammaTwo

open GammaTwo

theorem homogeneousIntegral : HomogeneousIntegral.Stmt := by
  intro Q hQ hhom
  refine ⟨∫⁻ q, Q q * cut (Real.log ‖q‖), fun f hf hfh hpos G hG => ?_⟩
  have hvol : (volume : Measure (Space × Space)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have h1 : ∫⁻ q, Q q * G (f q) = ∫⁻ q, ∫⁻ u, Q q * G (f q) * cut (u + Real.log ‖q‖) := by
    refine lintegral_congr fun q => ?_
    have hc : Measurable fun u : ℝ => cut (u + Real.log ‖q‖) := measurable_cut.comp (measurable_id.add_const _)
    rw [lintegral_const_mul _ hc, lintegral_cut, mul_one]
  have hm : Measurable fun p : (Space × Space) × ℝ => Q p.1 * G (f p.1) * cut (p.2 + Real.log ‖p.1‖) :=
    ((hQ.comp measurable_fst).mul (hG.comp (hf.comp measurable_fst))).mul
      (measurable_cut.comp (measurable_snd.add (Real.measurable_log.comp (measurable_norm.comp measurable_fst))))
  have h2 (u : ℝ) : ∫⁻ q, Q q * G (f q) * cut (u + Real.log ‖q‖) = ∫⁻ q, Q q * cut (Real.log ‖q‖) * G (Real.exp (-u) * f q) := by
    have hmu : Measurable fun q : Space × Space => Q q * G (f q) * cut (u + Real.log ‖q‖) := hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_eq_smul volume (Real.exp_pos (-u)) hmu, finrank_pair,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero] with q hq
    have he := Real.exp_pos (-u)
    have hc : ENNReal.ofReal (Real.exp (-u) ^ 6) * ENNReal.ofReal (Real.exp (-u) ^ (-6 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg he.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    rw [hhom _ _ he, hfh _ _ he, norm_smul, Real.norm_of_nonneg he.le, Real.log_mul he.ne' (norm_ne_zero_iff.2 hq), Real.log_exp, add_neg_cancel_left]
    calc _ = ENNReal.ofReal (Real.exp (-u) ^ 6) * ENNReal.ofReal (Real.exp (-u) ^ (-6 : ℝ)) * (Q q * cut (Real.log ‖q‖) * G (Real.exp (-u) * f q)) := by ring
      _ = _ := by rw [hc, one_mul]
  have hm' : Measurable fun p : ℝ × (Space × Space) => Q p.2 * cut (Real.log ‖p.2‖) * G (Real.exp (-p.1) * f p.2) :=
    ((hQ.comp measurable_snd).mul (measurable_cut.comp (Real.measurable_log.comp (measurable_norm.comp measurable_snd)))).mul
      (hG.comp ((by fun_prop : Measurable fun p : ℝ × (Space × Space) => Real.exp (-p.1)).mul (hf.comp measurable_snd)))
  have hQc : Measurable fun q : Space × Space => Q q * cut (Real.log ‖q‖) := hQ.mul (measurable_cut.comp (Real.measurable_log.comp measurable_norm))
  rw [h1, lintegral_lintegral_swap hm.aemeasurable, lintegral_congr h2, lintegral_lintegral_swap hm'.aemeasurable,
    ← lintegral_mul_const _ hQc]
  refine lintegral_congr_ae ?_
  filter_upwards [hpos] with q hq
  have hGq : Measurable fun u : ℝ => G (Real.exp (-u) * f q) := hG.comp (by fun_prop)
  rw [lintegral_const_mul _ hGq, lintegral_exp_neg_mul G hq]

end Phi44Eps.Proofs
