module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Domination of exponential moments by the distribution function

If `P₁ {X₁ ≤ y} ≤ P₂ {X₂ ≤ y}` for every `y`, then `E₁ e^{-p X₁} ≤ E₂ e^{-p X₂}` for `p > 0`.
Proof: the layer cake formula and `{t ≤ e^{-p X}} = {X ≤ -log t / p}` for `t > 0`.
(Used in Step 1 of the proof of Lemma 8.4.)
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.InverseMoments

private theorem layer_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → ℝ}
    (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * X ω)) ∂P =
      ∫⁻ t in Ioi (0 : ℝ), P {ω | X ω ≤ -Real.log t / p} := by
  have hm : AEMeasurable (fun ω => Real.exp (-p * X ω)) P :=
    Real.measurable_exp.comp_aemeasurable (hX.const_mul (-p))
  have hnn : 0 ≤ᵐ[P] fun ω => Real.exp (-p * X ω) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [lintegral_eq_lintegral_meas_le P hnn hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : (0 : ℝ) < t := ht
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [← Real.log_le_log_iff ht (Real.exp_pos _), Real.log_exp, le_div_iff₀ hp]
  constructor <;> intro hh <;> nlinarith

theorem lintegral_exp_neg_le_of_cdf_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    (h₁ : AEMeasurable X₁ P₁) (h₂ : AEMeasurable X₂ P₂) {p : ℝ} (hp : 0 < p)
    (h : ∀ y, P₁ {ω | X₁ ω ≤ y} ≤ P₂ {ω | X₂ ω ≤ y}) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * X₁ ω)) ∂P₁ ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * X₂ ω)) ∂P₂ := by
  rw [layer_exp P₁ h₁ hp, layer_exp P₂ h₂ hp]
  exact lintegral_mono fun t => h _

end KPZ.InverseMoments
