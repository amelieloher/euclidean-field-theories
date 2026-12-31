module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Characteristic functions with a bounded bracket

An exponential compensation identity and concentration of the bracket give
the Gaussian characteristic function. This gives a route to the estimate
in paper line 5001 using a bounded bracket.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem ou_exp_neg_diff_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))),
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  have he : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_one_sub]
  have hb : 1 - Real.exp (x - y) ≤ y - x := by linarith only [Real.add_one_le_exp (x - y)]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans
    (by simpa only [one_mul, neg_sub] using
      (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sub_nonneg.mpr hxy)))

/-- The compensated complex exponential at a terminal time. -/
@[expose] public noncomputable def ouBracketExp (x v : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I) * (Real.exp (v / 2) : ℂ)

omit [IsProbabilityMeasure P] in
/-- The compensated exponential is integrable when the bracket is bounded above. -/
public theorem ou_compensated_exp_integrable {X V : Ω → ℝ} (hX : AEMeasurable X P)
    (hV : AEMeasurable V P) {K : ℝ} (hK : ∀ᵐ ω ∂P, V ω ≤ K) [IsFiniteMeasure P] :
    Integrable (fun ω => ouBracketExp (X ω) (V ω)) P := by
  apply (integrable_const (Real.exp (K / 2))).mono'
  · unfold ouBracketExp
    exact (Complex.continuous_exp.measurable.comp_aemeasurable
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable hX).mul_const _)).aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp_aemeasurable
        (hV.div_const _)).aestronglyMeasurable
  · filter_upwards [hK] with ω hω
    rw [ouBracketExp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith only [hω])

private theorem ou_characteristic_integrable {X : Ω → ℝ} (hX : AEMeasurable X P) :
    Integrable (fun ω => Complex.exp ((X ω : ℂ) * Complex.I)) P := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  exact (Complex.continuous_exp.measurable.comp_aemeasurable
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable hX).mul_const _)).aestronglyMeasurable

/-- On a bounded bracket, concentration controls the characteristic-function
error. The last term allows an error in the exponential compensation identity. -/
public theorem ou_characteristic_of_compensated_exp {X V : Ω → ℝ}
    (hX : AEMeasurable X P) (hV : AEMeasurable V P) {v K : ℝ}
    (hv : 0 ≤ v) (hK : ∀ᵐ ω ∂P, 0 ≤ V ω ∧ V ω ≤ K) :
    ‖(∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P) - (Real.exp (-v / 2) : ℂ)‖ ≤
      Real.exp (K / 2) / 2 * (∫ ω, |V ω - v| ∂P) +
      ‖(∫ ω, ouBracketExp (X ω) (V ω) ∂P) - 1‖ := by
  let c := Real.exp (-v / 2)
  let Z := fun ω => ouBracketExp (X ω) (V ω)
  let Y := fun ω => Complex.exp ((X ω : ℂ) * Complex.I)
  have hc : ‖(c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by linarith only [hv])
  have hZi : Integrable Z P := ou_compensated_exp_integrable hX hV (hK.mono fun _ h => h.2)
  have hYi : Integrable Y P := ou_characteristic_integrable hX
  have hVabs : Integrable (fun ω => |V ω - v|) P := by
    apply (integrable_const (K + v)).mono' (continuous_abs.measurable.comp_aemeasurable (hV.sub_const v)).aestronglyMeasurable
    filter_upwards [hK] with ω hω
    rw [Real.norm_eq_abs, Function.comp_apply, abs_abs]
    exact abs_le.mpr ⟨by linarith only [hω.1, hω.2], by linarith only [hω.1, hω.2, hv]⟩
  have hz (ω : Ω) : Y ω = Z ω * (Real.exp (-V ω / 2) : ℂ) := by
    dsimp only [Y, Z, ouBracketExp]
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show V ω / 2 + -V ω / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, mul_one]
  have hpt : ∀ᵐ ω ∂P, ‖Y ω - Z ω * (c : ℂ)‖ ≤ Real.exp (K / 2) / 2 * |V ω - v| := by
    filter_upwards [hK] with ω hω
    rw [hz, ← mul_sub, norm_mul]
    simp only [Z, ouBracketExp, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have he := ou_exp_neg_diff_le (x := V ω / 2) (y := v / 2) (by linarith only [hω.1]) (by positivity)
    rw [← neg_div, ← neg_div, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    have hh := mul_le_mul (Real.exp_le_exp.mpr (show V ω / 2 ≤ K / 2 by linarith only [hω.2]))
      he (abs_nonneg _) (Real.exp_nonneg _)
    convert hh using 1
    ring
  have hI : ‖∫ ω, (Y ω - Z ω * (c : ℂ)) ∂P‖ ≤
      Real.exp (K / 2) / 2 * ∫ ω, |V ω - v| ∂P := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hVabs.const_mul _) hpt
  change ‖(∫ ω, Y ω ∂P) - (c : ℂ)‖ ≤ _
  rw [show (∫ ω, Y ω ∂P) - (c : ℂ) =
    (∫ ω, (Y ω - Z ω * (c : ℂ)) ∂P) + ((∫ ω, Z ω ∂P) - 1) * (c : ℂ) by
      rw [integral_sub hYi (hZi.mul_const _), integral_mul_const]; ring]
  refine (norm_add_le _ _).trans (add_le_add hI ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hc

end Phi44.Proofs
