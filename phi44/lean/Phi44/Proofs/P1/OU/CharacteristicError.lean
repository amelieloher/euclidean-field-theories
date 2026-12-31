module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Characteristic-function error under (L^1) replacement

A real initial term or drift integral changes the characteristic
function by at most its expected absolute value.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

/-- The characteristic integrals of two real variables differ by
at most the mean absolute difference of the variables. -/
public theorem ou_characteristic_replacement_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hXY : Integrable (fun w => X w - Y w) P) :
    ‖(∫ w, Complex.exp ((X w : ℂ) * Complex.I) ∂P) -
      ∫ w, Complex.exp ((Y w : ℂ) * Complex.I) ∂P‖ ≤ ∫ w, |X w - Y w| ∂P := by
  let e := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  have he (x y : ℝ) : ‖e x - e y‖ ≤ |x - y| := by
    have hh : e x - e y = e y * (Complex.exp (Complex.I * (↑(x - y) : ℂ)) - 1) := by
      unfold e
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hh, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hc : Continuous e := by unfold e; fun_prop
  have hi (V : Ω → ℝ) (hV : AEStronglyMeasurable V P) : Integrable (fun w => e (V w)) P :=
    (integrable_const (1 : ℝ)).mono' (hc.comp_aestronglyMeasurable hV)
      (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  change ‖(∫ w, e (X w) ∂P) - ∫ w, e (Y w) ∂P‖ ≤ _
  rw [← integral_sub (hi X hX) (hi Y hY)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono ((hi X hX).sub (hi Y hY)).norm hXY.abs fun w => he (X w) (Y w))

end Phi44.Proofs
