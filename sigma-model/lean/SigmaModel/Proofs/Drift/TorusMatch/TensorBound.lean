module

public import SigmaModel.Proofs.Drift.TorusMatch.PolynomialDerivative
public import SigmaModel.Proofs.Drift.TorusMatch.TensorCalculus
import all SigmaModel.Proofs.Drift.TorusMatch.PolynomialDerivative

/-!
# Uniform tensor bounds from scalar polynomial values, L2240 and L2302
-/

public section

namespace SigmaModel.DriftTorusMatch

open FormalBoundsEstimates

noncomputable def tensorConstant : ℝ :=
  2*(1+derivativeConstant 6/(1/200))^6

theorem tensorConstant_pos : 0 < tensorConstant := by
  unfold tensorConstant
  have := derivativeConstant_nonneg 6
  positivity

variable {X : Type} [Fintype X] [DecidableEq X] {d m j : ℕ}

/-- The field-independent constant drops out of each positive-order
inserted derivative. -/
theorem tensor_bound_of_values {f g : (X → Amb d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hF : ∀ x v, ParameterCurve 6 (fun t : ℝ => f (x+t • v)))
    (hG : ∀ x v, ParameterCurve 6 (fun t : ℝ => g (x+t • v)))
    {B c : ℝ} (hB : 0 ≤ B) (hb : ∀ v, ‖v‖ ≤ 1/4 → |f v-g v-c| ≤ B)
    (hm : 0 < m) (hm' : m ≤ 6) (hj : j ≤ 2)
    (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    |j.factorial*(driftDerivative f I w-driftDerivative g I w)| ≤ tensorConstant*B := by
  let F (v : X → Amb d) := f v-g v-c
  have hF' : ContDiff ℝ (⊤ : ℕ∞) F := (hf.sub hg).sub contDiff_const
  have hc (x v : X → Amb d) : ParameterCurve 6 (fun t : ℝ => F (x+t • v)) :=
    curve_sub (curve_sub (hF x v) (hG x v)) (curve_const c 6)
  have hnorm (i : Fin m) : ‖(Pi.single (I i) (w i) : X → Amb d)‖ ≤ 1 := by
    rw [Pi.norm_single]
    exact hw i
  have hr : ‖(0 : X → Amb d)‖+(m:ℝ)*(1/200)*6 ≤ 1/4 := by
    have hm'' : (m:ℝ) ≤ 6 := by exact_mod_cast hm'
    norm_num
    linarith
  have hh := polynomial_derivative_bound (D := 6) hF' hc (δ := 1/200)
    (by norm_num) hb 0 (fun i => Pi.single (I i) (w i)) hnorm hr
  change |driftDerivative F I w| ≤ _ at hh
  have hf' : ContDiffAt ℝ m f 0 := hf.contDiffAt.of_le (by exact_mod_cast le_top)
  have hg' : ContDiffAt ℝ m g 0 := hg.contDiffAt.of_le (by exact_mod_cast le_top)
  unfold F at hh
  rw [derivative_sub (hf'.sub hg') contDiffAt_const,
    derivative_sub hf' hg',derivative_const hm.ne',sub_zero] at hh
  let D := derivativeConstant 6/(1/200)
  have hD : 0 ≤ D := div_nonneg (derivativeConstant_nonneg 6) (by norm_num)
  have hp : D^m ≤ (1+D)^6 :=
    (pow_le_pow_left₀ hD (by linarith : D ≤ 1+D) m).trans
      (pow_le_pow_right₀ (by linarith) hm')
  have hj' : (j.factorial:ℝ) ≤ 2 := by interval_cases j <;> norm_num
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ))]
  calc
    _ ≤ (j.factorial:ℝ)*(D^m*B) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ 2*((1+D)^6*B) :=
      mul_le_mul hj' (mul_le_mul_of_nonneg_right hp hB) (by positivity) (by norm_num)
    _ = tensorConstant*B := by unfold tensorConstant D; ring

end SigmaModel.DriftTorusMatch
