module

public import KPZ.Statements.Foundations.GeneralAnalysis

/-!
# Scalar cases and shifts of the potential

Shift a bounded potential and its form constant by the same amount.
At zero particles the space is a singleton and the form is tested on the constant one.
For positive particle count, write a time step as two free half steps around a
potential multiplier. Bessel's inequality for the Gaussian coordinates bounds
the squared gradient after a free half step by the loss of square norm.
Apply the form estimate to compact approximations of that free average.
The resulting quadratic form controls the symmetric step on L².
Each drifted half step adds a measure-preserving translation.
Iterate the norm estimate and pass from sampled path integrals to the bridge integral.
The norm estimate in Step 3 of the proof of Lemma 8.4 uses the square of this bound.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.FormBound

/-- Adding a constant to the potential multiplies the kernel by its time exponential. -/
public theorem kernel_add_const {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) {K : ℝ} (hK : ∀ x, |V x| ≤ K) (c : ℝ)
    (α : Fin n → Plane) (t : ℝ) (x y : Fin n → Plane) :
    feynmanKacKernel (fun z => V z + c) α t x y =
      ENNReal.ofReal (Real.exp (c * t)) * feynmanKacKernel V α t x y := by
  have shift (X : Fin n → Path) :
      (∫ r in (0 : ℝ)..t, V (fun i => X i r) + c) =
        (∫ r in (0 : ℝ)..t, V (fun i => X i r)) + c * t := by
    have hm : Measurable (fun r : ℝ => V (fun i => X i r)) :=
      hV.comp (Measurable.of_eval fun i => (X i).continuous.measurable)
    have hi : IntervalIntegrable (fun r : ℝ => V (fun i => X i r)) volume 0 t := by
      rw [intervalIntegrable_iff]
      exact Measure.integrableOn_of_bounded (M := K) (by simp) hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => by simpa using hK (fun i => X i r))
    rw [intervalIntegral.integral_add hi intervalIntegrable_const]
    simp [mul_comm]
  unfold feynmanKacKernel
  simp_rw [shift, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  ac_rfl

end KPZ.Foundations.FormBound
