module

public import YMFlow.M2.Proofs.GaussAverage.Tail
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.SUChart.SUChart04

/-!
# l.gaussaverage, helper: the variances of the coordinates of a Gaussian field

For a centred Gaussian field `X` on `ℤ⁴` with `E|X_e|² ≤ D`, the law is a probability, each coordinate has
variance `Γ((f,a),(f,a)) ≤ D`, and the coordinates have the Gaussian tails `2 e^{-s²/(2D)}`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The variance of a coordinate is at most the second moment of the field. -/
theorem var_le {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hZ : IsCentredGaussianField P Z Γ) {D : ℝ}
    (hD : 0 ≤ D) (h2 : ∀ e, ∫⁻ ω, ‖Z ω e‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal D) (f : Link ℤ) (a : LieIdx N) :
    Γ (f, a) (f, a) ≤ D := by
  set g := fun ω => inner ℝ (lieBasis N a) (Z ω f)
  have hg : Measurable g :=
    (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply f).comp hZ.1)
  set w := (Γ (f, a) (f, a)).toNNReal
  have hw : (w : ℝ) = ∫ y, y ^ 2 ∂(gaussianReal 0 w) := by
    rw [← variance_id_gaussianReal (μ := 0) (v := w), variance_eq_integral measurable_id.aemeasurable]
    simp
  rw [← Lib.Gaussian.map_coord hZ f a, integral_map hg.aemeasurable (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (by fun_prop)] at hw
  have hle : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ENNReal.ofReal D := by
    refine (lintegral_mono fun ω => ?_).trans (h2 f)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |g ω| ≤ ‖Z ω f‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Lib.SUChart.norm_lieBasis, one_mul]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have : (w : ℝ) ≤ D := by
    rw [hw]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (ENNReal.toReal_ofReal hD).le
  exact (Real.le_coe_toNNReal _).trans this

/-- **The Gaussian tails** of the coordinates, with any variance bound `V`. -/
theorem tail_of_var {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hZ : IsCentredGaussianField P Z Γ) {V : ℝ}
    (hV : 0 < V) (hv : ∀ f a, Γ (f, a) (f, a) ≤ V) :
    ∀ f a (s : ℝ), 0 ≤ s →
      P {ω | s < |inner ℝ (lieBasis N a) (Z ω f)|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V)))) := by
  intro f a s hs
  rw [Lib.Gaussian.coord_tail_eq hZ f a s]
  exact Lib.Gaussian.gauss_tail (hv f a) hV hs

end YMFlow.M2.Proofs.GaussAverage
