module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating a scalar expectation

Differentiation under the expectation, direction by direction, as used for `n_t` in (2.4) and
(2.5).
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace KPZ.Foundations.SemigroupDerivative

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω}

/-- Integration on each direction gives a bounded linear functional. -/
@[expose] public def integrateDirections (D : Ω → E →L[ℝ] ℝ)
    (hi : ∀ a, Integrable (fun ω => D ω a) P) (B : Ω → ℝ)
    (hB : Integrable B P) (hb : ∀ᵐ ω ∂P, ‖D ω‖ ≤ B ω) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∫ ω, D ω a ∂P
      map_add' := fun a b => by
        simp only [map_add, integral_add (hi a) (hi b)]
      map_smul' := fun c a => by
        simp only [map_smul, integral_smul, RingHom.id_apply] }
    (∫ ω, B ω ∂P) (fun a => by
      calc
        ‖∫ ω, D ω a ∂P‖ ≤ ∫ ω, ‖D ω a‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, B ω * ‖a‖ ∂P := by
          apply integral_mono_ae (hi a).norm (hB.mul_const _)
          filter_upwards [hb] with ω hω
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
        _ = (∫ ω, B ω ∂P) * ‖a‖ := integral_mul_const _ _)

/-- The integrated functional evaluates to the mean of the directional derivatives. -/
public theorem integrateDirections_apply {D : Ω → E →L[ℝ] ℝ}
    {hi : ∀ a, Integrable (fun ω => D ω a) P} {B : Ω → ℝ}
    {hB : Integrable B P} {hb : ∀ᵐ ω ∂P, ‖D ω‖ ≤ B ω} (a : E) :
    integrateDirections D hi B hB hb a = ∫ ω, D ω a ∂P := rfl

/-- An integrable bound on the sample derivatives, uniform on the unit ball around `x`, allows
differentiation under the expectation. -/
public theorem hasFDerivAt_integrateDirections {u : E → Ω → ℝ} {D : E → Ω → E →L[ℝ] ℝ}
    (x : E) (hu : ∀ y, Integrable (u y) P) (hi : ∀ a, Integrable (fun ω => D x ω a) P)
    (B : Ω → ℝ) (hB : Integrable B P)
    (hd : ∀ᵐ ω ∂P, ∀ y, HasFDerivAt (fun z => u z ω) (D y ω) y)
    (hb : ∀ᵐ ω ∂P, ∀ y ∈ Metric.ball x 1, ‖D y ω‖ ≤ B ω) :
    HasFDerivAt (fun y => ∫ ω, u y ω ∂P)
      (integrateDirections (D x) hi B hB
        (hb.mono fun _ h => h x (Metric.mem_ball_self zero_lt_one))) x := by
  let L := integrateDirections (D x) hi B hB
    (hb.mono fun _ h => h x (Metric.mem_ball_self zero_lt_one))
  change HasFDerivAt _ L x
  rw [hasFDerivAt_iff_tendsto]
  let R := fun y ω => ‖y - x‖⁻¹ * ‖u y ω - u x ω - D x ω (y - x)‖
  have hR : Tendsto (fun y => ∫ ω, R y ω ∂P) (𝓝 x) (𝓝 0) := by
    have hz : (∫ _ : Ω, (0 : ℝ) ∂P) = 0 := integral_zero Ω ℝ
    rw [← hz]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun ω => 2 * B ω)
    · exact Eventually.of_forall fun y =>
        (((hu y).sub (hu x)).sub (hi (y - x))).norm.aestronglyMeasurable.const_mul _
    · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      filter_upwards [hd, hb] with ω hωd hωb
      have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
      have h₁ : ‖u y ω - u x ω‖ ≤ B ω * ‖y - x‖ :=
        (convex_ball x 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ => (hωd z).hasFDerivWithinAt) hωb hx hy
      have h₂ : ‖D x ω (y - x)‖ ≤ B ω * ‖y - x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hωb x hx) (norm_nonneg _))
      have hBp : 0 ≤ B ω := (norm_nonneg _).trans (hωb x hx)
      have hRpos : 0 ≤ R y ω := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
      rw [Real.norm_of_nonneg hRpos]
      by_cases he : y = x
      · subst y
        simpa [R] using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hBp
      have hp : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      calc
        R y ω ≤ ‖y - x‖⁻¹ * (B ω * ‖y - x‖ + B ω * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
            (inv_nonneg.mpr hp.le)
        _ = 2 * B ω := by
          field_simp
          ring
    · exact hB.const_mul _
    · exact hd.mono fun ω hω => hasFDerivAt_iff_tendsto.mp (hω x)
  apply squeeze_zero' (Eventually.of_forall fun y =>
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ hR
  apply Eventually.of_forall
  intro y
  have heq : (∫ ω, u y ω ∂P) - (∫ ω, u x ω ∂P) - L (y - x) =
      ∫ ω, u y ω - u x ω - D x ω (y - x) ∂P := by
    rw [show L (y - x) = ∫ ω, D x ω (y - x) ∂P from integrateDirections_apply _]
    exact ((integral_sub ((hu y).sub (hu x)) (hi (y - x))).trans (by
      exact congrArg (fun r : ℝ => r - ∫ ω, D x ω (y - x) ∂P) (integral_sub (hu y) (hu x)))).symm
  rw [heq]
  rw [show (∫ ω, R y ω ∂P) =
    ‖y - x‖⁻¹ * ∫ ω, ‖u y ω - u x ω - D x ω (y - x)‖ ∂P from integral_const_mul _ _]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr (norm_nonneg _))

end KPZ.Foundations.SemigroupDerivative
