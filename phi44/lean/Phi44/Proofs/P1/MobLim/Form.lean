module

public import Phi44.Defs.P1b.Gradient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Splitting the gradient energy into its mean and fluctuations

The form identities in (e.BLparts) and the completion of the square in the
slow variable (Theorem E, paper lines 5021–5031).
-/

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Phi44.Proofs.MobLim

variable {μ : Measure Field} [IsProbabilityMeasure μ]

private theorem integrable_vector (V : VecL2 μ) : Integrable V μ :=
  (Lp.memLp V).integrable (by norm_num)

private theorem inner_const_mean (f : Ell2) (V : VecL2 μ) :
    ⟪Lp.const 2 μ f, V⟫_ℝ = ⟪f, meanGrad μ V⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, meanGrad, ← integral_inner (integrable_vector V)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ f] with x hx
  rw [hx, Function.const_apply]

/-- The expected value of a constant vector field for a probability law. -/
public theorem meanGrad_const (f : Ell2) : meanGrad μ (Lp.const 2 μ f) = f := by
  rw [meanGrad, integral_congr_ae (Lp.coeFn_const 2 μ f)]
  change (∫ _ : Field, f ∂μ) = f
  rw [integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private theorem meanGrad_sub (V W : VecL2 μ) : meanGrad μ (V - W) = meanGrad μ V - meanGrad μ W := by
  simp only [meanGrad]
  rw [integral_congr_ae (Lp.coeFn_sub V W)]
  exact integral_sub (integrable_vector V) (integrable_vector W)

private theorem const_add (f g : Ell2) : Lp.const 2 μ (f + g) = Lp.const 2 μ f + Lp.const 2 μ g :=
  (Lp.constₗ 2 μ ℝ).map_add f g

private theorem meanGrad_centredField (V : VecL2 μ) : meanGrad μ (centredField μ V) = 0 := by
  rw [centredField, meanGrad_sub, meanGrad_const, sub_self]

/-- Orthogonal decomposition into constant and mean-zero vector fields,
with the constant component shifted by the gradient of a linear observable. -/
public theorem gradient_sq_split (f : Ell2) (V : VecL2 μ) :
    ‖Lp.const 2 μ f + V‖ ^ 2 = ‖f + meanGrad μ V‖ ^ 2 + ‖centredField μ V‖ ^ 2 := by
  have he : Lp.const 2 μ f + V = Lp.const 2 μ (f + meanGrad μ V) + centredField μ V := by
    rw [const_add, centredField]
    abel
  rw [he, norm_add_sq_real, inner_const_mean, meanGrad_centredField, inner_zero_right,
    mul_zero, add_zero, Lp.norm_const 2 μ _ (by norm_num : (2 : ENNReal) ≠ 0)]
  simp [measureReal_def]

/-- If the mean-gradient resolvent sends a test vector y to the negative of
the mean gradient of the minimizing fluctuation, its stationary point gives
the global minimum of the shifted energy. The hypothesis on Ψ is its form equation. -/
public theorem slow_energy_isLeast {s : ℝ} (hs : 0 ≤ s) {f y : Ell2}
    {Ψ : L2 μ} {V : VecL2 μ}
    (hΨ : (Ψ, V) ∈ gradGraph μ) (hperp : Ψ ∈ (spinSpan μ).toSubmoduleᗮ)
    (hy : f + meanGrad μ V = y)
    (hform : ∀ (G : L2 μ) (W : VecL2 μ), (G, W) ∈ gradGraph μ →
      G ∈ (spinSpan μ).toSubmoduleᗮ →
      ⟪centredField μ V, centredField μ W⟫_ℝ + s * ⟪Ψ, G⟫_ℝ =
        -⟪y, meanGrad μ W⟫_ℝ) :
    IsLeast {e : ℝ | ∃ (G : L2 μ) (W : VecL2 μ), (G, W) ∈ gradGraph μ ∧
        G ∈ (spinSpan μ).toSubmoduleᗮ ∧
        e = ‖Lp.const 2 μ f + W‖ ^ 2 + s * ‖G‖ ^ 2} ⟪f, y⟫_ℝ := by
  have hval : ‖Lp.const 2 μ f + V‖ ^ 2 + s * ‖Ψ‖ ^ 2 = ⟪f, y⟫_ℝ := by
    have hh := hform Ψ V hΨ hperp
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
    have hy' := congrArg (fun z => ⟪y, z⟫_ℝ) hy
    simp only [inner_add_right, real_inner_self_eq_norm_sq] at hy'
    rw [gradient_sq_split, hy, real_inner_comm y f]
    linarith only [hh, hy']
  constructor
  · exact ⟨Ψ, V, hΨ, hperp, hval.symm⟩
  · rintro e ⟨G, W, hG, hGperp, rfl⟩
    have hdiff := (gradGraph μ).sub_mem hG hΨ
    have hdiffperp := (spinSpan μ).toSubmoduleᗮ.sub_mem hGperp hperp
    have hh := hform (G - Ψ) (W - V) hdiff hdiffperp
    have he : ‖Lp.const 2 μ f + W‖ ^ 2 + s * ‖G‖ ^ 2 =
        (‖Lp.const 2 μ f + V‖ ^ 2 + s * ‖Ψ‖ ^ 2) +
        (‖W - V‖ ^ 2 + s * ‖G - Ψ‖ ^ 2) := by
      have hG' : G = Ψ + (G - Ψ) := by abel
      have hE : Lp.const 2 μ f + W = (Lp.const 2 μ f + V) + (W - V) := by abel
      have hcross : ⟪Lp.const 2 μ f + V, W - V⟫_ℝ + s * ⟪Ψ, G - Ψ⟫_ℝ = 0 := by
        have hrep (X : VecL2 μ) :
            X = Lp.const 2 μ (meanGrad μ X) + centredField μ X := by
          rw [centredField]
          abel
        have hl : Lp.const 2 μ f + V = Lp.const 2 μ y + centredField μ V := by
          rw [← hy, const_add, centredField]
          abel
        have hz : ⟪centredField μ V, Lp.const 2 μ (meanGrad μ (W - V))⟫_ℝ = 0 := by
          rw [real_inner_comm, inner_const_mean, meanGrad_centredField, inner_zero_right]
        nth_rw 1 [hl]
        rw [inner_add_left, inner_const_mean]
        have hcenter : ⟪centredField μ V, W - V⟫_ℝ =
            ⟪centredField μ V, centredField μ (W - V)⟫_ℝ := by
          conv_lhs => rw [hrep (W - V), inner_add_right, hz, zero_add]
        rw [hcenter]
        linarith only [hh]
      rw [hE, norm_add_sq_real (Lp.const 2 μ f + V) (W - V)]
      have hgSq := norm_add_sq_real Ψ (G - Ψ)
      rw [← hG'] at hgSq
      rw [hgSq]
      linarith only [hcross]
    rw [he, hval]
    exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg hs (sq_nonneg _)))

end Phi44.Proofs.MobLim
