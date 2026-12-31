module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# The scalar mean and second moment of a corrector

The same coefficient at line 5294 controls the mean and
the centered variance needed at line 5319.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- The corrector mean is the reciprocal response coefficient
including the finite-volume term. The centered column belongs
to (L²) and has second moment at most one. -/
public theorem corrector_normalized_moment (hId : ResponseIdentities.Stmt)
    (hBridge : CorrectorResponseBridge.Stmt) {L : ℕ} [NeZero L]
    (mass g R : ℝ) (hg : 0 < g) (hR : 0 < R)
    (hμ : IsProbabilityMeasure (torusGibbs L mass g))
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hF : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    (N : TorusField L → TorusSite L → ℂ)
    (GN : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hN : IsCorrector (torusGibbs L mass g) mass g R N GN) :
    let μ := torusGibbs L mass g
    let a := responseCoeff μ (wave 0) (Z R)
    let J := (sqNorm μ (wave 0)).toReal⁻¹
    let m := (a + R ^ 2 * J)⁻¹
    0 < m ∧ m ≤ 1 ∧ ∀ x,
      (∫ φ, N φ x ∂μ) = (m : ℂ) ∧
        MemLp (fun φ => N φ x - (m : ℂ)) 2 μ ∧
        (sqNorm μ (fun φ => N φ x - (m : ℂ))).toReal ≤ 1 := by
  intro μ a J m
  have hh := (hId L mass g hg 0 A Z G hF R hR).2.2.2.1
  change A R = J + (R ^ 2)⁻¹ * a at hh
  have hCoeff : R ^ 2 * A R = a + R ^ 2 * J := by
    rw [hh, mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul, add_comm]
  obtain ⟨hα,hcol⟩ := hBridge L mass g hg R hR (A R) (Z R) (G R) (hF R hR) N GN hN
  rw [hCoeff] at hα hcol
  have hm₀ : 0 < m := inv_pos.mpr (zero_lt_one.trans_le hα)
  have hm₁ : m ≤ 1 := inv_le_one_of_one_le₀ hα
  refine ⟨hm₀,hm₁,fun x => ?_⟩
  have he : (∫ φ, N φ x ∂μ) = (m : ℂ) := (hcol x).2.1
  have hu : MemLp (fun φ => N φ x) 2 μ := (hN.2.2.1 x).1.1
  refine ⟨he, hu.sub (memLp_const _), ?_⟩
  have hV := complex_variance_eq_sub hu
  rw [he] at hV
  have hM : MemLp (fun φ => N φ x - (m : ℂ)) 2 μ := hu.sub (memLp_const _)
  calc
    _ = ∫ φ, ‖N φ x - (m : ℂ)‖ ^ 2 ∂μ := OneForm.sqNormReal hM
    _ = _ := hV
    _ ≤ _ := (sub_le_self _ (sq_nonneg _)).trans ((hcol x).2.2.trans hm₁)

end Phi44.Proofs.TwoGrad
