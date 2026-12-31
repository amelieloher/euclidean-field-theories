module

public import SigmaModel.Proofs.Spin.Contraction.UniformRowMass
public import SigmaModel.Proofs.Spin.Planar.Step
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure

/-!
# Planar row identities and absolute bounds of the realized step
L3491–L3494. The folded rows are compared with the actual planar
predictor and covariance at the same block translations.
-/

public section

namespace SigmaModel.SpinSource

open SpinContraction SpinPlanar ObsFold
open scoped Matrix

/-- The actual planar predictor has a uniform absolute row sum, and both
planar kernels are covariant under block translations. -/
theorem realized_planar_rows (hPred : Prediction.Stmt) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ B : ℝ, ∃ L₀ : ℕ, 0 < B ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (n : ℕ) (b c C : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      let g := ordinaryGrid φ L
      AbsBound O.pred ∧ (∀ x, ∑' y, |O.pred x y| ≤ B) ∧
      (∀ x Y Z, O.pred (x + g.mat *ᵥ Z) (Y + Z) = O.pred x Y) ∧
      ∀ x y Z, O.cov (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = O.cov x y := by
  obtain ⟨a, B, L₀, ha, hB, H⟩ := hPred A F
  refine ⟨B, L₀, hB, ?_⟩
  intro L _ hL n b c C σpoly C_L A₀ d D O hD g
  obtain ⟨_, _, _, _, K, i, κ, C₀, ε, ε', hg, _, hreal⟩ := hD
  have hO := hreal.1
  rw [hg] at hO
  have hpred : O.pred = g.pred C₀ := hO.step.2.1
  have hcov : O.cov = C₀ := hO.step.1
  have hreg := hO.grid
  have hprec := precision_abs hreg hO.form
  rw [hpred, hcov]
  refine ⟨SpinPlanar.pred_abs hreg hO.cov, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hK, hrow⟩ := (((H g hreg hL κ C₀ hO.form hO.cov).1 [] (by simp)).1 x)
    simp only [latticeDiff, List.length_nil, pow_zero, div_one] at hK hrow
    have hp (y : Lattice) : |g.pred C₀ x y| ≤
        Real.exp (a * (g.centreDist x y / g.side)) * ‖g.pred C₀ x y‖ := by
      rw [Real.norm_eq_abs]
      refine le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ?_)
      unfold StepGrid.centreDist
      positivity
    exact (Summable.tsum_le_tsum hp (hK.of_nonneg_of_le (fun _ => abs_nonneg _) hp) hK).trans hrow
  · intro x Y Z
    exact DriftSchur.prediction_translate hreg.lawful hprec hO.cov Z x Y
  · intro x y Z
    exact DriftSchur.covariance_translate hreg.lawful hprec hO.cov Z x y

end SigmaModel.SpinSource
