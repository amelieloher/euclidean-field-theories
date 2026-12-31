module

public import SigmaModel.Proofs.Spin.Prediction.Predictor

/-!
# Bounded auxiliary expectations
L3302 and L3537. The auxiliary measure has mass at most one, so a
pointwise bounded spin test has a bounded prediction.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg MeasureTheory
open scoped Matrix

theorem predictOn_bound {L r n l : ℕ} [NeZero L] {S S' : Finset Lattice}
    (D : SpinAuxiliary L r n) (grid : StepGrid) (o : Lattice) (Y : S')
    (f : (S → Amb n) → Tensor n l) (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ q : Config S n, ‖f (ambientConfig q)‖ ≤ A)
    (V : Config S' n) :
    ‖D.predictOn grid o Y f V‖ ≤ A := by
  classical
  let X := spinAux L r
  let V' : Config (X.Grp 1) n := fun y =>
    if h : grid.index o + (X.per 1).lift y ∈ S' then V ⟨_, h⟩ else V Y
  let μ := spinChartLaw (spinCovCoords n D.ops.cov) (D.mean V') (D.potential grid V')
  let q : ((X.Grp 0 × Fin n) → ℝ) → Config S n := fun z x =>
    spinChartReadAmbient (SpinAuxiliary.pole (L := L) (r := r) V')
      (spinNoise D.b) D.σ z ((X.per 0).proj (x.1 - grid.mat *ᵥ grid.index o))
  have : IsZeroOrProbabilityMeasure μ := by dsimp [μ, spinChartLaw]; infer_instance
  change ‖∫ z, f (ambientConfig (q z)) ∂μ‖ ≤ A
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := A)
    (ae_of_all μ fun z => hbound (q z))
  have hmass : μ.real Set.univ ≤ 1 := by
    rcases eq_zero_or_isProbabilityMeasure μ with hμ | hμ
    · simp [hμ]
    · simp
  exact h.trans (mul_le_of_le_one_right hA hmass)

end SigmaModel.SpinPredictionBounds
