module

public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Cost.AngleTensor.PredictionData
public import SigmaModel.Proofs.Point.Square.Square
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Mass.MeanChord.Admitted

/-! Inputs for PointPredictDyadic, L7602–L7615 and L7629.
The regular edge construction is adapted from this repository's
earlier development. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.PointDyadic

theorem regular_steps (Agrid : ℕ → ℝ) (F : FormClass) :
    ∃ (c₀ c Cst : ℝ) (L₀ : ℕ), 0 < c₀ ∧ 0 < c ∧ 0 < Cst ∧
      ∀ (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ) (G : ℕ → Lattice → Lattice → ℝ),
        (∀ i, (g i).IsRegular Agrid ∧ L₀ ≤ (g i).side) →
        (∀ i, IsForm F (κ i)) → κ 0 = laplaceForm → IsFreeTower g κ G →
        ∃ (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
          ∀ i, (O i).IsRegularStep (g i) Agrid F c₀ c Cst (κ i) (G i) (ε i) (ε (i + 1)) := by
  obtain ⟨c₀, c, Cst, L₀, root, step, hc₀, _, hc, hCst, hroot, hzero, hstep, _, _⟩ :=
    Isometry.proof Agrid F
  refine ⟨c₀, c, Cst, L₀, hc₀, hc, hCst, fun g κ G hg hκ hκ₀ hG => ?_⟩
  refine ⟨fun i => step (decide (i = 0)) (g i) (κ i) (G i), levelRoot c₀ root κ, ?_⟩
  intro i
  have hnext : IsForm F ((g i).nextForm (G i)) := hG.next i ▸ hκ (i + 1)
  obtain ⟨hform, hexact, hbound, hcovariant, _⟩ :=
    hstep (g i) (decide (i = 0)) (κ i) (G i) (hg i).1 (hg i).2
      (hκ i) hnext (hG.cov i) (fun hi => (of_decide_eq_true hi : i = 0) ▸ hκ₀)
  have hε : (levelRoot c₀ root κ i).IsRoot (κ i) c₀ c Cst := by
    by_cases hi : i = 0
    · subst i
      simpa [levelRoot, hκ₀] using hzero
    · simpa [levelRoot, hi] using (hroot _ (hκ i)).1
  have hεnext : (levelRoot c₀ root κ (i + 1)).IsRoot ((g i).nextForm (G i)) c₀ c Cst := by
    simpa [levelRoot, ← hG.next i] using (hroot _ (hκ (i + 1))).1
  refine ⟨(hg i).1, hκ i, hnext, hG.cov i, hε, hεnext, ?_, hexact, hbound, hcovariant⟩
  simpa [levelRoot, ← hG.next i] using hform

theorem moments_accuracy {n l k j : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A M M' β : ℝ} {p : ℝ≥0}
    {X : TorusChain} {D : SpinPredictionData n l g b k}
    (h : SpinPredictionMoments C B j β p M' A X D) (hM : M ≤ M')
    (hA : 0 ≤ A) (hk : k ≤ j) (hb : ∀ i ≤ j, 1 ≤ b i) (hB : ∀ i ≤ j, 1 ≤ B i) :
    SpinPredictionMoments C B j β p M A X D := by
  intro m hm x
  have hi : k + m ≤ j := by omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h m hm x
  refine ⟨h₁, h₂, h₃, fun hlt => (h₄ hlt).mono ?_, h₅.mono ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hb _ hi) (by linarith)) hA
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hB _ hi) (by linarith)) hA

end SigmaModel.PointDyadic
