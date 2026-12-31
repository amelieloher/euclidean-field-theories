module

public import SigmaModel.Proofs.Drift.MicroscopicMoments.Moments
public import SigmaModel.Statements.Drift.ColourVariance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # DriftColour, L2537–2569

Sum the orthogonal Wick variances and subtract the circle contribution.
-/

public section

open MeasureTheory

namespace SigmaModel

private theorem microB_eq (hW : DriftWickDecomposition.Stmt) (d s : ℕ) [NeZero s]
    (hd : 1 ≤ d) (hs : 3 ≤ s) :
    driftMicroB d s = (∫ z, driftMicroL₂ z ∂driftMicroscopicGaussian d s) +
      (∫ z, (driftMicroChaos₂ z) ^ 2 ∂driftMicroscopicGaussian d s) / 2 +
      driftMicroFourthVariance d s := by
  obtain ⟨hdec, h₂, h₄, h₂₄, hzero⟩ := hW d s hd hs
  have he (z : Site s s × Fin d → ℝ) :
      (driftMicroL₁ z - driftMicroA d s) ^ 2 =
        ((driftMicroChaos₂ z) ^ 2 + (driftMicroChaos₄ z) ^ 2) +
          2 * (driftMicroChaos₂ z * driftMicroChaos₄ z) := by
    rw [hdec]
    ring
  unfold driftMicroB driftMicroFourthVariance
  dsimp only
  simp_rw [he]
  have hsum : Integrable (fun z => (driftMicroChaos₂ z) ^ 2 + (driftMicroChaos₄ z) ^ 2)
      (driftMicroscopicGaussian d s) := h₂.add h₄
  rw [integral_add hsum (h₂₄.const_mul 2), integral_add h₂ h₄,
    integral_const_mul, hzero]
  ring

theorem DriftColour.proof_of (hW : DriftWickDecomposition.Stmt)
    (hQ : DriftQuadraticVariance.Stmt) (hC : DriftQuarticColour.Stmt) : DriftColour.Stmt := by
  intro d s _ hd hs
  dsimp only
  have h₁d : 1 ≤ d := by omega
  have hM₁ := (DriftMicroscopicMoments.proof 1 s le_rfl hs).2
  have hMd := (DriftMicroscopicMoments.proof d s h₁d hs).2
  have hQ₁ := hQ 1 s le_rfl hs
  have hQd := hQ d s h₁d hs
  have hCd := hC d s hd hs
  dsimp only at hM₁ hMd hQ₁ hQd hCd
  rw [microB_eq hW d s h₁d hs, microB_eq hW 1 s le_rfl hs,
    hMd, hM₁, hQd, hQ₁]
  rw [sub_eq_iff_eq_add.mp hCd]
  norm_num only [Nat.cast_one]
  have hv : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hr : (s : ℝ) ^ 2 * driftEdgeVariance s = ((s : ℝ) ^ 2 - 1) / 2 := by
    unfold driftEdgeVariance
    field_simp
  linear_combination -(d : ℝ) * (d - 1) * Bg.torusGreen (0 : Site s s) ^ 2 * hr

end SigmaModel
