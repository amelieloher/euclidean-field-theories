module

public import SigmaModel.Proofs.Drift.FoldedJets.ScaledFields
public import SigmaModel.Proofs.Drift.MeanDirection.Coordinates
public import SigmaModel.Proofs.Drift.FoldedJets.ParentGaussian
import SigmaModel.Proofs.Spin.Output.Graph

/-!
# Common-coordinate readout of a graph-chart sample, L2219–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open DriftMeanCoordinates

noncomputable section

theorem tail_scale {d : ℕ} (a : ℝ) (q : Amb (d+1)) :
    readTail (a • q) = a • readTail q := by
  ext i
  rfl

theorem tail_shift {d : ℕ} (a : ℝ) (q : Amb (d+1)) :
    readTail (DriftFoldedJets.pole d + a • q) = a • readTail q := by
  ext i
  simp [DriftFoldedJets.pole, readTail]

theorem read_tail_norm_le {d : ℕ} (q : Amb (d+1)) : ‖readTail q‖ ≤ ‖q‖ := by
  change ‖tail q‖ ≤ ‖q‖
  have h := norm_cons_sq (q 0) (tail q)
  rw [cons_tail] at h
  nlinarith [norm_nonneg q, norm_nonneg (tail q), sq_nonneg (q 0)]

theorem pole_inner {d : ℕ} (q : Amb (d+1)) :
    inner ℝ (DriftFoldedJets.pole d) q = q 0 := by
  exact inner_pole q

theorem chart_eq_of_unit {d : ℕ} (q : Amb (d+1)) (hq : ‖q‖ = 1) (hpos : 0 ≤ q 0) :
    q = driftChart (readTail q) := by
  have h : (q 0)^2 + ‖readTail q‖^2 = 1 := by
    change (q 0)^2 + ‖tail q‖^2 = 1
    rw [← norm_cons_sq, cons_tail, hq]
    norm_num
  have he : q 0 = Real.sqrt (1 - ‖readTail q‖^2) := by
    rw [← show (q 0)^2 = 1-‖readTail q‖^2 by linarith, Real.sqrt_sq hpos]
  ext i
  cases i using Fin.cases with
  | zero => exact he
  | succ i => rfl

theorem tang_pole_tail {d : ℕ} (q : Amb (d+1)) :
    tang (DriftFoldedJets.pole d) q = liftTail (readTail q) := by
  ext i
  unfold tang liftTail DriftFoldedJets.pole readTail
  rw [EuclideanSpace.inner_single_left]
  cases i using Fin.cases <;> simp

theorem graph_pole_eq {d : ℕ} (w : Amb (d+1))
    (hw : inner ℝ (DriftFoldedJets.pole d) w = 0) :
    Real.sqrt (1-‖w‖^2) • DriftFoldedJets.pole d + w = driftChart (readTail w) := by
  have hzero : w 0 = 0 := (pole_inner w).symm.trans hw
  have hnorm : ‖w‖^2 = ‖readTail w‖^2 := by
    rw [← cons_tail w, norm_cons_sq, hzero]
    simp [readTail, tail]
  rw [hnorm]
  ext i
  cases i using Fin.cases with
  | zero => simp [DriftFoldedJets.pole, driftChart, hzero]
  | succ i => simp [DriftFoldedJets.pole, driftChart, readTail]

end

end SigmaModel.DriftFoldedJets
