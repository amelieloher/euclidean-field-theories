module

public import SigmaModel.Statements.Drift.MapMatching
import SigmaModel.Proofs.Drift.PlaneMap.Closed.DriftPlaneMap
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.MapFolding.PeriodInput
import SigmaModel.Proofs.Drift.OneStep.FirstHessianData
import SigmaModel.Proofs.Drift.FoldingJets.FiniteBounds
import SigmaModel.Proofs.Drift.FoldingJets.PlaneJets
import SigmaModel.Proofs.Drift.FoldingJets.TensorStructure

/-!
# Output jet rates for the formal trajectory, L2302 and L2410–L2416

The map output has a fixed positive rate independent of the input strip
when the latter is sufficiently small and the block side sufficiently large.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftMapMatching

open DriftMapRegularity DriftMapFold DriftFoldingJets DriftMapOneStepBounds

private theorem evaluated_isotropic {d : ℕ} (T : DriftSeries d Lattice)
    (hF : ∀ j, IsDriftIsotropic (T.F j)) (hG : IsDriftIsotropic T.G) (t : ℝ) :
    IsDriftIsotropic (T.eval t).F ∧ IsDriftIsotropic (T.eval t).G := by
  refine ⟨?_, hG⟩
  intro R I w
  simp only [DriftSeries.eval]
  exact Finset.sum_congr rfl fun i _ => congrArg (t ^ i.val * ·) (hF i R I w)

/-- The positive scalar neighbourhood and isotropic input tensors give
a plane map on a two-sided interval. -/
theorem plane_path {d L : ℕ} [NeZero L] {φ : ℝ → ℝ} {F : FormClass} {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε)
    (hPlane : ∀ (κ : Lattice → ℝ) (T : DriftTensors d Lattice) (t : ℝ),
      IsDriftScalar F h ε κ → T.K = convKer κ →
      IsDriftTensor h T.F → IsDriftTensor h T.G →
      IsDriftIsotropic T.F → IsDriftIsotropic T.G →
      ∃ M : DriftTensors d Lattice, IsDriftPlaneMap φ L T t M ∧
        IsDriftIsotropic M.F ∧ IsDriftIsotropic M.G)
    {κ : Lattice → ℝ} (hκ : IsForm F κ) (T : DriftSeries d Lattice)
    (hK : T.K 0 = convKer κ) (hT : IsDriftJetLocal h T)
    (hF : ∀ j, IsDriftIsotropic (T.F j)) (hG : IsDriftIsotropic T.G) :
    ∃ (M : ℝ → DriftTensors d Lattice) (δ : ℝ), 0 < δ ∧ ∀ t, |t| < δ →
      IsDriftPlaneMap φ L (T.eval t) t (M t) ∧ IsDriftIsotropic (M t).F ∧
        IsDriftIsotropic (M t).G := by
  classical
  let B := (driftSeriesNorm h T ⟨0,0,0⟩).toReal+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hN : driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (seriesNorm_finite_of_local hh hT)).ge.trans
      (ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))
  let r := min 1 (ε / (2*B))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have h (t : ℝ) (ht : |t| < r) :
      ∃ M : DriftTensors d Lattice, IsDriftPlaneMap φ L (T.eval t) t M ∧
        IsDriftIsotropic M.F ∧ IsDriftIsotropic M.G := by
    have ht₁ := ht.le.trans (min_le_left _ _)
    have htε := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      (ht.le.trans (min_le_right _ _))
    obtain ⟨k, hk, hk'⟩ := eval_scalar_neighbourhood_signed (ε := ε) T hh.le hB.le hκ hK hT hN
      ht₁ (by simpa only [mul_comm |t| (2*B)] using htε)
    obtain ⟨hF',hG',_,_⟩ := eval_local_tensor_bounds_signed T hB.le ht₁ hT hN
    exact hPlane k (T.eval t) t hk' hk hF' hG' (evaluated_isotropic T hF hG t).1
      (evaluated_isotropic T hF hG t).2
  let M (t : ℝ) := if ht : |t| < r then (h t ht).choose else ⟨0,0,0⟩
  exact ⟨M,r,hr,fun t ht => by simpa only [M, dite_eq_left ht] using (h t ht).choose_spec⟩

end SigmaModel.DriftMapMatching
