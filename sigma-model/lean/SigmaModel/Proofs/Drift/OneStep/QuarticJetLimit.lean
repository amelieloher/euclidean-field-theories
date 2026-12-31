module

public import SigmaModel.Proofs.Drift.OneStep.MatchedJetLimit
import SigmaModel.Proofs.Drift.MapContraction.FoldLimit
import SigmaModel.Proofs.Drift.MapContraction.Norms

/-!
# Passing quartic time jets to plane entries

L2400–L2402 and L2430–L2440. Absolute convergence of the
time-jet fold and the winding error identify the limits on unit
external arguments, which are sufficient for the entry norm.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapContraction

theorem quartic_finite_jet_limit {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {T : DriftSeries d Lattice} {M : ℝ → DriftTensors d Lattice}
    {E c : ℝ} (hE : 0 ≤ E) (hc : 0 < c)
    (hJ : DriftMapJetBound φ L T M E c) (j : Fin 2)
    (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    Tendsto (fun s : ℕ => iteratedDeriv j.val (fun t =>
      driftSquareMap φ L (s + 3) (T.eval t) t 4
        ((squarePeriods s).proj ∘ I) w) 0) atTop
      (𝓝 ((driftMapTimeJet M j.val).F I w)) := by
  let R := driftMapTimeJet M j.val
  have hR : IsDriftTensor c R.F := hJ.2.1 j.val (by omega)
  have hs := summable_tensor_anchor hc hR (I 0) w
  let G (s : ℕ) := driftFoldTensor (squarePeriods s) R.F ((squarePeriods s).proj ∘ I) w
  have hG : Tendsto G atTop (𝓝 (R.F I w)) :=
    tendsto_square_foldTensor R.F hR.2.2 I w hs
  refine finite_jet_entry_limit hE hc hG fun s => ?_
  have hB := (hJ.2.2.2 (s + 3) (by omega)).2 4 (.inr (.inl rfl)) j.val j.isLt
  have hentry : ENNReal.ofReal |iteratedDeriv j.val (fun t =>
      driftSquareMap φ L (s + 3) (T.eval t) t 4
        ((squarePeriods s).proj ∘ I) w) 0 - G s| ≤
      ENNReal.ofReal (E * Real.exp (-c * (s + 3 : ℕ))) := by
    refine le_trans ?_ hB
    unfold driftTensorNorm
    refine le_iSup_of_le ((squarePeriods s).proj ∘ I) (le_iSup_of_le w
      (le_iSup_of_le hw ?_))
    simp [G, R, squarePeriods, DriftTensors.entry, DriftTensors.fold]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hentry

end SigmaModel.DriftMapOneStepBounds
