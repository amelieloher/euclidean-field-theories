module

public import YMFlow.M2.Statements.Linear
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Series.Series02

/-!
# Entrywise norms, `|h(k)|²`, `Π(k)`, `K̂₀`

Copied from M2 `Proofs/LiftAll/Bound.lean` (not imported; namespace changed), with `mnorm_ct`
(M1 `Proofs/Fluctuation/MN.lean`) and the comparison of `|h|²` with `|k|²`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

/-! ## Entrywise norms of `4 × 4` matrices -/

/-! ## `h(k)`, `|h(k)|²`, `Π(k)`, `K̂₀` -/

theorem kEuc_sq_le_hsq {k : Dir → ℝ} (hk : k ∈ kbox) : kEuc k ^ 2 ≤ Real.pi ^ 2 / 4 * hsq k := by
  rw [Lib.Misc.kEuc_sq]; exact Lib.Series.sumsq_le_hsq hk

theorem kEuc4_le_hsq2 {k : Dir → ℝ} (hk : k ∈ kbox) :
    kEuc k ^ 4 ≤ (Real.pi ^ 2 / 4) ^ 2 * hsq k ^ 2 := by
  have h := kEuc_sq_le_hsq hk
  have h0 : 0 ≤ kEuc k ^ 2 := sq_nonneg _
  calc kEuc k ^ 4 = (kEuc k ^ 2) ^ 2 := by ring
    _ ≤ (Real.pi ^ 2 / 4 * hsq k) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by ring

theorem hsq2_le_kEuc4 (k : Dir → ℝ) : hsq k ^ 2 ≤ kEuc k ^ 4 := by
  have h := Lib.Misc.hsq_le_kEuc k
  have h0 : 0 ≤ hsq k := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  calc hsq k ^ 2 ≤ (kEuc k ^ 2) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by ring

end YMFlow.M2.Proofs.ScalingAll
