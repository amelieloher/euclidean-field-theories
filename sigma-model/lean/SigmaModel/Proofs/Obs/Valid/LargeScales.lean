module

public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Proofs.Obs.Valid.ScaleBounds
public import SigmaModel.Proofs.Obs.Valid.ScaleRatios
public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales
import Mathlib.Tactic.Ring

/-! LargeScales, L1016–L1030, L1090–L1102 and L1306–L1311. -/

public section

open Filter

namespace SigmaModel

theorem LargeScales.proof : LargeScales.Stmt := by
  intro s
  refine ⟨max 8 (2 * (s : ℝ) + 1), fun P hP => ?_⟩
  refine ⟨2 * (s : ℝ) + 1 + P * s, fun D hD n L hn hL K hK => ?_⟩
  let γ := stiffGamma n L
  have hγ : 0 ≤ γ := ExpReferenceWindows.gamma_nonneg hn (by omega)
  have hP0 : 0 ≤ P := by linarith [le_max_left (8 : ℝ) (2 * (s : ℝ) + 1)]
  obtain ⟨Hr, hr⟩ := eventually_atTop.mp (ObsValid.adjacent_scales hγ hP0 hK)
  obtain ⟨Hs, hs⟩ := eventually_atTop.mp (ObsValid.scalar_bounds s hP hD hK)
  refine ⟨max K (max Hr Hs), fun H hH => ?_⟩
  have hbase := (le_max_left _ _).trans hH
  have hge (k : ℕ) : H ≤ stepH n L H k :=
    le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))
  have hinc (k : ℕ) : stepH n L H (k + 1) = stepH n L H k + γ := by
    simp only [stepH, γ, Nat.cast_succ]
    ring
  have ratios (k : ℕ) := hr _ ((le_max_left _ _).trans ((le_max_right _ _).trans
    (hH.trans (hge k))))
  have sizes (k : ℕ) := hs _ ((le_max_right _ _).trans ((le_max_right _ _).trans
    (hH.trans (hge k))))
  refine ⟨hbase, fun k => (sizes k).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hinc]
    exact (ratios k).1
  · intro k
    simpa only [stepM, hinc] using (ratios k).2.1
  · intro k
    simpa only [stepU, stepP, hinc] using (ratios k).2.2
  · intro k
    exact (sizes k).2.1
  · intro k
    exact (sizes k).2.2.1
  · intro k
    exact (sizes k).2.2.2.1
  · intro k
    exact (sizes k).2.2.2.2.1
  · intro k
    exact (sizes k).2.2.2.2.2.1
  · intro k
    exact (sizes k).2.2.2.2.2.2.1
  · intro k
    exact (sizes k).2.2.2.2.2.2.2.1
  · intro k
    exact (sizes k).2.2.2.2.2.2.2.2

end SigmaModel
