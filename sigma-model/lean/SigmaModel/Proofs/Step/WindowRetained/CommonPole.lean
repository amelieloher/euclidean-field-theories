module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Exp.TransferBound.Chart
public import SigmaModel.Proofs.Exp.SquareTangent.Jets

/-! Common-pole graph coordinates for LowWindowRetainedBound, L2036–L2038. -/

public section

namespace SigmaModel.WindowRetained

/-- The physical output at every retained site is exactly its graph expression in the
common pole, with the leg from the formal evaluation. -/
theorem common_graph_read {n : ℕ} (X : StepData) (Y z : Lattice)
    (V : Config Lattice n) (Z : Lattice → Amb n) (hg : X.eps ≠ 0)
    (hz : z ∈ Periods.plane.ball X.M' Y)
    (h : 0 ≤ inner ℝ (V Y : Amb n) (V z : Amb n)) :
    (V z : Amb n) =
      √(1 - X.eps ^ 2 * ‖X.legs Y V Z (.out z)‖ ^ 2) • (V Y : Amb n) +
        X.eps • X.legs Y V Z (.out z) := by
  classical
  let e := V Y
  let q := V z
  let v := X.legs Y V Z (.out z)
  have hv : X.eps • v = tang (e : Amb n) (q : Amb n) := by
    simp [v, StepData.legs, legValue, hz, smul_smul, hg, e, q]
  have hnorm : ‖tang (e : Amb n) (q : Amb n)‖ ^ 2 = X.eps ^ 2 * ‖v‖ ^ 2 := by
    rw [← hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hb : ‖tang (e : Amb n) (q : Amb n)‖ ≤ 1 := by
    simpa using ExpSquareTangent.norm_tang_le e (q : Amb n)
  have he := DensityTransferBound.chartSpin_tang e q h
  have hc := congrArg Subtype.val he
  rw [chartSpin, dite_eq_left hb] at hc
  change √(1 - ‖tang (e : Amb n) (q : Amb n)‖ ^ 2) • (e : Amb n) +
    tang (e : Amb n) (q : Amb n) = (q : Amb n) at hc
  rw [hnorm, ← hv] at hc
  exact hc.symm

end SigmaModel.WindowRetained
