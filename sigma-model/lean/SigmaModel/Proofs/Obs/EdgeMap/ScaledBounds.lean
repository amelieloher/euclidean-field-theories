module

public import SigmaModel.Proofs.Obs.EdgeMap.Data
public import SigmaModel.Proofs.Obs.EdgeMap.Bounds
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Weighted bounds of the fine and coarse edge multipliers (L960–L973). -/

public section

namespace SigmaModel.ObsEdgeMap

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- The fine convolution retains its coefficient bound when measured in coarse units. -/
theorem Input.fine_lift_scaled (H : Input A F c B) {a : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1) / H.g.side)
      a (edgeKer H.β) B B := by
  have hs : (1 : ℝ) ≤ H.g.side := by exact_mod_cast H.grid.lawful.side_pos
  have h (e f : EdgeOf Lattice) :
      a * (euclNorm (e.1-f.1) / H.g.side) ≤ c * euclNorm (e.1-f.1) + 0 := by
    have he : euclNorm (e.1-f.1) / H.g.side ≤ euclNorm (e.1-f.1) :=
      div_le_self (Real.sqrt_nonneg _) hs
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_left he ha).trans
      (mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg _))
  simpa only [Real.exp_zero, one_mul] using kernelLe_weight h (lift_kernel_bound H.lift.bound)

/-- The coarse lifted gradient has bounded weighted rows and columns. -/
theorem Input.coarse_weighted (H : Input A F c B) {a : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hB : 0 ≤ B) :
    KernelLe (fun e : EdgeOf Lattice => fun y => euclNorm (e.1-y)) a H.coarse
      (B * (2 * Real.exp a)) (B * (4 * Real.exp a)) := by
  have hβ :
      KernelLe (fun e f : EdgeOf Lattice => Periods.plane.dist e.1 f.1) a
        (edgeKer H.β') B B := by
    have h (e f : EdgeOf Lattice) :
        a * Periods.plane.dist e.1 f.1 ≤ c * euclNorm (e.1-f.1) + 0 := by
      rw [plane_dist, euclNorm_sub_comm f.1 e.1, add_zero]
      exact mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg _)
    simpa only [Real.exp_zero, one_mul] using
      kernelLe_weight h (lift_kernel_bound H.lift'.bound)
  have hD := ObsEnergy.grad_bound Periods.plane ha
  have hh := ObsEnergy.weighted_mul Periods.plane Prod.fst Prod.fst id ha hB hB
    (by positivity) (by positivity) hβ hD
  have he : Periods.plane.step = unitStep := by funext i; rfl
  simpa only [Input.coarse, plane_dist, euclNorm_sub_comm, id_eq, he] using hh.2

end SigmaModel.ObsEdgeMap
