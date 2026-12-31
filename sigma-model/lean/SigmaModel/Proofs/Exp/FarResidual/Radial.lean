module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Statements.Bg.Gauss.Basic
import SigmaModel.Proofs.Bg.Gauss.Jets.Products
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The quadratic radial term in FarResidual (L1363–L1368 and L1386–L1395)

Each relative spin difference has a quadratic radial component in any nearby unit frame.
-/

public section

namespace SigmaModel.FarResidual

theorem radial_difference {n : ℕ} (e a b : Sph n) :
    inner ℝ (e : Amb n) ((a : Amb n) - b) =
      (‖(b : Amb n) - e‖ ^ 2 - ‖(a : Amb n) - e‖ ^ 2) / 2 := by
  rw [inner_sub_right, norm_sub_sq_real, norm_sub_sq_real]
  simp only [show ‖(a : Amb n)‖ = 1 by simp, show ‖(b : Amb n)‖ = 1 by simp,
    show ‖(e : Amb n)‖ = 1 by simp,
    real_inner_comm (a : Amb n) (e : Amb n), real_inner_comm (b : Amb n) (e : Amb n)]
  ring

end SigmaModel.FarResidual
