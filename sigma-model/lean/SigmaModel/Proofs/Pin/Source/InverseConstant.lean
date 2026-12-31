module

public import SigmaModel.Statements.Pin.Auxiliary
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-! PinInverseConstant, L4463–L4472: the first angle operation kills constants. -/

public section

open MeasureTheory

namespace SigmaModel

open Bg Bg.Homotopy

theorem PinInverseConstant.proof : PinInverseConstant.Stmt := by
  intro I _ _ P _ m W v J z i j
  have hc (v : I → ℝ) (z : I → ℝ) (i j : I) :
      gaussianG1 P m (fun _ => v) z i j = 0 := by
    have hi := (jets_integrable (jets_proj i) 0 P).mul_const (v j)
    have hj := (jets_integrable (jets_proj j) 0 P).mul_const (v i)
    have hm (k : I) (a : ℝ) : ∫ x, x k * a ∂gaussianCoords 0 P = 0 := by
      rw [integral_mul_const, integral_centered_coordinate, zero_mul]
    simp only [gaussianG1, wedgeCoeffs, integral_sub hi hj, hm,
      sub_self, mul_zero, integral_zero]
  have hs (v : I → ℝ) : liftInverseVectorStep P m W (fun _ => v) = (fun _ => 0) := by
    funext z j
    simp [liftInverseVectorStep, hc]
  have hit (k : ℕ) : (liftInverseVectorStep P m W)^[k + 1] (fun _ => v) = (fun _ => 0) := by
    induction k with
    | zero => simpa using hs v
    | succ k ih => rw [Function.iterate_succ_apply', ih, hs]
  unfold liftInverseVector
  apply Finset.sum_eq_zero
  intro k _
  cases k with
  | zero => exact hc v z i j
  | succ k => rw [hit k]; exact hc 0 z i j

end SigmaModel
