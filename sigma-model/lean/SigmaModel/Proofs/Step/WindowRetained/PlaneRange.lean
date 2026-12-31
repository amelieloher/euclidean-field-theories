module

public import SigmaModel.Proofs.Step.LowExpansion.PlaneKernel
public import SigmaModel.Statements.Exp.Prediction

/-! Finite range of the short precision and local covariance,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LowExpansionAux

theorem plane_precision_range {n : ℕ} (X₀ : StepData) (K : ℝ)
    (h : IsWindowPrecision ((X₀.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X₀.S.c₀) Periods.plane.dist K⁻¹ K K⁻¹ X₀.range) :
    let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
    ∀ x y, X.range < X.T.dist x y → X.prec x y = 0 := by
  intro X x y hxy
  by_contra hn
  exact (not_le_of_gt hxy) (h.range x y hn)

theorem regional_covariance_range {n : ℕ} (X : StepOn ℝ n Lattice Lattice)
    (B : Finset Lattice) (x y : Lattice) (h : X.range < X.T.dist x y) :
    X.covK B ∅ x y = 0 := by
  unfold StepOn.covK
  exact @windowCov_zero_of_far Lattice (Classical.decEq _) X.prec X.T.dist
    (X.free B ∅) X.range 0 x y (not_le_of_gt h)
    (by rw [Tools.dist_symm]; exact not_le_of_gt h)

end SigmaModel.WindowRetained
