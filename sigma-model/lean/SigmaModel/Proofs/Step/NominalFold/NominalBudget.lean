module

public import SigmaModel.Proofs.Step.NominalFold.BallBudget
public import SigmaModel.Proofs.Step.NominalFold.Decomposition

/-! Tested bound for the constant and energy in the nominal family (L2073, L2090). -/

public section

namespace SigmaModel.Restoration

/-- The scalar and energy contribute additively to the tested nominal budget. -/
theorem nominal_nonpoly_tested {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} (R : Restoration 𝕜 n)
    (d c : 𝕜) {s N : ℝ} (hs : 0 ≤ s) (hM : 0 < R.M)
    (hL : R.energyRaw.IsLocal Periods.plane r R.u)
    (hN : R.energyRaw.NormLe Periods.plane r R.M R.u s N) :
    let F := R.nominal d c - R.polyRaw ((R.b : 𝕜) + c)
    F.IsLocal Periods.plane r R.u ∧
      F.NormLe Periods.plane r R.M R.u s (Real.exp (2 * s) * ‖d‖ + ‖c‖ * N) := by
  dsimp only
  rw [R.nominal_sub_poly d c]
  refine TermFamily.addTestedBounds ?_ (TermFamily.const_mul_tested hL hN c)
  convert (TermFamily.ball_constant_tested (n := n) (r := r)
    Periods.plane hM R.u s hs d) using 2 <;>
    funext o Q E V <;>
    by_cases h : Q = Periods.plane.ball R.M o ∧ E = Periods.plane.bondsIn (Periods.plane.ball R.M o)
      <;> simp [h]

end SigmaModel.Restoration
