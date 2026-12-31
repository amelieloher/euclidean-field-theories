module

public import SigmaModel.Statements.Count.Intrinsic
public import SigmaModel.Proofs.Drift.FiniteSide.HessianAlgebra
public import SigmaModel.Proofs.Drift.FiniteSide.SquareWeights

/-! Origin-row Hessian reading in angle coordinates (L334–L337, L6944). -/

public section

namespace SigmaModel.CountIntrinsicSmooth

open Classical Filter DriftFiniteSide
open scoped Topology

/-- A smooth local angle formula computes the origin row of the stiffness moment. -/
theorem countMoment_eq_row_of_eventuallyEq {n w : ℕ} [NeZero w] {e v : Amb n}
    (h : IsFrame e v) (f : Config (Site w w) n → ℝ)
    {g : (Site w w → ℝ) → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (he : (fun θ => f (fun z => tilt h (θ z))) =ᶠ[𝓝 0] g) :
    countMoment h f = -(1 / 4) * ∑ x : Site w w, sqNorm x *
      angleHessian g (Pi.single 0 1) (Pi.single x 1) := by
  let F (θ : Site w w → ℝ) := f (fun z => tilt h (θ z))
  have hs : ContDiffAt ℝ 2 F 0 := hg.congr_of_eventuallyEq he
  unfold countMoment
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst x
    simp [sqNorm_zero]
  rw [← angleHessian_eventuallyEq he, ← mixed_deriv_eq_angleHessian hs]
  congr 1
  congr 1
  funext s
  congr 1
  funext t
  unfold F
  congr 1
  funext y
  by_cases hy : y = 0
  · subst y
    simp [twoTilt, Ne.symm hx]
  by_cases hyx : y = x
  · subst y
    simp [twoTilt, hx]
  · simp [twoTilt, hy, hyx]

end SigmaModel.CountIntrinsicSmooth
