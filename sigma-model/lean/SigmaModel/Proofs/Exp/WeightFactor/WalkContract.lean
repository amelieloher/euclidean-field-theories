module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkDomain
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport

/-! # Specialized contraction domain for the finite matrix readouts (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical
open scoped Matrix Matrix.Norms.Operator

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The restricted-window and elementary-walk envelopes bound the operator norm of either
insertion matrix. -/
theorem walk_contraction (X : StepOn 𝕜 n G G') (s : StepState n G G') (R : Finset G')
    (K : ℝ) (p : ℕ) (hK : 1 ≤ K) (x : X.freeIn s R) :
    let U := Matrix.of fun i j : X.freeIn s R =>
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 i j
    let abs := fun (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) =>
      Matrix.of fun i j => |D i j| * Real.exp (X.T.dist i j / K)
    let A := abs (X.walkA s R)
    let C := abs (X.walkC s R)
    let V := abs U
    let eps := K * Real.exp (-(X.M : ℝ) / K)
    let a := K * X.big^p * X.u^2
    let h := fun k : ℕ => V^k*A
    let N := fun k : ℕ => Matrix.of fun i j : X.freeIn s R =>
      (h k) i j / 2 * ‖(X.walkT s R i : Amb n) - X.walkT s R j‖^2
    IsUnit (1+U) → a+K*eps ≤ 1/8 → (∀ i j, Summable fun k => (h k) i j) →
    (∀ i, ∑ j, (C*N 0) i j ≤ a) →
    (∀ k : ℕ, 1 ≤ k → ∀ i, ∑ j, (C*N k) i j ≤ K*eps^k) →
    ∀ residual : Bool,
      ‖X.walkC s R * chordMat (if residual then X.walkH s R else X.walkA s R)
        (X.walkT s R)‖ ≤ 1/4 := by
  intro U abs A C V eps a h N hunit hsmall hs hzero hpos residual
  have hentry (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) (i j : X.freeIn s R) :
      |D i j| ≤ abs D i j :=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (div_nonneg (ObsEnergy.dist_nonneg X.T i j) (by linarith)))
  have H := contraction_of_envelopes (X.walkA s R) (X.walkC s R) U A C V
    (X.walkT s R) x residual hunit (hentry _) (hentry _)
    (fun i j => by simpa only [abs_neg] using hentry U i j)
    hK (by dsimp [eps]; positivity) hsmall hs hzero hpos
  exact H

end SigmaModel.WeightFactor
