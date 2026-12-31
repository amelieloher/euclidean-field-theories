module

public import SigmaModel.Defs.Lift.One

/-!
Normal-coordinate invariance of the finite scalar inverse used by
LiftVelocityExpansion (L3877, L4011–L4013, L4036–L4040).
-/

public section

namespace SigmaModel.LiftVelocity

open Bg
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem coordDeriv_shift (f : (I → ℝ) → ℝ) (v : I → ℝ)
    (h : ∀ z, f (z + v) = f z) (z : I → ℝ) (i : I) :
    coordDeriv i f (z + v) = coordDeriv i f z := by
  have hf : (fun y => f (y + v)) = f := funext h
  unfold coordDeriv
  rw [← fderiv_comp_add_right, hf]

private theorem gaussianG0_shift (P : Matrix I I ℝ) (m v : I → ℝ)
    (f : (I → ℝ) → ℝ) (h : ∀ (t : ℝ) z, f (z + t • v) = f z)
    (t : ℝ) (z : I → ℝ) (i : I) :
    gaussianG0 P m f (z + t • v) i = gaussianG0 P m f z i := by
  unfold gaussianG0
  congr 1
  funext θ
  congr 1
  funext ζ
  have he : gaussianAngle m (z + t • v) ζ θ =
      gaussianAngle m z ζ θ + (Real.cos θ * t) • v := by
    ext j
    simp [gaussianAngle]
    ring
  rw [he, h]

/-- A scalar finite Gaussian inverse is invariant along any direction ignored by its
source and perturbation, without requiring a block diagonal covariance. -/
theorem spinInverse_shift (P : Matrix I I ℝ) (m v : I → ℝ)
    (W f : (I → ℝ) → ℝ)
    (hW : ∀ (t : ℝ) z, W (z + t • v) = W z)
    (hf : ∀ (t : ℝ) z, f (z + t • v) = f z) (J : ℕ)
    (t : ℝ) (z : I → ℝ) :
    spinInverse P m W f J (z + t • v) = spinInverse P m W f J z := by
  have hi (k : ℕ) : ∀ (a : ℝ) y,
      ((spinInverseStep P m W)^[k] f) (y + a • v) =
        ((spinInverseStep P m W)^[k] f) y := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      intro a y
      simp only [Function.iterate_succ_apply']
      simp only [spinInverseStep]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [coordDeriv_shift W (a • v) (hW a), gaussianG0_shift P m v _ ih]
  funext i
  unfold spinInverse
  apply Finset.sum_congr rfl
  intro k _
  exact gaussianG0_shift P m v _ (hi k) t z i

end SigmaModel.LiftVelocity
