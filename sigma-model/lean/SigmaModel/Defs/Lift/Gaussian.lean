module

public import SigmaModel.Defs.Spin.Inverse
public import SigmaModel.Statements.Bg.Gauss2.GaussianHomotopy
public import SigmaModel.Statements.Bg.Lattice.InverseSqrtPolynomial

/-!
# The Gaussian inverse for the lift

e.lift.gauss, L3906–L3913; e.lift.series, L3933–L3948. The angle version uses
the common `Bg.gaussianG0` and `Bg.gaussianG1`. Its covariance is a polynomial
of the precision, so exact locality follows from Gaussian marginals.
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

universe u

noncomputable section

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The inverse-root polynomial is squared as a matrix. -/
def liftGaussianCov (s C : ℝ) (H : Matrix I I ℝ) : Matrix I I ℝ :=
  let R := Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ H
  R * R

/-- Gaussian mean from the linear part of the chart action. -/
def liftGaussianMean (P : Matrix I I ℝ) (linear : I → ℝ) : I → ℝ := -(P *ᵥ linear)

/-- One perturbation step on a vector. Only the local score of W enters this
step. The discrepancy between the polynomial covariance and the precision enters the error. -/
def liftInverseVectorStep (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (F : (I → ℝ) → I → ℝ) (z : I → ℝ) (j : I) : ℝ :=
  -(∑ i, Bg.coordDeriv i W z * Bg.gaussianG1 P m F z i j)

/-- Scalar-to-vector inverse, shared with Section 9. -/
abbrev liftInverseScalar := @spinInverse

/-- Vector-to-two-vector inverse. Ordered pairs have weight one half in the pairing. -/
def liftInverseVector (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (F : (I → ℝ) → I → ℝ) (J : ℕ) (z : I → ℝ) (i j : I) : ℝ :=
  ∑ h ∈ Finset.range (J + 1), Bg.gaussianG1 P m ((liftInverseVectorStep P m W)^[h] F) z i j

/-- The mean term in the scalar inverse identity. -/
def liftInverseMean {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (m : I → ℝ) (W f : (I → ℝ) → ℝ) (J : ℕ) : ℝ :=
  ∫ z, ∑ h ∈ Finset.range (J + 1), ((spinInverseStep P m W)^[h] f) z ∂Bg.gaussianCoords m P

end
end SigmaModel
