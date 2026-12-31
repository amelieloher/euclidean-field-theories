module

public import SigmaModel.Statements.Bg.Gauss2.GaussInverse

/-!
# The explicit chart inverse

e.spin.flow (L3345–L3356). These are the finite sums from
`Bg.GaussianNeumannInverse`; the first term also has the affine derivative
envelope in `Bg.GaussianInverseEnvelope`.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- A correction of one more order in the score of the perturbation. -/
def spinInverseStep {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (m : I → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → ℝ) (z : I → ℝ) : ℝ :=
  -(∑ i, Bg.coordDeriv i W z * Bg.gaussianG0 P m f z i)

/-- Use the same field for the weak identity, its kernel bound and its projected estimate. -/
def spinInverse {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (m : I → ℝ) (W f : (I → ℝ) → ℝ) (J : ℕ) (z : I → ℝ) (i : I) : ℝ :=
  ∑ h ∈ Finset.range (J + 1), Bg.gaussianG0 P m ((spinInverseStep P m W)^[h] f) z i

/-- The envelope's matrix in `Bg.GaussianNeumannEnvelope`. -/
def spinInverseEnvelope {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (s : I → ℝ) (H : Matrix I I ℝ) : Matrix I I ℝ :=
  fun j k => (∑ i, H i j * |P i k|) +
    if j = k then ∑ i, s i * Real.sqrt (P i i) else 0

/-- The spatial weight of L3349, with sigma to the sixth power in the exponential. -/
def spinInverseWeight (α σ d : ℝ) : ℝ :=
  (1 + α * d) ^ 10 * Real.exp (α * d / σ ^ 6)

end

end SigmaModel
