module

public import SigmaModel.Proofs.Spin.SameAncestor.PointReadout

/-! L3683–L3686 and L3727: identify the signed tangent variance in a
realized point estimate with the exact degree-one Gaussian form. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinContraction SpinSource
open scoped ENNReal

/-- Read the signed chart variance back in the original variables and
evaluate the leading tangent contraction. -/
theorem finish_point_variance {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') [IsProbabilityMeasure P.law]
    (hn : 2 ≤ n) (hσ : 0 < P.D.σ) (hclip : |spinNoise P.D.b| * (2*P.D.σ^20) ≤ 1/2)
    (hP : P.covariance.PosSemidef)
    (b C M δ : ℝ) (hb : P.D.b = b) (hC : 0 ≤ C)
    {U : Type} (s : Finset U) (a : U → ℝ) (p : U → S → ℝ) :
    let μ := gaussianCoords P.mean P.covariance
    let q := fun v => ∑ y ∈ s, a y * pushRow P.inLabel (p y) v
    let F := fun z => ∑ y ∈ s, a y • spinLinear 1 (p y) (ambientConfig (P.q z))
    let G := fun z => ∑ y ∈ s, a y •
      (spinLinear 1 (pushRow P.inLabel (p y))
        (ambientConfig (spinChartReadAmbient P.pole (spinNoise b) P.D.σ z)) -
          harmonic 1 (P.pole : Amb n))
    let H := fun z => fderiv ℝ (harmonic 1) (P.pole : Amb n)
      (spinProj P.pole (WithLp.toLp 2 (coordinateRow q z)))
    |spinContractedCovariance P.law G G-spinNoise b^2*spinContractedCovariance μ H H| ≤
      C*(spinNoise b^4*(2*δ)^2*(M*P.outputSize)^6+spinNoise b^5) →
    |spinContractedCovariance P.law F F-
      ((n : ℝ)-1)*spinNoise b^2*(∑ j, ∑ k, q j*P.D.ops.cov j k*q k)| ≤
        C*(4*M^6+1)*(spinNoise b^4*δ^2*P.outputSize^6+spinNoise b^5) := by
  intro μ q F G H he
  have hv := point_signed_variance_eq (l := 1) P hn hσ hclip s a p
  dsimp only at hv
  rw [hb] at hv
  have hlead := tangent_row_covariance hn P.pole P.D.ops.cov hP P.mean q
  change spinContractedCovariance μ H H =
    ((n : ℝ)-1)*(∑ j, ∑ k, q j*P.D.ops.cov j k*q k) at hlead
  rw [hlead] at he
  change |spinContractedCovariance P.law F F-((n : ℝ)-1)*spinNoise b^2*
    (∑ j, ∑ k, q j*P.D.ops.cov j k*q k)| ≤ _
  rw [hv]
  rw [mul_comm ((n : ℝ)-1) (spinNoise b^2)]
  rw [← mul_assoc] at he
  refine he.trans ?_
  have hg : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  nlinarith only [show 0 ≤ C*spinNoise b^4*δ^2*P.outputSize^6 by positivity,
    show 0 ≤ 4*C*M^6*spinNoise b^5 by positivity]

end SigmaModel.SpinSameAncestor
