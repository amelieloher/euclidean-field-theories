module

public import SigmaModel.Proofs.Drift.MapContraction.OrdinaryDecay
public import SigmaModel.Proofs.Drift.MapContraction.TensorDecay
public import SigmaModel.Proofs.Drift.MapContraction.Uniqueness
import SigmaModel.Proofs.Obs.Fold.LaplaceForm
import SigmaModel.Proofs.Obs.FreeStep.Proof
import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# DriftMapContraction, L2375–L2422

The triangular comparison bounds the six chart coefficients. The scalar
increments agree with those of the ordinary formal Step tower by the
normalization in L2285–L2286 and L2304–L2308.
-/

public section

open scoped ENNReal

namespace SigmaModel

theorem DriftMapContraction.proof_of
    (hOne : DriftMapOneStepBounds.Stmt) (hMap : DriftFormalMap.Stmt)
    (hBox : FormalBox.Stmt) (hTriangle : DriftTriangularDecay.Stmt)
    (hCov : Covariance.Stmt) (hIso : Isometry.Stmt) (hContract : FreeDifferenceContract.Stmt)
    (hInverse : InverseFormDifference.Stmt) (hCovDiff : CovarianceDifference.Stmt) :
    DriftMapContraction.Stmt := by
  intro d hd φ hφ F
  obtain ⟨h₁, hh₁, hTensor⟩ := DriftMapContraction.tensor_bounds hOne d hd φ hφ F
  obtain ⟨h₂, hh₂, hScalar⟩ := DriftMapContraction.ordinary_scalar_decay GridInstances.proof
    LaplaceForm.proof FreeStep.proof hCov hIso hContract hInverse hCovDiff hBox hTriangle
    hMap d hd φ hφ
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun h hh hle => ?_⟩
  obtain ⟨L₁, hTensor⟩ := hTensor h hh (hle.trans (min_le_left _ _))
  obtain ⟨L₂, hScalar⟩ := hScalar h hh (hle.trans (min_le_right _ _))
  refine ⟨max L₁ L₂, fun L _ hL hDy => ?_⟩
  obtain ⟨B, D, hB, hD, hTensor⟩ := hTensor L ((le_max_left _ _).trans hL) hDy
  obtain ⟨κ', a', U, N, β, η, E, hκ', ha', hU, hN, hE, hScalar⟩ :=
    hScalar L ((le_max_right _ _).trans hL) hDy
  let C := B + D + E
  refine ⟨C, 3 / 4, by dsimp [C]; positivity, by norm_num, by norm_num, ?_⟩
  intro κ C₀ a T M α ζ hκ ha hF hFree hM hT i
  have htd := hTensor κ C₀ a T M α ζ hκ ha hF hFree hM hT i
  obtain ⟨hα, hζ⟩ := DriftMapContraction.trajectory_scalars_unique (by omega : 0 < d) hh
    hM hN hT hU (hκ.trans hκ'.symm) (ha.trans ha'.symm)
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  refine ⟨htd.1.trans (ENNReal.ofReal_le_ofReal hBC),
    htd.2.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact mul_le_mul hDC (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      (by dsimp [C]; positivity)
  · rw [hα, hζ]
    exact (hScalar i).trans (mul_le_mul_of_nonneg_right hEC (by positivity))

end SigmaModel
