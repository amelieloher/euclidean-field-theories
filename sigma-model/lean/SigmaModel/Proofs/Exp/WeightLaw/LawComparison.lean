module

public import SigmaModel.Proofs.Exp.WeightLaw.RegularEntries
public import SigmaModel.Proofs.Exp.WeightLaw.CovarianceSpectrum
public import SigmaModel.Proofs.Exp.WeightLaw.StepTables
public import SigmaModel.Proofs.Exp.WeightLaw.RowDifference
public import SigmaModel.Proofs.Exp.TransferBound.StepChart

/-! Common-law coefficient estimates, L7073–7085. -/

public section

namespace SigmaModel.WeightLaw

open Matrix DensityTransferBound Classical
open scoped Matrix Matrix.Norms.Elementwise

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- All finite-region coefficients needed for the law calculation. -/
structure LawComparison (X Y : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) (I : Finset G) (K γ e : ℝ) : Prop where
  free : X.free B m = I
  entries : RegionalEntries X K
  entries' : RegionalEntries Y K
  root : ∀ a b, ‖X.ker.root a b-Y.ker.root a b‖ ≤ e
  root' : ∀ a b, ‖X.ker.root' a b-Y.ker.root' a b‖ ≤ e
  isoM : ∀ a b, ‖X.ker.isoM a b-Y.ker.isoM a b‖ ≤ e
  row : ∀ a b, ‖X.rowK a b-Y.rowK a b‖ ≤ e
  free' : Y.free B m = I
  cov : ∀ i j : I, ‖X.covK B m i j‖ ≤ K
  cov' : ∀ i j : I, ‖Y.covK B m i j‖ ≤ K
  cov_diff : ∀ i j : I, ‖X.covK B m i j-Y.covK B m i j‖ ≤ e
  psd : ∀ h : I ⊆ X.free B m, (marginalCov X B m I h-γ • 1).PosSemidef
  psd' : ∀ h : I ⊆ Y.free B m, (marginalCov Y B m I h-γ • 1).PosSemidef
  pos : (X.matC B m).PosSemidef
  pos' : (Y.matC B m).PosSemidef

/-- Window estimates in finite matrix form. -/
theorem window_matrix_bounds (X : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) (I : Finset G)
    (γ C : ℝ) (hγ : 0 ≤ γ)
    (hbound : ∀ x y, |X.covK B m x y| ≤ C)
    (hquad : ∀ f : G → ℝ, γ*∑ x ∈ X.free B m, f x^2 ≤
      ∑ x ∈ X.free B m, ∑ y ∈ X.free B m, f x*X.covK B m x y*f y) :
    (X.matC B m).PosSemidef ∧
    (∀ i j : X.free B m, ‖X.matC B m i j‖ ≤ C) ∧
    ∀ h : I ⊆ X.free B m, (marginalCov X B m I h-γ • 1).PosSemidef := by
  have h := covariance_spectral_lower (X.free B m) X.prec X.T.dist X.range γ hquad
  change (X.matC B m-γ • 1).PosSemidef at h
  have h₁ : (γ • (1 : Matrix (X.free B m) (X.free B m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hγ
  refine ⟨?_,?_,?_⟩
  · convert h.add h₁ using 1
    abel
  · intro i j
    exact hbound i j
  · intro hI
    have hh := h.submatrix (freeEmbedding X B m I hI)
    rw [Matrix.submatrix_sub,Matrix.submatrix_smul] at hh
    change (marginalCov X B m I hI - γ •
      (1 : Matrix (X.free B m) (X.free B m) ℝ).submatrix
        (freeEmbedding X B m I hI) (freeEmbedding X B m I hI)).PosSemidef at hh
    rw [Matrix.submatrix_one _ (freeEmbedding X B m I hI).injective] at hh
    exact hh

end SigmaModel.WeightLaw

