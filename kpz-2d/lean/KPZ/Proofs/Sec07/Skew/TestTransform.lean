module

public import KPZ.Proofs.Sec07.Covariance.TestTransform
import KPZ.Proofs.Sec07.Covariance.Spectrum
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! Regularity, support and transforms of all three test numerators,
for both coordinates and the radial test. -/

noncomputable section

open MeasureTheory Function
open scoped FourierTransform Convolution SchwartzMap Laplacian InnerProductSpace LineDeriv ContDiff

namespace KPZ.Skew

open Covariance (phase phase_norm angularTransform angularTransform_eq mollifierCompact)

private def dir (v : Plane) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x v

private theorem angularTransform_dir (v : Plane) {f : Plane → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (k : Plane) :
    angularTransform (dir v f) k = (⟪k, v⟫_ℝ : ℂ) * Complex.I * angularTransform f k := by
  let F := SchwartzMap.postcompCLM Complex.ofRealCLM (hc.toSchwartzMap hf)
  have hF (x : Plane) : F x = (f x : ℂ) := rfl
  have hdir (x : Plane) : (∂_{v} F) x = (dir v f x : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, show ⇑F = Complex.ofRealCLM ∘ f from funext hF,
      fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable (by simp) x)]
    rw [Complex.ofRealCLM.fderiv]
    rfl
  let z : Plane := (2 * Real.pi)⁻¹ • k
  change 𝓕 (fun x => (dir v f x : ℂ)) z = _
  rw [← funext hdir, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  rw [smul_eq_mul, Complex.real_smul, SchwartzMap.fourier_coe, funext hF]
  simp only [angularTransform, z, real_inner_smul_left, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [Real.pi_ne_zero]
  norm_num

private theorem test_eq_dir (η : Mollifier) (ψ : MatrixBump) (d : ℝ) (i : Fin 2) :
    directionalTestNumerator η ψ d i =
      dir (EuclideanSpace.basisFun (Fin 2) ℝ i) (rescale d η.autocorr ⋆ radialTestNumerator ψ) := by
  ext x
  rw [directionalTestNumerator, dir, ← inner_gradient_left, EuclideanSpace.inner_basisFun_real]

public theorem test_transform (η : Mollifier) (ψ : MatrixBump) {d : ℝ} (hd : 0 < d) (i : Fin 2) (k : Plane) :
    angularTransform (directionalTestNumerator η ψ d i) k =
      (k i : ℂ) * Complex.I * ((‖k‖ ^ 2 : ℝ) : ℂ) *
        (cosineTransform η (d • k) : ℂ) ^ 2 * (cosineTransform ψ.val k : ℂ) ^ 2 := by
  obtain ⟨hη, hηc⟩ := KPZ.Covariance.cutoff_regular η hd
  obtain ⟨hψ, hψc⟩ := KPZ.Covariance.radial_regular ψ
  obtain ⟨hs, hc⟩ := KPZ.Covariance.conv_regular hη hηc hψ hψc
  rw [test_eq_dir, angularTransform_dir _ hc hs, EuclideanSpace.inner_basisFun_real,
    KPZ.Covariance.angularTransform_conv (hη.continuous.integrable_of_hasCompactSupport hηc)
      (hψ.continuous.integrable_of_hasCompactSupport hψc),
    KPZ.Covariance.angularTransform_rescale _ hd, KPZ.Covariance.autocorr_transform,
      KPZ.Covariance.radial_transform]
  ring

end KPZ.Skew
