module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8b.BareDerivative
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S8b.Zstep.CovarianceFactors
import Phi44.Proofs.S8b.Zstep.GaussianMoments
import Phi44.Proofs.S8b.Zstep.HessianMove
import Phi44.Proofs.S8b.Zstep.RelativeCovariance

/-! # The reference-law coupling for the averaged Hessian (paper line 2241) -/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Phi44.Proofs

private theorem zstep_stdGaussian_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * Aᵀ) := by
  let L := toEuclideanCLM (𝕜 := ℝ) A
  change (stdGaussian (EuclideanSpace ℝ ι)).map L = _
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian,
      integral_id_multivariateGaussian, map_zero]
  · have hA : (A * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
    ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id L, covarianceBilin_stdGaussian, innerSL_apply_apply ℝ,
      L.adjoint_inner_left, covarianceBilin_multivariateGaussian hA, ← inner_toEuclideanCLM]
    have hadj : L.adjoint = toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (map_star toEuclideanCLM A).symm
    rw [hadj, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]

private theorem zstep_gaussian_real_sq (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) ∧
      (∫ x, x ^ 2 ∂gaussianReal 0 v) = v := by
  have hi := (memLp_two_iff_integrable_sq (μ := gaussianReal 0 v) (f := id) (by fun_prop)).1
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 v))
  have he := variance_eq_integral (μ := gaussianReal 0 v) (X := id) (by fun_prop)
  rw [variance_id_gaussianReal, show (gaussianReal 0 v)[(id : ℝ → ℝ)] = (0 : ℝ) from integral_id_gaussianReal] at he
  exact ⟨hi, by simpa only [id_eq, sub_zero] using he.symm⟩

/-- Moving between two reference stiffnesses changes the averaged Hessian by
the stiffness difference times the third-derivative envelope. The variance
bound for the shared Gaussian draws follows from relative covariance order. -/
public theorem zstep_refLaw_hessian_move (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    {t a c r E V : ℝ} (ht : 0 < t) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hc : c ∈ Set.Icc (1 / 2 : ℝ) 2) (hac : a ≤ c) (hr : 0 < r) (hE : 0 ≤ E)
    (hV₀ : 0 ≤ V)
    (hVa : ∀ u, refCov b m N a t u u ≤ V) (hVc : ∀ u, refCov b m N c t u u ≤ V)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ 3 H) (h₃ : DerivBound r 3 H E)
    (x y : TorusSite N)
    (hiX : Integrable (fun φ => hessian H φ x y) (refLaw b m N a t))
    (hiY : Integrable (fun φ => hessian H φ x y) (refLaw b m N c t)) :
    |refAvgHessian b m N c t H x y - refAvgHessian b m N a t H x y| ≤
      E * (c - a) * (4 * V + 2 * Real.exp (2 * V)) *
        ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 * env r 1 ![x, y] := by
  rcases hac.eq_or_lt with rfl | hac
  · simp
  let q := 1 + 2 * (c - a)
  let A := refCov b m N a t
  let B := refCov b m N c t
  have hA : A.PosDef := ((referenceMatricesPosDef N).2 b m a t
    (lt_of_lt_of_le (by norm_num) ha.1) ht).2
  have hB : B.PosDef := ((referenceMatricesPosDef N).2 b m c t
    (lt_of_lt_of_le (by norm_num) hc.1) ht).2
  have hq : 1 ≤ q := by dsimp [q]; linarith
  obtain ⟨S, T, hSS, hTT, hΔ⟩ := zstep_covariance_factors hA hB hq
    (zstep_reference_covariance_order b N m ht ha hac.le).1
    (zstep_reference_covariance_order b N m ht ha hac.le).2
  let Ω := EuclideanSpace ℝ (TorusSite N)
  let μ := stdGaussian Ω
  let Z (M : Matrix (TorusSite N) (TorusSite N) ℝ) (ξ : Ω) : TorusField N :=
    WithLp.ofLp (toEuclideanCLM (𝕜 := ℝ) M ξ)
  have hZ (M : Matrix (TorusSite N) (TorusSite N) ℝ) : Measurable (Z M) := by
    dsimp [Z, Ω]
    fun_prop
  have hMap (M : Matrix (TorusSite N) (TorusSite N) ℝ) :
      μ.map (Z M) = (multivariateGaussian 0 (M * Mᵀ)).map WithLp.ofLp := by
    change μ.map (WithLp.ofLp ∘ toEuclideanCLM (𝕜 := ℝ) M) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), zstep_stdGaussian_linear]
  have hXm : MeasurePreserving (Z S) μ (refLaw b m N a t) := ⟨hZ S, by rw [hMap, hSS]; rfl⟩
  have hYm : MeasurePreserving (Z T) μ (refLaw b m N c t) := ⟨hZ T, by rw [hMap, hTT]; rfl⟩
  have hsec (M : Matrix (TorusSite N) (TorusSite N) ℝ) (u : TorusSite N) :
      Integrable (fun ξ => (Z M ξ u) ^ 2) μ ∧ (∫ ξ, (Z M ξ u) ^ 2 ∂μ) = (M * Mᵀ) u u := by
    have hP : (M * Mᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose M
    have hL : MeasurePreserving (fun ξ => Z M ξ u) μ (gaussianReal 0 ((M * Mᵀ) u u).toNNReal) := by
      refine ⟨by fun_prop, ?_⟩
      change μ.map ((fun φ : TorusField N => φ u) ∘ Z M) = _
      rw [← Measure.map_map (by fun_prop) (hZ M), hMap, Measure.map_map (by fun_prop) (by fun_prop)]
      exact (measurePreserving_eval_multivariateGaussian (μ := 0) (i := u) hP).map_eq
    obtain ⟨hi, he⟩ := zstep_gaussian_real_sq ((M * Mᵀ) u u).toNNReal
    refine ⟨hL.integrable_comp_of_integrable hi, ?_⟩
    rw [← Real.coe_toNNReal _ hP.diag_nonneg, ← he, ← hL.map_eq,
      integral_map (f := fun x : ℝ => x ^ 2) hL.measurable.aemeasurable (by fun_prop)]
  have hdiff (u : TorusSite N) (ξ : Ω) : Z T ξ u - Z S ξ u = Z (T - S) ξ u := by
    simp only [Z, ofLp_toEuclideanCLM, Matrix.sub_mulVec, Pi.sub_apply]
  have hinc (u : TorusSite N) : Integrable (fun ξ => (Z T ξ u - Z S ξ u) ^ 2) μ ∧
      (∫ ξ, (Z T ξ u - Z S ξ u) ^ 2 ∂μ) ≤ 4 * V * (c - a) ^ 2 := by
    simp_rw [hdiff]
    refine ⟨(hsec (T - S) u).1, ?_⟩
    rw [(hsec (T - S) u).2]
    have hdiag : 0 ≤ (((q - 1) ^ 2 • A) - (T - S) * (T - S)ᵀ) u u :=
      (Matrix.le_iff.mp hΔ).diag_nonneg
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
    refine (sub_nonneg.mp hdiag).trans ?_
    have h := mul_le_mul_of_nonneg_left (hVa u) (sq_nonneg (q - 1))
    dsimp [q, A] at h ⊢
    nlinarith only [h]
  have hExpX (u : TorusSite N) : Integrable (fun ξ => Real.exp (2 * |Z S ξ u|)) μ ∧
      (∫ ξ, Real.exp (2 * |Z S ξ u|) ∂μ) ≤ 2 * Real.exp (2 * V) := by
    obtain ⟨hi, he⟩ := zstep_refLaw_site_exp_abs (q := 2) hA u (hVa u)
    exact ⟨hXm.integrable_comp_of_integrable hi, by
      rw [← integral_map (f := fun φ : TorusField N => Real.exp (2 * |φ u|))
        hXm.measurable.aemeasurable (hXm.map_eq ▸ hi.1), hXm.map_eq]
      rw [show 2 * V = V * 2 ^ 2 / 2 by ring]
      exact he⟩
  have hExpY (u : TorusSite N) : Integrable (fun ξ => Real.exp (2 * |Z T ξ u|)) μ ∧
      (∫ ξ, Real.exp (2 * |Z T ξ u|) ∂μ) ≤ 2 * Real.exp (2 * V) := by
    obtain ⟨hi, he⟩ := zstep_refLaw_site_exp_abs (q := 2) hB u (hVc u)
    exact ⟨hYm.integrable_comp_of_integrable hi, by
      rw [← integral_map (f := fun φ : TorusField N => Real.exp (2 * |φ u|))
        hYm.measurable.aemeasurable (hYm.map_eq ▸ hi.1), hYm.map_eq]
      rw [show 2 * V = V * 2 ^ 2 / 2 by ring]
      exact he⟩
  have h := zstep_coupled_hessian_move (hZ S) (hZ T) (sub_pos.mpr hac) hr hE
    (by positivity) hinc hExpX hExpY hH h₃ x y
    (hXm.integrable_comp_of_integrable hiX) (hYm.integrable_comp_of_integrable hiY)
  have hmX : AEStronglyMeasurable (fun φ => hessian H φ x y) (refLaw b m N a t) := hiX.1
  have hmY : AEStronglyMeasurable (fun φ => hessian H φ x y) (refLaw b m N c t) := hiY.1
  rw [refAvgHessian, refAvgHessian, Matrix.of_apply, Matrix.of_apply,
    ← hXm.map_eq, ← hYm.map_eq, integral_map hYm.measurable.aemeasurable (hYm.map_eq ▸ hmY),
    integral_map hXm.measurable.aemeasurable (hXm.map_eq ▸ hmX)]
  exact h

end Phi44.Proofs
