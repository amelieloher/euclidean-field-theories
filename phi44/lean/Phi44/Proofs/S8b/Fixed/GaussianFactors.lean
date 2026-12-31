module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S8b.Fixed.GaussianMove
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Phi44.Proofs.S8b.Zstep.GaussianMoments

/-! Transporting reference averages to the common standard Gaussian
using rectangular covariance factors, as at paper line 2436. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Phi44.Proofs.Fixed

private noncomputable def factorMap {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] (A : Matrix ι κ ℝ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  A.toEuclideanLin.toContinuousLinearMap

private theorem factorMap_mul_adjoint {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    (factorMap A).comp (factorMap A).adjoint = toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ) := by
  apply ContinuousLinearMap.coe_injective
  change (factorMap A).toLinearMap.comp (factorMap A).adjoint.toLinearMap =
    (toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)).toLinearMap
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, ← ContinuousLinearMap.adjoint_toLinearMap]
  change A.toEuclideanLin.comp A.toEuclideanLin.adjoint = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.toLpLin_mul_same]

private theorem stdGaussian_factorMap {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (factorMap A) =
      multivariateGaussian 0 (A * Aᵀ) := by
  let L := factorMap A
  change (stdGaussian (EuclideanSpace ℝ κ)).map L = _
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian,
      integral_id_multivariateGaussian, map_zero]
  · have hA : (A * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id L, covarianceBilin_stdGaussian, innerSL_apply_apply ℝ,
      L.adjoint_inner_left, covarianceBilin_multivariateGaussian hA, ← inner_toEuclideanCLM,
      ← ContinuousLinearMap.comp_apply, factorMap_mul_adjoint]

private theorem gaussian_real_second_moment (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) ∧
      (∫ x, x ^ 2 ∂gaussianReal 0 v) = v := by
  have hi := (memLp_two_iff_integrable_sq (μ := gaussianReal 0 v) (f := id) (by fun_prop)).1
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 v))
  have he := variance_eq_integral (μ := gaussianReal 0 v) (X := id) (by fun_prop)
  rw [variance_id_gaussianReal, show (gaussianReal 0 v)[(id : ℝ → ℝ)] = (0 : ℝ) from integral_id_gaussianReal] at he
  exact ⟨hi, by simpa only [id_eq, sub_zero] using he.symm⟩

/-- A bound on the diagonal covariance of the coupled increment gives the
change of each averaged derivative with one additional localized field derivative. -/
public theorem refAvgDeriv_move_of_factors {b N : ℕ} [NeZero b] [NeZero N]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {m k : ℕ} {ν ν' t t' r E V D d : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hA : (refCov b m N ν t).PosDef) (hB : (refCov b m N ν' t').PosDef)
    (hVa : ∀ u, refCov b m N ν t u u ≤ V) (hVb : ∀ u, refCov b m N ν' t' u u ≤ V)
    (S T : Matrix (TorusSite N) κ ℝ)
    (hS : S * Sᵀ = refCov b m N ν t) (hT : T * Tᵀ = refCov b m N ν' t')
    (hΔ : ∀ u, ((T - S) * (T - S)ᵀ) u u ≤ D * d ^ 2)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ (k + 1 : ℕ) H) (hjet : DerivBound r (k + 1) H E)
    (xs : Fin k → TorusSite N)
    (hiX : Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N ν t))
    (hiY : Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N ν' t')) :
    |refAvgDeriv b m N ν' t' k H xs - refAvgDeriv b m N ν t k H xs| ≤
      E * d * (D + 2 * Real.exp (2 * V)) *
        ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 * env r 1 xs := by
  let Ω := EuclideanSpace ℝ κ
  let μ := stdGaussian Ω
  let Z (M : Matrix (TorusSite N) κ ℝ) (ξ : Ω) : TorusField N :=
    WithLp.ofLp (factorMap M ξ)
  have hZ (M : Matrix (TorusSite N) κ ℝ) : Measurable (Z M) := by
    dsimp [Z, Ω]
    fun_prop
  have hMap (M : Matrix (TorusSite N) κ ℝ) :
      μ.map (Z M) = (multivariateGaussian 0 (M * Mᵀ)).map WithLp.ofLp := by
    change μ.map (WithLp.ofLp ∘ factorMap M) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_factorMap]
  have hXm : MeasurePreserving (Z S) μ (refLaw b m N ν t) := ⟨hZ S, by rw [hMap, hS]; rfl⟩
  have hYm : MeasurePreserving (Z T) μ (refLaw b m N ν' t') := ⟨hZ T, by rw [hMap, hT]; rfl⟩
  have hsec (M : Matrix (TorusSite N) κ ℝ) (u : TorusSite N) :
      Integrable (fun ξ => (Z M ξ u) ^ 2) μ ∧ (∫ ξ, (Z M ξ u) ^ 2 ∂μ) = (M * Mᵀ) u u := by
    have hP : (M * Mᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose M
    have hL : MeasurePreserving (fun ξ => Z M ξ u) μ (gaussianReal 0 ((M * Mᵀ) u u).toNNReal) := by
      refine ⟨by fun_prop, ?_⟩
      change μ.map ((fun φ : TorusField N => φ u) ∘ Z M) = _
      rw [← Measure.map_map (by fun_prop) (hZ M), hMap, Measure.map_map (by fun_prop) (by fun_prop)]
      exact (measurePreserving_eval_multivariateGaussian (μ := 0) (i := u) hP).map_eq
    obtain ⟨hi, he⟩ := gaussian_real_second_moment ((M * Mᵀ) u u).toNNReal
    refine ⟨hL.integrable_comp_of_integrable hi, ?_⟩
    rw [← Real.coe_toNNReal _ hP.diag_nonneg, ← he, ← hL.map_eq,
      integral_map (f := fun x : ℝ => x ^ 2) hL.measurable.aemeasurable (by fun_prop)]
  have hdiff (u : TorusSite N) (ξ : Ω) : Z T ξ u - Z S ξ u = Z (T - S) ξ u := by
    change (T *ᵥ WithLp.ofLp ξ) u - (S *ᵥ WithLp.ofLp ξ) u = ((T - S) *ᵥ WithLp.ofLp ξ) u
    rw [Matrix.sub_mulVec, Pi.sub_apply]
  have hinc (u : TorusSite N) :
      Integrable (fun ξ => (Z T ξ u - Z S ξ u) ^ 2) μ ∧
      (∫ ξ, (Z T ξ u - Z S ξ u) ^ 2 ∂μ) ≤ D * d ^ 2 := by
    simp_rw [hdiff]
    exact ⟨(hsec (T - S) u).1, (hsec (T - S) u).2.le.trans (hΔ u)⟩
  have hexp {a s : ℝ} {M : Matrix (TorusSite N) κ ℝ}
      (hcov : (refCov b m N a s).PosDef) (hv : ∀ u, refCov b m N a s u u ≤ V)
      (hm : MeasurePreserving (Z M) μ (refLaw b m N a s)) (u : TorusSite N) :
      Integrable (fun ξ => Real.exp (2 * |Z M ξ u|)) μ ∧
      (∫ ξ, Real.exp (2 * |Z M ξ u|) ∂μ) ≤ 2 * Real.exp (2 * V) := by
    obtain ⟨hi, he⟩ := zstep_refLaw_site_exp_abs (q := 2) hcov u (hv u)
    refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
    rw [← integral_map (f := fun φ : TorusField N => Real.exp (2 * |φ u|))
      hm.measurable.aemeasurable (hm.map_eq ▸ hi.1), hm.map_eq]
    rw [show 2 * V = V * 2 ^ 2 / 2 by ring]
    exact he
  have h := coupled_entry_move (hZ S) (hZ T) hd hr hE (by positivity)
    hinc (hexp hA hVa hXm) (hexp hB hVb hYm) hH hjet xs
    (hXm.integrable_comp_of_integrable hiX) (hYm.integrable_comp_of_integrable hiY)
  unfold refAvgDeriv
  rw [← hXm.map_eq, ← hYm.map_eq,
    integral_map hYm.measurable.aemeasurable (hYm.map_eq ▸ hiY.1),
    integral_map hXm.measurable.aemeasurable (hXm.map_eq ▸ hiX.1)]
  exact h

end Phi44.Proofs.Fixed
