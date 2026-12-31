module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S7b.Mix.Reference
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Relabeling the Gaussian law and the averaged derivative tensors -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

private noncomputable def stepCCont_relabel (e : Equiv.Perm (TorusSite N)) :
    TorusField N →L[ℝ] TorusField N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

private theorem stepCCont_refLaw_relabel (e : Equiv.Perm (TorusSite N))
    (hC : (refCov b m N ν t).PosDef)
    (hrel : ∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y) :
    (refLaw b m N ν t).map (stepCCont_relabel e) = refLaw b m N ν t := by
  let A := refCov b m N ν t
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite N)) A
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).toContinuousLinearEquiv.toContinuousLinearMap
  have hL (z : EuclideanSpace ℝ (TorusSite N)) (i : TorusSite N) : (L z) i = z (e i) := rfl
  have hμ : μ.map L = μ := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [ContinuousLinearMap.integral_id_map]
      simp only [μ, integral_id_multivariateGaussian, map_zero]
      exact IsGaussian.integrable_id
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (TorusSite N) ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covariance_map]
      · have hb (i : TorusSite N) : (fun z : EuclideanSpace ℝ (TorusSite N) =>
            inner ℝ ((EuclideanSpace.basisFun (TorusSite N) ℝ).toBasis i) z) ∘ L =
            fun z => z (e i) := by
          ext z
          simp [PiLp.inner_apply, hL]
        rw [hb, hb, covariance_eval_multivariateGaussian hC.posSemidef,
          covarianceBilin_multivariateGaussian hC.posSemidef]
        simpa using hrel i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      · fun_prop
      · exact IsGaussian.memLp_two_id
  have hof : Measurable (@WithLp.ofLp 2 (TorusField N)) := (PiLp.continuous_ofLp 2 _).measurable
  change (μ.map WithLp.ofLp).map (stepCCont_relabel e) = μ.map WithLp.ofLp
  rw [Measure.map_map (stepCCont_relabel e).continuous.measurable hof]
  conv_rhs => rw [← hμ]
  rw [Measure.map_map hof L.continuous.measurable]
  rfl

/-- An averaged derivative is invariant when the energy and Gaussian
covariance are invariant under the same relabeling of sites. -/
public theorem stepCCont_avg_relabel (e : Equiv.Perm (TorusSite N)) {k : ℕ}
    {H : TorusField N → ℝ} (hH : ContDiff ℝ k H)
    (hs : ∀ z, H (fun x => z (e x)) = H z)
    (hC : (refCov b m N ν t).PosDef)
    (hrel : ∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y)
    (xs : Fin k → TorusSite N) :
    refAvgDeriv b m N ν t k H (fun i => e (xs i)) = refAvgDeriv b m N ν t k H xs := by
  classical
  let L := stepCCont_relabel e
  have he : H ∘ L = H := funext hs
  have hb (u : TorusSite N) : L (Pi.single (e u) 1) = Pi.single u 1 := by
    ext x
    change (Pi.single (e u) 1 : TorusField N) (e x) = (Pi.single u 1 : TorusField N) x
    simp [Pi.single_apply]
  have hpoint (z : TorusField N) :
      derivEntry k H z (fun i => e (xs i)) = derivEntry k H (L z) xs := by
    have hd := L.iteratedFDeriv_comp_right hH (x := z) (i := k) le_rfl
    rw [he] at hd
    unfold derivEntry
    rw [hd]
    change iteratedFDeriv ℝ k H (L z) (fun i => L (Pi.single (e (xs i)) 1)) = _
    simp only [hb]
  unfold refAvgDeriv
  simp_rw [hpoint]
  have hmeas : AEStronglyMeasurable (fun z => derivEntry k H z xs)
      ((refLaw b m N ν t).map L) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ
      (fun i => Pi.single (xs i) 1)).continuous.comp
      (hH.continuous_iteratedFDeriv le_rfl)).aestronglyMeasurable
  rw [← integral_map L.continuous.measurable.aemeasurable hmeas, stepCCont_refLaw_relabel e hC hrel]

/-- Covariance and the two quadratic coordinate kernels commute with
translations on the torus. -/
public theorem stepCCont_translation (hC : (refCov b m N ν t).PosDef) (a : TorusSite N) :
    let e := Equiv.addRight a
    (∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y) ∧
    (∀ x y, (refCov b m N ν t)⁻¹ (e x) (e y) = (refCov b m N ν t)⁻¹ x y) ∧
    (∀ x y, refInvDerivT b m N ν t (e x) (e y) = refInvDerivT b m N ν t x y) := by
  intro e
  have hInv (u : ℝ) : ((refCov b m N ν u)⁻¹).submatrix e e = (refCov b m N ν u)⁻¹ := by
    ext x y
    exact mix_refPrecision_isConvolution b m ν u a x y
  have hCov : (refCov b m N ν t).submatrix e e = refCov b m N ν t := by
    have h := congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A⁻¹) (hInv t)
    rw [← inv_submatrix_equiv,
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hC.submatrix e.injective).isUnit),
      nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC.isUnit)] at h
    exact h
  refine ⟨fun x y => congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y) hCov,
    fun x y => mix_refPrecision_isConvolution b m ν t a x y, fun x y => ?_⟩
  change deriv (fun u => (refCov b m N ν u)⁻¹ (e x) (e y)) t =
    deriv (fun u => (refCov b m N ν u)⁻¹ x y) t
  exact congrArg (fun f : ℝ → ℝ => deriv f t) (funext fun u =>
    mix_refPrecision_isConvolution b m ν u a x y)

/-- The order-two coordinate remainder inherits translation invariance. -/
public theorem stepCCont_coordF2_translation {θ r g : ℝ} {H : TorusField N → ℝ}
    (hc : IsCoords b m N θ t H ν r g) (hC : (refCov b m N ν t).PosDef) :
    MatrixTranslationInvariant (coordF2 b m N t H ν r) := by
  intro a x y
  let e := Equiv.addRight a
  obtain ⟨hCv, hInv, hT⟩ := stepCCont_translation hC a
  have hh : ContDiff ℝ 2 H := hc.1.2.2.1.of_le (by norm_num)
  have h := stepCCont_avg_relabel e hh (hc.1.2.2.2.2.1.1 a) hC hCv ![x, y]
  have hxy : (fun i => e (![x, y] i)) = ![x + a, y + a] := by ext i; fin_cases i <;> rfl
  rw [hxy] at h
  change refAvgHessian b m N ν t H (x + a) (y + a) = refAvgHessian b m N ν t H x y at h
  have hi := hInv x y
  have ht := hT x y
  change (refCov b m N ν t)⁻¹ (x + a) (y + a) = _ at hi
  change refInvDerivT b m N ν t (x + a) (y + a) = _ at ht
  simp only [coordF2, coordB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h, hi, ht]

/-- Fitting the mass and the stiffness annihilates the total and second
moment of the quadratic coordinate remainder. -/
public theorem stepCCont_coordF2_moments {θ r g : ℝ} {H : TorusField N → ℝ}
    (hc : IsCoords b m N θ t H ν r g) (hT : matrixTotal (refInvDerivT b m N ν t) ≠ 0) :
    matrixTotal (coordF2 b m N t H ν r) = 0 ∧
      secondMoment (coordF2 b m N t H ν r) = 0 := by
  have hr := hc.2.2.2.2.2.1
  have hPsi := hc.2.2.2.2.1
  change secondMoment (coordB b m N t H ν) -
    matrixTotal (coordB b m N t H ν) * secondMoment (refInvDerivT b m N ν t) /
      matrixTotal (refInvDerivT b m N ν t) = 0 at hPsi
  rw [← hr, show ν * r * matrixTotal (refInvDerivT b m N ν t) *
      secondMoment (refInvDerivT b m N ν t) / matrixTotal (refInvDerivT b m N ν t) =
        (ν * r) * secondMoment (refInvDerivT b m N ν t) by field_simp] at hPsi
  constructor
  · simpa only [coordF2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matrixTotal,
      Finset.sum_sub_distrib, ← Finset.mul_sum] using sub_eq_zero.mpr hr.symm
  · simpa only [coordF2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, secondMoment,
      mul_sub, Finset.sum_sub_distrib, mul_left_comm (firstCoordSq _) (ν * r),
      ← Finset.mul_sum] using hPsi

end Phi44.Proofs
