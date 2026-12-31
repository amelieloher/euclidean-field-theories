module

public import Phi44.Defs.S8b.BareDerivative
import Phi44.Proofs.S7b.Mix.Reference
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Translation invariance of the bare-derivative remainder (paper line 2239) -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

private noncomputable def zstep_relabel (e : Equiv.Perm (TorusSite N)) :
    TorusField N →L[ℝ] TorusField N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

private theorem zstep_refLaw_relabel (e : Equiv.Perm (TorusSite N))
    (hC : (refCov b m N ν t).PosDef)
    (hrel : ∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y) :
    (refLaw b m N ν t).map (zstep_relabel e) = refLaw b m N ν t := by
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
  change (μ.map WithLp.ofLp).map (zstep_relabel e) = μ.map WithLp.ofLp
  rw [Measure.map_map (zstep_relabel e).continuous.measurable hof]
  conv_rhs => rw [← hμ]
  rw [Measure.map_map hof L.continuous.measurable]
  rfl

/-- An averaged derivative is invariant when the energy and Gaussian
covariance are invariant under the same relabeling of sites. -/
private theorem zstep_avg_relabel (e : Equiv.Perm (TorusSite N)) {k : ℕ}
    {H : TorusField N → ℝ} (hH : ContDiff ℝ k H)
    (hs : ∀ z, H (fun x => z (e x)) = H z)
    (hC : (refCov b m N ν t).PosDef)
    (hrel : ∀ x y, refCov b m N ν t (e x) (e y) = refCov b m N ν t x y)
    (xs : Fin k → TorusSite N) :
    refAvgDeriv b m N ν t k H (fun i => e (xs i)) = refAvgDeriv b m N ν t k H xs := by
  classical
  let L := zstep_relabel e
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
  rw [← integral_map L.continuous.measurable.aemeasurable hmeas, zstep_refLaw_relabel e hC hrel]

/-- Covariance and the two quadratic coordinate kernels commute with
translations on the torus. -/
private theorem zstep_translation (hC : (refCov b m N ν t).PosDef) (a : TorusSite N) :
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


omit [NeZero b] [NeZero N] in
/-- Translation invariance passes through the derivative in bare mass. -/
public theorem zstep_bareDeriv_translation {H : ℝ → TorusField N → ℝ} {l : ℝ}
    (hH : ∀ᶠ u in nhds l, ∀ a φ, H u (fun x => φ (x + a)) = H u φ)
    (a : TorusSite N) (φ : TorusField N) :
    bareDeriv b m H l (fun x => φ (x + a)) = bareDeriv b m H l φ := by
  have he : (fun u => H u (fun x => φ (x + a))) =ᶠ[nhds l] (fun u => H u φ) :=
    hH.mono fun _ h => h a φ
  simp only [bareDeriv, he.deriv_eq]

/-- The probability-law average of the Hessian inherits translation
invariance from the field observable. -/
public theorem zstep_avg_hessian_translation {D : TorusField N → ℝ}
    (hD : ContDiff ℝ 2 D)
    (hs : ∀ a φ, D (fun x => φ (x + a)) = D φ)
    (hC : (refCov b m N ν t).PosDef) :
    MatrixTranslationInvariant (refAvgHessian b m N ν t D) := by
  intro a x y
  let e := Equiv.addRight a
  obtain ⟨hCv, _, _⟩ := zstep_translation hC a
  have h := zstep_avg_relabel e hD (hs a) hC hCv ![x, y]
  have hxy : (fun i => e (![x, y] i)) = ![x + a, y + a] := by ext i; fin_cases i <;> rfl
  rw [hxy] at h
  exact h

/-- Translations preserve the quadratic in the mass direction. -/
public theorem zstep_massQuad_translation (hC : (refCov b m N ν t).PosDef)
    (a : TorusSite N) (φ : TorusField N) :
    massQuad b m N ν t (fun x => φ (x + a)) = massQuad b m N ν t φ := by
  let e := Equiv.addRight a
  let T := refInvDerivT b m N ν t
  obtain ⟨_, _, hT⟩ := zstep_translation hC a
  unfold massQuad
  congr 1
  change (∑ x, φ (e x) * ∑ y, T x y * φ (e y)) = ∑ x, φ x * ∑ y, T x y * φ y
  rw [← Equiv.sum_comp e (fun x => φ x * ∑ y, T x y * φ y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp e (fun y => T (e x) y * φ y)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (· * φ (e y)) (hT x y).symm

end Phi44.Proofs
