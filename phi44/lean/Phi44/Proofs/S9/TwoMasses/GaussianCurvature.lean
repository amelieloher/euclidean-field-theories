module

public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Proofs.S9.TwoMasses.Score
import Phi44.Proofs.S1011.Cov.SmoothingWave
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp

/-! The Gaussian mean of the constant-direction curvature, paper lines 2828–2832. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff RealInnerProductSpace

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {b m : ℕ} [NeZero b]

private theorem refCov_shift (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : 0 < t) (x y a : TorusSite N) :
    refCov b m N ν t (x + a) (y + a) = refCov b m N ν t x y := by
  let C := refCov b m N ν t
  let ρ (j : TorusSite N) : ℂ := (tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k : ℝ)
  have he := ((hf N).2.2.2 C ρ (ha b hb ho N hN m ν hν t ht)).1
  apply Complex.ofReal_injective
  change (C (x + a) (y + a) : ℂ) = (C x y : ℂ)
  rw [he, he]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.exp_neg]
  change ρ j * covariance_planeWave j (x + a) * (covariance_planeWave j (y + a))⁻¹ =
    ρ j * covariance_planeWave j x * (covariance_planeWave j y)⁻¹
  rw [covariance_planeWave_add, covariance_planeWave_add]
  have h (z : TorusSite N) : covariance_planeWave j z ≠ 0 := Complex.exp_ne_zero _
  field_simp [h]

private theorem refLaw_shift {ν t : ℝ} (hC : (refCov b m N ν t).PosDef) (a : TorusSite N)
    (hs : ∀ x y, refCov b m N ν t (x + a) (y + a) = refCov b m N ν t x y) :
    (refLaw b m N ν t).map (fun z x => z (x + a)) = refLaw b m N ν t := by
  let C := refCov b m N ν t
  let L : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite N => ℝ)
  let P : EuclideanSpace ℝ (TorusSite N) →L[ℝ] EuclideanSpace ℝ (TorusSite N) :=
    e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite N)) C
  have he (z : EuclideanSpace ℝ (TorusSite N)) (x : TorusSite N) :
      P z x = z (x + a) := rfl
  have hm : μ.map P = μ := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [P.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (TorusSite N) ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covariance_map_fun]
      · have hb (i : TorusSite N) (z : EuclideanSpace ℝ (TorusSite N)) :
            ⟪(EuclideanSpace.basisFun (TorusSite N) ℝ).toBasis i, z⟫ = z i := by
          simp [PiLp.inner_apply]
        simp_rw [hb, he]
        rw [covariance_eval_multivariateGaussian hC.posSemidef, covarianceBilin_multivariateGaussian hC.posSemidef]
        simpa [C] using hs i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      · fun_prop
      · exact IsGaussian.memLp_two_id
  rw [refLaw, Measure.map_map]
  · change μ.map (e.toContinuousLinearMap ∘ P) = μ.map e.toContinuousLinearMap
    rw [← Measure.map_map e.toContinuousLinearMap.continuous.measurable P.continuous.measurable, hm]
  · exact L.continuous.measurable
  · exact e.continuous.measurable

private theorem hessian_shift {H : TorusField N → ℝ} (hH : ContDiff ℝ 8 H)
    (hs : IsLatticeSymmetric H) (a x y : TorusSite N) (z : TorusField N) :
    hessian H (fun x => z (x + a)) x y = hessian H z (x + a) (y + a) := by
  let L : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)
  have hh := L.iteratedFDeriv_comp_right hH (x := z) (i := 2) (by norm_num)
  rw [show H ∘ L = H from funext (hs.1 a)] at hh
  have he (u : TorusSite N) : L (Pi.single (u + a) 1) = Pi.single u 1 := by
    ext x
    change (Pi.single (u + a) 1 : TorusField N) (x + a) = (Pi.single u 1 : TorusField N) x
    simp [Pi.single_apply]
  have h := congrArg (fun P : TorusField N [×2]→L[ℝ] ℝ =>
    P ![Pi.single (x + a) 1, Pi.single (y + a) 1]) hh
  have hv : (fun i => L (![Pi.single (x + a) 1, Pi.single (y + a) 1] i)) =
      ![Pi.single x 1, Pi.single y 1] := by
    funext i
    fin_cases i
    · exact he x
    · exact he y
  change iteratedFDeriv ℝ 2 H (L z) (fun i => Pi.single (![x, y] i) 1) =
    iteratedFDeriv ℝ 2 H z (fun i => Pi.single (![x + a, y + a] i) 1)
  have he' (x y : TorusSite N) : (fun i => Pi.single (![x, y] i) (1 : ℝ)) =
      ![Pi.single x 1, Pi.single y 1] := by
    funext i
    fin_cases i <;> rfl
  simp only [he']
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def, hv] using h.symm

private theorem curvature_const_sum (H : TorusField N → ℝ) (z : TorusField N) :
    twoMassesCurvature H 1 z = ∑ x, ∑ y, hessian H z x y := by
  let T := iteratedFDeriv ℝ 2 H z
  have hs : (∑ x : TorusSite N, Pi.single x (1 : ℝ)) = (1 : TorusField N) := by
    simpa only [Pi.one_apply, one_smul] using (pi_eq_sum_univ' (1 : TorusField N)).symm
  have ht : (fun _ : Fin 2 => ∑ x : TorusSite N, Pi.single x (1 : ℝ)) =
      ![(1 : TorusField N), 1] := by
    rw [hs]
    funext i
    fin_cases i <;> rfl
  change T ![1, 1] = _
  rw [← ht]
  change T.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  let e := finTwoArrowEquiv (TorusSite N)
  have he : (∑ xs : Fin 2 → TorusSite N, T (fun i => Pi.single (xs i) 1)) =
      ∑ p : TorusSite N × TorusSite N, hessian H z p.1 p.2 := by
    refine Fintype.sum_equiv e _ _ fun xs => ?_
    have hf : ![(e xs).1, (e xs).2] = xs := e.symm_apply_apply xs
    rw [hessian, Matrix.of_apply, derivEntry, hf]
  change (∑ xs : Fin 2 → TorusSite N, T (fun i => Pi.single (xs i) 1)) = _
  rw [he, Fintype.sum_prod_type]

/-- At the coordinate values of Definition 8.1, the constant-direction
Gaussian curvature is the volume times the sum in paper line 2830. -/
public theorem twoMasses_ref_curvature (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hr : ReferenceTotals.partRef.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    {H : TorusField N → ℝ} {θ ν t r g : ℝ} (hθ : θ ≤ 1) (hc : IsCoords b m N θ t H ν r g) :
    (∫ z, twoMassesCurvature H 1 z ∂refLaw b m N ν t) =
      (N : ℝ) ^ 4 * (t * (1 + t * tau b m)⁻¹ +
        ν * r * ((1 + t * tau b m)⁻¹) ^ 2) := by
  let μ := refLaw b m N ν t
  let D := refAvgHessian b m N ν t H
  have ht := hc.1.1.1
  have hν := hc.2.1
  obtain ⟨_, _, _, _, htot⟩ := hr
  have hh := htot b hb ho N hN m ν hν t ⟨ht, hc.1.1.2.trans hθ⟩ hc.1.2.1
  have hI (x y : TorusSite N) : Integrable (fun z => hessian H z x y) μ :=
    hc.1.2.2.2.2.2 ν hν ![x, y]
  have hshift (x y a : TorusSite N) : D (x + a) (y + a) = D x y := by
    change (∫ z, hessian H z (x + a) (y + a) ∂μ) = ∫ z, hessian H z x y ∂μ
    simp_rw [← hessian_shift hc.1.2.2.1 hc.1.2.2.2.2.1 a x y]
    let L : TorusField N →L[ℝ] TorusField N :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)
    have hmap : μ.map L = μ :=
      refLaw_shift hh.1 a fun x y => refCov_shift ha hf hb ho hN hν ht x y a
    have hi := integral_map L.continuous.measurable.aemeasurable
      (f := fun z => hessian H z x y) (by rw [hmap]; exact (hI x y).aestronglyMeasurable)
    exact hi.symm.trans (by rw [hmap])
  have hrow (x : TorusSite N) : ∑ y, D x y = matrixTotal D := by
    unfold matrixTotal
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
    change D x y = D 0 (y - x)
    simpa only [zero_add, sub_add_cancel] using hshift 0 (y - x) x
  have hnum : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite, ZMod.card]
  have hfit := hc.2.2.2.2.2.1
  change ν * r * matrixTotal (refInvDerivT b m N ν t) =
    matrixTotal (D - (refCov b m N ν t)⁻¹) at hfit
  have hfit' : matrixTotal (D - (refCov b m N ν t)⁻¹) =
      matrixTotal D - matrixTotal (refCov b m N ν t)⁻¹ := by
    simp only [matrixTotal, Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [hfit', hh.2.2.2.1, hh.2.2.2.2.1] at hfit
  simp_rw [curvature_const_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hI x y)]
  simp_rw [integral_finsetSum _ (fun y _ => hI _ y)]
  change (∑ x, ∑ y, D x y) = _
  simp only [hrow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hnum, Nat.cast_pow]
  congr 1
  linarith only [hfit]

end Phi44.Proofs
