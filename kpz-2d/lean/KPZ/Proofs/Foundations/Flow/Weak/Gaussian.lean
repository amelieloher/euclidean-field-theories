module

public import KPZ.Defs.Bridge
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Split.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import KPZ.Proofs.Common.GaussianTrace

/-!
# Gaussian moments for a short bridge step

The joining density in Section 8.2 is the affine image of the standard
planar Gaussian. Quadratic Gaussian averaging takes the trace of the Hessian.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Laplacian
open scoped ENNReal RealInnerProductSpace unitInterval

namespace KPZ.Foundations

/-- Gaussian parametrization of the free start of the bridge in Section 8.2. -/
public theorem flowWeak_gaussian_start {τ : ℝ} (hτ : 0 < τ) (x : Plane) :
    (stdGaussian Plane).map (fun z => x + Real.sqrt τ • z) =
      volume.withDensity (fun y => ENNReal.ofReal (heatKernel τ (x - y))) := by
  let u := τ.toNNReal
  have hu : (u : ℝ) = τ := Real.coe_toNNReal _ hτ.le
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, NNReal.coe_zero] at hu
    exact hτ.ne' hu.symm
  have he := split_gaussian_density x u hu0
  rw [hu] at he
  simpa only [heatKernel, ← norm_neg (_ - x), neg_sub] using he

/-- All polynomial norm moments of the planar Gaussian are finite. -/
public theorem flowWeak_gaussian_moment (n : ℕ) :
    Integrable (fun z : Plane => ‖z‖ ^ n) (stdGaussian Plane) :=
  (IsGaussian.memLp_id _ n (by simp)).integrable_norm_pow'

/-- The expected Hessian on the diagonal of a standard Gaussian direction is the Laplacian. -/
public theorem flowWeak_gaussian_hessian (f : Plane → ℝ) (x : Plane) :
    ∫ z, iteratedFDeriv ℝ 2 f x ![z, z] ∂stdGaussian Plane = Δ f x := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let B : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ Plane (Plane [×1]→L[ℝ] ℝ) (Plane →L[ℝ] ℝ)
      (continuousMultilinearCurryFin1 ℝ Plane ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Plane) ℝ (iteratedFDeriv ℝ 2 f x))
  have hB (z w : Plane) : B z w = iteratedFDeriv ℝ 2 f x ![z, w] := by
    change iteratedFDeriv ℝ 2 f x (Fin.cons (α := fun _ : Fin 2 => Plane) z (fun _ => w)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  simp only [← hB]
  exact KPZ.gaussian_bilinear_trace e B

/-- The spatial second moment of the planar standard Gaussian. -/
public theorem flowWeak_gaussian_norm_sq :
    ∫ z : Plane, ‖z‖ ^ 2 ∂stdGaussian Plane = 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, ← innerSL_apply_apply ℝ]
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [KPZ.gaussian_bilinear_trace e]
  change (∑ i : Fin 2, ⟪e i, e i⟫) = 2
  simp only [OrthonormalBasis.inner_eq_ite, ite_eq_left, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]

/-- The centered bridge's spatial second moment at a fixed time is bounded by the dimension. -/
public theorem flowWeak_bridge_norm_sq (θ : unitInterval) :
    Integrable (fun b : C(unitInterval, Plane) => ‖b θ‖ ^ 2) stdBridge ∧
    (∫ b : C(unitInterval, Plane), ‖b θ‖ ^ 2 ∂stdBridge) ≤ 2 := by
  have hB : IsStdBridge KPZ.stdBridge := stdBridge
  let := hB.isProbabilityMeasure
  have hi := ((hB.isGaussianProcess.hasGaussianLaw_eval θ).memLp_two).integrable_norm_pow'
  have hc (i : Fin 2) : Integrable (fun b : C(unitInterval, Plane) => b θ i * b θ i) KPZ.stdBridge := by
    have hL := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)).comp_memLp'
      ((hB.isGaussianProcess.hasGaussianLaw_eval θ).memLp_two)
    exact hL.integrable_mul hL
  refine ⟨hi, ?_⟩
  have he (b : C(unitInterval, Plane)) : ‖b θ‖ ^ 2 = ∑ i : Fin 2, b θ i * b θ i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [pow_two]
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => hc i)]
  simp only [hB.integral_coord_mul, ite_eq_left, min_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  nlinarith only [θ.property.2, mul_nonneg θ.property.1 θ.property.1]

end KPZ.Foundations
