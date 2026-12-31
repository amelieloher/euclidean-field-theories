module

public import SigmaModel.Statements.Bg.Gauss2.Wick
import SigmaModel.Proofs.Bg.Gauss.Measure.IBP
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# WickStep

Gaussian integration by parts for the possibly singular laws at L2513 and L2571,
used for the polynomial moments at L2528–L2534 and L2573.
-/

public section

open Finset Matrix MeasureTheory MvPolynomial ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace SigmaModel.Bg

noncomputable section

namespace WickStep

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

instance coordsProbability (m : κ → ℝ) (S : Matrix κ κ ℝ) :
    IsProbabilityMeasure (gaussianCoords m S) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private theorem memLp_eval (S : Matrix κ κ ℝ) (p : MvPolynomial κ ℝ)
    (r : ℝ≥0∞) (hr : r ≠ ∞) :
    MemLp (fun x : κ → ℝ => p.eval x) r (gaussianCoords 0 S) := by
  unfold gaussianCoords
  have hc : Continuous (fun x : κ → ℝ => p.eval x) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa only [eval_C] using continuous_const (y := c)
    | add p q hp hq =>
      simp only [eval_add]
      exact hp.add hq
    | mul_X p j hp =>
      simp only [eval_mul, eval_X]
      exact hp.mul (continuous_apply j)
  apply (memLp_map_measure_iff hc.measurable.aestronglyMeasurable
    (WithLp.measurable_ofLp 2 (κ → ℝ)).aemeasurable).mpr
  clear hc
  change MemLp (fun x : EuclideanSpace ℝ κ => p.eval x.ofLp) r (multivariateGaussian 0 S)
  induction p using MvPolynomial.induction_on generalizing r with
  | C c => simpa only [eval_C] using memLp_const c
  | add p q hp hq =>
    simp only [eval_add]
    exact (hp r hr).add (hq r hr)
  | mul_X p j hp =>
    let : ENNReal.HolderTriple (r + r) (r + r) r := ⟨by
      simp only [← two_mul r,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp : (2 : ℝ≥0∞) ≠ ∞))]
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
    have ht : r + r ≠ ∞ := ENNReal.add_ne_top.2 ⟨hr, hr⟩
    simp only [eval_mul, eval_X]
    exact (hp (r + r) ht).mul
      (IsGaussian.memLp_dual (multivariateGaussian 0 S) (EuclideanSpace.proj j) (r + r) ht)

theorem integrableEval (S : Matrix κ κ ℝ) (p : MvPolynomial κ ℝ) :
    Integrable (fun x : κ → ℝ => p.eval x) (gaussianCoords 0 S) :=
  (memLp_eval S p 1 (by simp)).integrable le_rfl

private def evalDerivative (p : MvPolynomial κ ℝ) (x : κ → ℝ) :
    (κ → ℝ) →L[ℝ] ℝ :=
  ∑ j, (pderiv j p).eval x • ContinuousLinearMap.proj j

private theorem hasFDerivAt_eval (p : MvPolynomial κ ℝ) (x : κ → ℝ) :
    HasFDerivAt (fun y : κ → ℝ => p.eval y) (evalDerivative p x) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [evalDerivative] using hasFDerivAt_const c x
  | add p q hp hq =>
    have hd : evalDerivative (p + q) x = evalDerivative p x + evalDerivative q x := by
      simp only [evalDerivative, map_add, add_smul, sum_add_distrib]
    rw [hd]
    simp only [eval_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hd : evalDerivative (p * X j) x =
        p.eval x • ContinuousLinearMap.proj j + x j • evalDerivative p x := by
      ext v
      simp only [evalDerivative, Derivation.leibniz, smul_eq_mul, eval_add, eval_mul, eval_X,
        _root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        pderiv_X, Pi.single_apply, apply_ite,
        add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      simp [mul_comm]
    rw [hd]
    simp only [eval_mul, eval_X]
    exact hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).hasFDerivAt

private theorem coords_sqrt (S : Matrix κ κ ℝ) :
    gaussianCoords 0 S = (gaussianCoords 0 (1 : Matrix κ κ ℝ)).map
      (fun x => CFC.sqrt S *ᵥ x) := by
  unfold gaussianCoords
  rw [show WithLp.toLp 2 (0 : κ → ℝ) = 0 from rfl, multivariateGaussian_zero_one,
    Measure.map_map (by unfold mulVec dotProduct; fun_prop) (by fun_prop),
    multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [Matrix.ofLp_toEuclideanCLM]

private theorem sqrt_preserving (S : Matrix κ κ ℝ) :
    MeasurePreserving (fun x => CFC.sqrt S *ᵥ x) (gaussianCoords 0 (1 : Matrix κ κ ℝ))
      (gaussianCoords 0 S) :=
  ⟨by unfold mulVec dotProduct; fun_prop, (coords_sqrt S).symm⟩

private theorem integral_eval_sqrt (S : Matrix κ κ ℝ) (p : MvPolynomial κ ℝ) :
    (∫ x, p.eval x ∂gaussianCoords 0 S) =
      ∫ x, p.eval (CFC.sqrt S *ᵥ x) ∂gaussianCoords 0 (1 : Matrix κ κ ℝ) := by
  have hd : Differentiable ℝ (fun x : κ → ℝ => p.eval x) :=
    fun x => (hasFDerivAt_eval p x).differentiableAt
  rw [coords_sqrt S]
  exact integral_map (sqrt_preserving S).measurable.aemeasurable hd.continuous.aestronglyMeasurable

private theorem step (S : Matrix κ κ ℝ) (i : κ) (p : MvPolynomial κ ℝ)
    (hS : S.PosSemidef) :
    (∫ x, x i * p.eval x ∂gaussianCoords 0 S) =
      ∑ j, S i j * ∫ x, (pderiv j p).eval x ∂gaussianCoords 0 S := by
  let R := CFC.sqrt S
  let L : (κ → ℝ) →L[ℝ] (κ → ℝ) := R.mulVecLin.toContinuousLinearMap
  let v : κ → ℝ := fun j => R i j
  let F : (κ → ℝ) → ℝ := fun x => p.eval (L x)
  let ν := gaussianCoords 0 (1 : Matrix κ κ ℝ)
  have hs : Rᵀ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq
  have hv : L v = fun j => S i j := by
    change R *ᵥ v = _
    have he : v = Rᵀ *ᵥ Pi.single i 1 := by
      ext j
      simp [v, mulVec, dotProduct, Pi.single_apply]
    rw [he, mulVec_mulVec, hs, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    ext j
    have hsym := congrFun (congrFun hS.isHermitian.isSymm.eq j) i
    simpa [mulVec, dotProduct, Pi.single_apply] using hsym.symm
  have hd (x : κ → ℝ) :
      HasFDerivAt F ((evalDerivative p (L x)).comp L) x :=
    (hasFDerivAt_eval p (L x)).comp x L.hasFDerivAt
  have hD (x : κ → ℝ) :
      fderiv ℝ F x v = ∑ j, S i j * (pderiv j p).eval (L x) := by
    rw [(hd x).fderiv]
    simp [evalDerivative, hv, mul_comm]
  have hW (x : κ → ℝ) : (v ⬝ᵥ ((1 : Matrix κ κ ℝ)⁻¹ *ᵥ x)) * F x =
      (X i * p).eval (L x) := by
    simp only [inv_one, one_mulVec, eval_mul, eval_X, F]
    rfl
  have hi (q : MvPolynomial κ ℝ) : Integrable (fun x => q.eval (L x)) ν :=
    (sqrt_preserving S).integrable_comp_of_integrable (integrableEval S q)
  have hsum : Integrable (fun x => ∑ j, S i j * (pderiv j p).eval (L x)) ν :=
    integrable_finsetSum _ fun j _ => (hi (pderiv j p)).const_mul _
  have h := GaussianIBP.proof (1 : Matrix κ κ ℝ) F v Matrix.PosDef.one
    (fun x => (hd x).differentiableAt) (hi p)
    (by simpa only [hD] using hsum) (by simpa only [hW] using hi (X i * p))
  change (∫ x, fderiv ℝ F x v ∂ν) =
    ∫ x, (v ⬝ᵥ ((1 : Matrix κ κ ℝ)⁻¹ *ᵥ x)) * F x ∂ν at h
  simp only [hD, hW] at h
  rw [integral_finsetSum _ (fun j _ => (hi (pderiv j p)).const_mul _)] at h
  simp_rw [integral_const_mul] at h
  have he : (∫ x, x i * p.eval x ∂gaussianCoords 0 S) =
      ∫ x, (X i * p).eval x ∂gaussianCoords 0 S := by simp only [eval_mul, eval_X]
  rw [he]
  simp_rw [integral_eval_sqrt]
  exact h.symm

end WickStep

theorem WickStep.proof : WickStep.Stmt := by
  intro κ _ _ S i p hS
  exact ⟨WickStep.integrableEval S p, WickStep.step S i p hS⟩

end

end SigmaModel.Bg
