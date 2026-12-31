module

public import Phi44.Proofs.S8a.Interp.Reference
public import Phi44.Proofs.S8a.Interp.Shift
import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Calc.Smooth
import Mathlib.Tactic.Ring

/-! # Derivatives and averages of the unperturbed conditional expectation

The shift in paper line 1894 leaves a fixed Gaussian measure. Multilinearity
expresses the differentiated integral in the tensor coordinates of line 1881.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n] {m : ℕ} {ν t : ℝ}

private theorem interp_smooth_mean (U : TorusField (b * n) → ℝ)
    (hd : ∀ p : TorusField n, HasGibbsDensity (conditionalPotential b U p))
    (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (conditionalLaw b U (0 : TorusField n)))
    {F : TorusField (b * n) → ℝ} (hF : HasExpGrowth F) :
    ContDiff ℝ ∞ (fun p : TorusField n => ∫ x, F x ∂conditionalLaw b U p) := by
  let A (x : TorusField (b * n)) : TorusField n →L[ℝ] ℝ :=
    ∑ y : TorusSite n, calcBlockCoordinate b n y x • ContinuousLinearMap.proj y
  let C := ∑ y : TorusSite n, ‖calcBlockCoordinate b n y‖ * ‖(ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ : TorusSite n => ℝ) y)‖
  have hc : 0 ≤ C := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnorm (x : TorusField (b * n)) : ‖A x‖ ≤ C * ‖x‖ := by
    rw [show A x = _ from rfl, show C = _ from rfl, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((calcBlockCoordinate b n y).le_opNorm x) (norm_nonneg _)
  have hA : Continuous A := by unfold A; fun_prop
  have hlaw (p : TorusField n) :
      ((conditionalLaw b U (0 : TorusField n)).tilted (fun x => A x p)) = conditionalLaw b U p := by
    have he (x : TorusField (b * n)) : A x p = ∑ y, p y * calcBlockCoordinate b n y x := by
      simp only [A, _root_.sum_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.proj_apply, mul_comm]
    simp_rw [he]
    exact calcConditional_tilt U p hd
  have : IsProbabilityMeasure (conditionalLaw b U (0 : TorusField n)) := (hd 0).isProbabilityMeasure
  simpa only [hlaw] using calcTiltedMoment_smooth hm hA hc hnorm hF

private theorem expand_tensor {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} (D : MultilinearMap ℝ (fun _ : Fin k => X → ℝ) ℝ)
    (J : Matrix X Y ℝ) (ys : Fin k → Y) :
    D (fun i => J *ᵥ (Pi.single (ys i) 1)) =
      ∑ xs : Fin k → X, D (fun i => Pi.single (xs i) 1) * ∏ i, J (xs i) (ys i) := by
  let g (i : Fin k) (s : X) : X → ℝ := J s (ys i) • Pi.single s 1
  have hcol : (fun i => J *ᵥ (Pi.single (ys i) 1)) = fun i => ∑ s, g i s := by
    funext i
    ext z
    simp [g, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  rw [hcol, D.map_sum g]
  refine sum_congr rfl fun xs _ => ?_
  have h := D.map_smul_univ (fun i => J (xs i) (ys i)) (fun i => Pi.single (xs i) 1)
  exact h.trans (mul_comm _ _)

private theorem contract_evaluation {k : ℕ} (F : TorusField (b * n) → ℝ)
    (x : TorusField (b * n)) (ys : Fin k → TorusSite n) :
    iteratedFDeriv ℝ k F x (fun i => refJ b m n ν t *ᵥ (Pi.single (ys i) 1)) =
      contractJ b m n ν t (derivEntry k F x) ys :=
  expand_tensor (iteratedFDeriv ℝ k F x).toMultilinearMap (refJ b m n ν t) ys

/-- Part (iii) at the reference endpoint. -/
public theorem interp_reference_derivatives (hquad : GibbsLaw.quadratic.Stmt)
    (hchain : ReferenceChain.Stmt) (hodd : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hC : (refCov b m (b * n) ν t).PosDef)
    (hS : (refCov b (m + 1) n ν ((b : ℝ)^2 * t)).PosDef)
    (hd : ∀ p : TorusField n, HasGibbsDensity (conditionalPotential b (refQuad b m (b * n) ν t) p))
    (hm : ∀ p : TorusField n, ∀ a : ℝ,
      Integrable (fun x => Real.exp (a * ‖x‖)) (conditionalLaw b (refQuad b m (b * n) ν t) p))
    (k : ℕ) (F : TorusField (b * n) → ℝ) (hF : HasExpGrowthDerivsThrough k F) :
    let μ := fun p : TorusField n => conditionalLaw b (refQuad b m (b * n) ν t) p
    let E := fun p => ∫ x, F x ∂μ p
    (∀ p, Integrable F (μ p)) ∧ ContDiff ℝ ∞ E ∧
    (∀ xs : Fin k → TorusSite (b * n),
      Integrable (fun x => derivEntry k F x xs) (refLaw b m (b * n) ν t)) ∧
    ∀ ys : Fin k → TorusSite n,
      (∀ p, Integrable (fun x => contractJ b m n ν t (derivEntry k F x) ys) (μ p) ∧
        derivEntry k E p ys = ∫ x, contractJ b m n ν t (derivEntry k F x) ys ∂μ p) ∧
      Integrable (fun p => derivEntry k E p ys) (refLaw b (m + 1) n ν ((b : ℝ)^2 * t)) ∧
      (∫ p, derivEntry k E p ys ∂refLaw b (m + 1) n ν ((b : ℝ)^2 * t)) =
        contractJ b m n ν t (refAvgDeriv b m (b * n) ν t k F) ys := by
  dsimp only
  let U := refQuad b m (b * n) ν t
  let μ := fun p : TorusField n => conditionalLaw b U p
  let γ₀ := (multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * n)))
    (refGamma b m n ν t)).map WithLp.ofLp
  let L : TorusField n →L[ℝ] TorusField (b * n) := (refJ b m n ν t).mulVecLin.toContinuousLinearMap
  have hg := interp_function_growth hF
  have hs : ContDiff ℝ ∞ (fun p => ∫ x, F x ∂μ p) := interp_smooth_mean U hd (hm 0) hg
  have hlaw (p : TorusField n) : μ p = γ₀.map (fun x => L p + x) := interp_reference_law hquad hC p
  have hm₀ (a : ℝ) : Integrable (fun x => Real.exp (a * ‖x‖)) γ₀ := by
    have he : μ 0 = γ₀ := by
      rw [hlaw, map_zero]
      rw [show (fun x : TorusField (b * n) => 0 + x) = id from funext zero_add]
      exact Measure.map_id
    rw [← he]
    exact hm 0 a
  have hlin (p : TorusField n) (G : TorusField (b * n) → ℝ) (hG : Continuous G) :
      ∫ x, G x ∂μ p = ∫ x, G (x + L p) ∂γ₀ := by
    have hmap : Measurable (fun x : TorusField (b * n) => L p + x) :=
      (continuous_const.add continuous_id).measurable
    rw [hlaw, integral_map hmap.aemeasurable hG.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg G (add_comm (L p) x))
  have heq : (fun p => ∫ x, F x ∂μ p) = fun p => ∫ x, F (x + L p) ∂γ₀ :=
    funext fun p => hlin p F hg.1
  have hfine (a : ℝ) : Integrable (fun x => Real.exp (a * ‖x‖)) (refLaw b m (b * n) ν t) :=
    interp_gaussian_exp_norm hC.posSemidef a
  have hx (xs : Fin k → TorusSite (b * n)) : Integrable (fun x => derivEntry k F x xs)
      (refLaw b m (b * n) ν t) :=
    calcExpGrowth_integrable hfine (interp_evaluated_growth hF le_rfl (fun i => Pi.single (xs i) 1))
  refine ⟨fun p => calcExpGrowth_integrable (hm p) hg, hs, hx, fun ys => ?_⟩
  let G (x : TorusField (b * n)) := contractJ b m n ν t (derivEntry k F x) ys
  have hG := interp_evaluated_growth hF le_rfl (fun i => L (Pi.single (ys i) 1))
  change HasExpGrowth (fun x => iteratedFDeriv ℝ k F x (fun i => refJ b m n ν t *ᵥ Pi.single (ys i) 1)) at hG
  simp_rw [contract_evaluation] at hG
  change HasExpGrowth G at hG
  have hEs : ContDiff ℝ ∞ (fun p => ∫ x, G x ∂μ p) := interp_smooth_mean U hd (hm 0) hG
  obtain ⟨hi, ha, hmean⟩ := interp_reference_average hquad hchain hodd hν ht hC hS hG.1.measurable
    (calcExpGrowth_integrable hfine hG) hEs.continuous.measurable
  have hder (p : TorusField n) :
      derivEntry k (fun p => ∫ x, F x ∂μ p) p ys = ∫ x, G x ∂μ p := by
    rw [heq, derivEntry, interp_shift_derivative hm₀ L hF (heq ▸ hs) le_rfl, hlin p G hG.1]
    exact integral_congr_ae (Eventually.of_forall fun x => contract_evaluation F _ ys)
  refine ⟨fun p => ⟨hi p, hder p⟩, ?_, ?_⟩
  · exact ha.congr (Eventually.of_forall fun p => (hder p).symm)
  · change (∫ p, derivEntry k (fun p => ∫ x, F x ∂μ p) p ys
      ∂refLaw b (m + 1) n ν ((b : ℝ)^2 * t)) = _
    simp_rw [hder]
    rw [hmean]
    simp only [G, contractJ, contract, refAvgDeriv]
    rw [integral_finsetSum]
    · exact sum_congr rfl (fun xs _ => integral_mul_const _ _)
    · exact fun xs _ => (hx xs).mul_const _

end Phi44.Proofs
