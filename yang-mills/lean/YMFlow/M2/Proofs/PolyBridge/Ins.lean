module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M2.Statements.Heat
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Poly.Poly04

/-!
# x.polybridge, helper: the insertion of `𝓡` (the clause `Ins`)

Differentiation under the integral sign: for `f` integrable and `R` bounded measurable under a probability measure,
`d/dt ∫ f e^{-tR} = -∫ f R` at `t = 0` (dominated by `|f| e^{|M|} |M|` for `|t| < 1`). The quotient rule and the
derivative of the logarithm, with `∫ e^{-0·R} = 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory MvPolynomial Filter

namespace YMFlow.M2.Proofs.PolyBridge

open YMFlow

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem hasDerivAt_integral_exp {f R : Ω → ℝ} (hf : Integrable f μ) (hR : AEStronglyMeasurable R μ) {M : ℝ}
    (hM : ∀ x, |R x| ≤ M) :
    HasDerivAt (fun t => ∫ x, f x * Real.exp (-(t * R x)) ∂μ) (-∫ x, f x * R x ∂μ) 0 := by
  have hE : ∀ t : ℝ, AEStronglyMeasurable (fun x => Real.exp (-(t * R x))) μ := fun t =>
    Real.continuous_exp.comp_aestronglyMeasurable (hR.const_mul t).neg
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t x => f x * Real.exp (-(t * R x))) (F' := fun t x => f x * (Real.exp (-(t * R x)) * -R x))
    (bound := fun x => ‖f x‖ * (Real.exp |M| * |M|)) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
    (Eventually.of_forall fun t => hf.1.mul (hE t)) (by simpa using hf) (hf.1.mul ((hE 0).mul hR.neg))
    (ae_of_all _ fun x t ht => ?_) (hf.norm.mul_const _) (ae_of_all _ fun x t _ => ?_)
  · refine h.2.congr_deriv ?_
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, mul_neg]
    exact integral_neg _
  · have ht' : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
    have h1 : -(t * R x) ≤ |M| := by
      calc -(t * R x) ≤ |t * R x| := neg_le_abs _
        _ = |t| * |R x| := abs_mul _ _
        _ ≤ 1 * |M| := mul_le_mul ht' ((hM x).trans (le_abs_self M)) (abs_nonneg _) zero_le_one
        _ = |M| := one_mul _
    rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    gcongr
    exact (Real.norm_eq_abs _).le.trans ((hM x).trans (le_abs_self M))
  · have := (((hasDerivAt_id t).mul_const (R x)).neg.exp).const_mul (f x)
    refine this.congr_deriv ?_
    simp

variable [IsProbabilityMeasure μ]

theorem ins_generic {f R : Ω → ℝ} (hf : Integrable f μ) (hR : AEStronglyMeasurable R μ) {M : ℝ}
    (hM : ∀ x, |R x| ≤ M) :
    HasDerivAt (fun t => (∫ x, f x * Real.exp (-(t * R x)) ∂μ) / ∫ x, Real.exp (-(t * R x)) ∂μ)
        (-(∫ x, f x * R x ∂μ - (∫ x, f x ∂μ) * ∫ x, R x ∂μ)) 0 ∧
      HasDerivAt (fun t => -Real.log (∫ x, Real.exp (-(t * R x)) ∂μ)) (∫ x, R x ∂μ) 0 := by
  have hu := hasDerivAt_integral_exp hf hR hM
  have hw := hasDerivAt_integral_exp (integrable_const (1 : ℝ)) hR hM
  simp only [one_mul] at hw
  have hw0 : ∫ x, Real.exp (-(0 * R x)) ∂μ = 1 := by simp
  have hu0 : ∫ x, f x * Real.exp (-(0 * R x)) ∂μ = ∫ x, f x ∂μ := by simp
  constructor
  · refine (hu.div hw (by rw [hw0]; exact one_ne_zero)).congr_deriv ?_
    rw [hw0, hu0]
    ring
  · refine (hw.log (by rw [hw0]; exact one_ne_zero)).neg.congr_deriv ?_
    rw [hw0]
    ring

end Generic

theorem continuous_fieldOfCoord {N : ℕ} {L : ℕ+} :
    Continuous (fun x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => fieldOfCoord x) := by
  unfold fieldOfCoord
  fun_prop

theorem ins (N : ℕ) : M2.PolyBridge.Ins N := by
  intro Lc Lf Γ J P D R B _ _ hRm hM
  obtain ⟨M, hM⟩ := hM
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      applyJT J B + fieldOfCoord x := (continuous_const.add continuous_fieldOfCoord).measurable
  have hf : Integrable (fun x => M2.PolyBridge.polyFn P D (applyJT J B + fieldOfCoord x) B)
      (multivariateGaussian 0 (covMatT (N := N) Γ)) :=
    (Lib.Poly.integrable_gaussT Γ (Lib.Gaussian.polyF P D) (applyJT J B) B 1).congr (ae_of_all _ fun x => by simp [Lib.Poly.polyFn_eq])
  exact ins_generic hf (hRm.comp hmeas).aestronglyMeasurable (fun x => hM _)

end YMFlow.M2.Proofs.PolyBridge
