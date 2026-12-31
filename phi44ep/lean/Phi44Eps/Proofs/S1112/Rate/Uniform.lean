module

public import Phi44Eps.Proofs.S1112.Rate.Tests
import Phi44Eps.Proofs.S1112.Moments.TestFunction
import Phi44Eps.Proofs.S1112.Moments.Observation
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# Exponential moments and convergence of averages

Paper lines 4068 and 4072. The Gaussian bound and the uniform second moment
bound give the exponential moment at twice the argument. Symmetry gives
the lower bound one for the Laplace transform.
-/

public section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

open ScalingMoments GrowingSource

variable {ε R a M : ℝ} {g : ℝ≥0∞}

/-- The absolute quadratic form is the second moment of the average with
the absolute test. -/
private theorem absQuadratic_eq {μ : Measure Field} (hμ : HasExpMoments μ) (S : Finset Site) (f : Field) :
    absQuadratic μ S f = ∫ φ, linearSum S (fun x => |f x|) φ ^ 2 ∂μ := by
  have hi (x y : Site) : Integrable (fun φ : Field => |f x| * (φ x * φ y) * |f y|) μ :=
    ((((isLocal_apply x).mul (isLocal_apply y)).integrable hμ).const_mul _).mul_const _
  have e (φ : Field) : linearSum S (fun x => |f x|) φ ^ 2 = ∑ x ∈ S, ∑ y ∈ S, |f x| * (φ x * φ y) * |f y| := by
    rw [sq, linearSum, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  exact sum_congr rfl fun y _ => by rw [integral_mul_const, integral_const_mul, pairMoment]

theorem critical_exp_bound (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) {f : Space → ℝ} (hf : SupportedInCube a f) (s : ℝ) {B : ℝ}
    (hB : ∫ φ, rescaledField ε R (fun x => |f x|) φ ^ 2 ∂criticalLaw ε g ≤ B) :
    Integrable (fun φ => Real.exp (s * rescaledField ε R f φ)) (criticalLaw ε g) ∧
      ∫ φ, Real.exp (s * rescaledField ε R f φ) ∂criticalLaw ε g ≤ Real.exp (s ^ 2 * B / 2) := by
  let lam := criticalMass ε g
  let μ := criticalLaw ε g
  let S := testBox a R
  let t := unitSource ε R f
  have hJ : IsInteractionKernel (interactionKernel ε lam 0) := by
    simpa [cutKernelTop] using LatticeChain.isInteractionKernel_free hε lam
  have hG := (freeStateInequalities g (-lam) _ hgb hJ).2
  have hμ : HasExpMoments μ := hG.expMoments
  have hlin (φ : Field) : linearSum S (s • t) φ = s * rescaledField ε R f φ := by
    rw [rescaledField_eq hf hR]
    simp only [linearSum, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, S, t]
  have hQ : absQuadratic μ S (s • t) =
       s ^ 2 * ∫ φ, rescaledField ε R (fun x => |f x|) φ ^ 2 ∂μ := by
    rw [absQuadratic_eq hμ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    have hf' : SupportedInCube a (fun x => |f x|) := fun x hx => by change |f x| = 0; rw [hf x hx, abs_zero]
    change linearSum S (fun x => |(s • t) x|) φ ^ 2 = s ^ 2 * rescaledField ε R (fun x => |f x|) φ ^ 2
    rw [rescaledField_eq hf' hR]
    have eq : linearSum S (fun x => |(s • t) x|) φ =
        |s| * linearSum S (unitSource ε R (fun x => |f x|)) φ := by
      simp only [linearSum, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, mul_sum, t, unitSource,
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hR) _)]
    rw [eq, mul_pow, sq_abs]
  have hI := (isLocal_exp_linearSum S (s • t)).integrable hμ
  have hG' := (hG.gaussian S (s • t)).2
  simp only [hlin] at hI hG'
  exact ⟨hI, hG'.trans (Real.exp_le_exp.2 (by change absQuadratic μ S (s • t) / 2 ≤ _; rw [hQ]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) zero_le_two))⟩

theorem critical_exp_ge_one (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 1 ≤ R) {f : Space → ℝ} (hf : SupportedInCube a f) :
    1 ≤ ∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g := by
  let lam := criticalMass ε g
  let μ := criticalLaw ε g
  let S := testBox a R
  let t := unitSource ε R f
  have hJ : IsInteractionKernel (interactionKernel ε lam 0) := by
    simpa [cutKernelTop] using LatticeChain.isInteractionKernel_free hε lam
  have hG := (freeStateInequalities g (-lam) _ hgb hJ).2
  have hμ : HasExpMoments μ := hG.expMoments
  have hP := hμ.1
  have hflip : μ.map (fun φ => -φ) = μ := spinFlip.2 g (-lam) _ hgb hJ
  have hloc := isLocal_linearSum S t
  have hl (φ : Field) : linearSum S t (-φ) = -linearSum S t φ := by
    simp only [linearSum, Pi.neg_apply, mul_neg, sum_neg_distrib]
  have hmean : ∫ φ, linearSum S t φ ∂μ = 0 := by
    have e := integral_map (show Measurable (fun φ : Field => -φ) from measurable_neg).aemeasurable hloc.continuous.aestronglyMeasurable (μ := μ)
    rw [hflip] at e
    simp only [hl, integral_neg] at e
    linarith
  rw [show (fun φ => Real.exp (rescaledField ε R f φ)) = fun φ => Real.exp (linearSum S t φ) from funext fun φ => congrArg Real.exp (rescaledField_eq hf hR φ)]
  have he := (isLocal_exp_linearSum S t).integrable hμ
  change 1 ≤ ∫ φ, Real.exp (linearSum S t φ) ∂μ
  have := integral_mono ((hloc.integrable hμ).add (integrable_const 1)) he (fun φ => Real.add_one_le_exp (linearSum S t φ))
  change (∫ φ, linearSum S t φ + 1 ∂μ) ≤ _ at this
  rwa [integral_add (hloc.integrable hμ) (integrable_const 1), hmean, integral_const, probReal_univ, smul_eq_mul, one_mul, zero_add] at this

theorem laplace_converges {f : Space → ℝ} (hf : SupportedInCube a f)
    (h : ConvergesWithMoments (fun R : ℝ => rescaledLaw ε g R (fun _ : Fin 1 => f)) atTop
      (scalingLaw ε fun _ : Fin 1 => f)) :
    Integrable (fun y => Real.exp y) (scalingLaw₁ ε f) ∧
      Tendsto (fun R : ℝ => ∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g)
        atTop (𝓝 (∫ y, Real.exp y ∂scalingLaw₁ ε f)) := by
  let F : (Fin 1 → ℝ) → ℝ := fun y => Real.exp (y 0)
  have hc : Continuous F := Real.continuous_exp.comp (continuous_apply 0)
  have hb : ExpBounded F := by
    refine ⟨1, fun y => ?_⟩
    simp only [F, abs_of_nonneg (Real.exp_nonneg _), Fin.sum_univ_one, one_mul]
    exact Real.exp_le_exp.2 (le_abs_self _)
  obtain ⟨hi, -, ht⟩ := h F hc hb
  have heval : Measurable (fun y : Fin 1 → ℝ => y 0) := measurable_pi_apply 0
  have hexp : Measurable (Real.exp : ℝ → ℝ) := Real.continuous_exp.measurable
  have hmap : (∫ y, Real.exp y ∂scalingLaw₁ ε f) = ∫ y, F y ∂scalingLaw ε (fun _ : Fin 1 => f) :=
    integral_map heval.aemeasurable hexp.aestronglyMeasurable
  refine ⟨(integrable_map_measure hexp.aestronglyMeasurable heval.aemeasurable).2 hi, ?_⟩
  rw [hmap]
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hm : Measurable (fun (φ : Field) (_ : Fin 1) => rescaledField ε R f φ) := Measurable.of_eval fun _ => by
    simp only [rescaledField_eq hf hR]
    exact (isLocal_linearSum _ _).continuous.measurable
  exact integral_map (μ := criticalLaw ε g) hm.aemeasurable hc.aestronglyMeasurable

end Phi44Eps.Proofs.AverageRates
