module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
import Phi44Eps.Proofs.Foundations.GaussianParts.Transition
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance

/-!
# Conditional means given the spins

Paper `paper/phi44eps.tex`, lines 7926–7937, for the proof of Lemma 18.5(i). Let `τ` map the product of the law `μ` of the spins and of the law `ν` of the noise to the law `μ'` of the observation.
* `sq_mean_le`: Jensen's inequality `𝔼[E[f(η) | φ]²] ≤ 𝔼[f(η)²]`.
* `exists_transition`: `FormDomainTransition.Stmt` for laws that are equal to Gibbs measures.
* `response_le_energy`: the response is at most the energy of every function of the form domain (e.vol.min).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ToSpins

section Mean

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] {μ : Measure A} {ν : Measure B} {μ' : Measure E} {τ : A × B → E}

/-- What holds for almost every `η` holds for almost every `φ` and almost every noise. -/
theorem ae_ae_of_ae [SFinite ν] (hτ : MeasurePreserving τ (μ.prod ν) μ') {p : E → Prop} (h : ∀ᵐ η ∂μ', p η) : ∀ᵐ φ ∂μ, ∀ᵐ z ∂ν, p (τ (φ, z)) :=
  Measure.ae_ae_of_ae_prod (hτ.quasiMeasurePreserving.ae h)

/-- For almost every `φ` a function in `L²` is in `L²` as a function of the noise. -/
theorem ae_memLp_slice [SFinite μ] [SFinite ν] (hτ : MeasurePreserving τ (μ.prod ν) μ') {f : E → ℝ} (hf : MemLp f 2 μ') : ∀ᵐ φ ∂μ, MemLp (fun z => f (τ (φ, z))) 2 ν := by
  have h1 := hf.comp_measurePreserving hτ
  filter_upwards [h1.integrable_sq.prod_right_ae, h1.aestronglyMeasurable.prodMk_left] with φ h2 h3
  exact (memLp_two_iff_integrable_sq h3).2 h2

/-- Jensen's inequality for the conditional mean. -/
theorem sq_mean_le [SFinite μ] [IsProbabilityMeasure ν] (hτ : MeasurePreserving τ (μ.prod ν) μ') {f : E → ℝ} (hf : MemLp f 2 μ') :
    Integrable (fun φ => (∫ z, f (τ (φ, z)) ∂ν) ^ 2) μ ∧ ∫ φ, (∫ z, f (τ (φ, z)) ∂ν) ^ 2 ∂μ ≤ ∫ η, f η ^ 2 ∂μ' := by
  have h1 := hf.comp_measurePreserving hτ
  have hi : Integrable (fun φ => ∫ z, f (τ (φ, z)) ^ 2 ∂ν) μ := h1.integrable_sq.integral_prod_left
  have hle : ∀ᵐ φ ∂μ, (∫ z, f (τ (φ, z)) ∂ν) ^ 2 ≤ ∫ z, f (τ (φ, z)) ^ 2 ∂ν := by
    filter_upwards [ae_memLp_slice hτ hf] with φ hφ
    have h2 := variance_nonneg (fun z => f (τ (φ, z))) ν
    rw [variance_eq_sub hφ] at h2
    simpa using h2
  have hm : AEStronglyMeasurable (fun φ => ∫ z, f (τ (φ, z)) ∂ν) μ := h1.aestronglyMeasurable.integral_prod_right'
  have hi' : Integrable (fun φ => (∫ z, f (τ (φ, z)) ∂ν) ^ 2) μ := hi.mono' (hm.pow 2) (hle.mono fun φ h => by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨hi', (integral_mono_ae hi' hi hle).trans_eq ?_⟩
  have h3 : ∫ p, f (τ p) ^ 2 ∂μ.prod ν = ∫ η, f η ^ 2 ∂μ' := by
    have h4 : AEStronglyMeasurable (fun η => f η ^ 2) ((μ.prod ν).map τ) := by
      rw [hτ.map_eq]
      exact hf.aestronglyMeasurable.pow 2
    rw [← hτ.map_eq, integral_map hτ.measurable.aemeasurable h4]
  rw [← h3]
  exact (integral_prod _ h1.integrable_sq).symm

end Mean

section Form

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `FormDomainTransition.Stmt` for a law `μ` of the spins and the law `μ'` of `A φ + ζ`. -/
theorem exists_transition {μ μ' : Measure (X → ℝ)} {U U' : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hU' : ContDiff ℝ 2 U') (hμ : μ = gibbsMeasure U) (hμ' : μ' = gibbsMeasure U') (hP : IsProbabilityMeasure μ)
    {A S : Matrix X X ℝ} (hS : S.PosSemidef) (hlaw : (μ.prod (centredGaussian S)).map (fun p => 0 + A *ᵥ p.1 + p.2) = μ') {u : Lp ℝ 2 μ'} {V : Lp (EuclideanSpace ℝ X) 2 μ'}
    (h : InFormDomain μ' u V) : ∃ (F : Lp ℝ 2 μ) (V' : Lp (EuclideanSpace ℝ X) 2 μ), InFormDomain μ F V' ∧ (∀ᵐ φ ∂μ, F φ = ∫ z, u (0 + A *ᵥ φ + z) ∂centredGaussian S) ∧
      ∀ᵐ φ ∂μ, (V' φ).ofLp = Aᵀ *ᵥ fun y => ∫ z, (V (0 + A *ᵥ φ + z)).ofLp y ∂centredGaussian S := by
  subst hμ hμ'
  exact formDomainTransition X X U U' A S 0 hU hU' hP hS hlaw u V h

/-- The response is at most the energy of every function of the form domain. -/
theorem response_le_energy {μ : Measure (X → ℝ)} {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hμ : μ = gibbsMeasure U) (hP : IsProbabilityMeasure μ) {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) {κ : ℝ}
    (hκ : 0 < κ) {F : Lp ℝ 2 μ} {V : Lp (EuclideanSpace ℝ X) 2 μ} (h : InFormDomain μ F V) :
    diffusionResponse 1 μ κ f ≤ ∫ φ, (f φ - F φ) ^ 2 ∂μ + κ⁻¹ * ∫ φ, ∑ x, (V φ).ofLp x ^ 2 ∂μ := by
  subst hμ
  obtain ⟨Vs, -, -, h1⟩ := resolventEquation X 1 U (by simp) hU hP (hf.toLp f) κ hκ
  have h2 := (h1 F V h).2
  have e1 : diffusionResponse 1 (gibbsMeasure U) κ f = diffusionResponse 1 (gibbsMeasure U) κ (hf.toLp f) := by
    simp only [diffusionResponse]
    refine iInf_congr fun G => congrArg (· + _) (integral_congr_ae ?_)
    filter_upwards [hf.coeFn_toLp] with φ hφ
    rw [hφ]
  have e2 : ‖hf.toLp f - F‖ ^ 2 = ∫ φ, (f φ - F φ) ^ 2 ∂gibbsMeasure U := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp f) F, hf.coeFn_toLp] with φ h3 h4
    rw [h3, Pi.sub_apply, h4, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have e3 (W : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) : gradientEnergy 1 (gibbsMeasure U) W = ∫ φ, ∑ x, (W φ).ofLp x ^ 2 ∂gibbsMeasure U := by
    simp only [gradientEnergy, Matrix.one_mulVec, normSq]
  rw [e2, e3, e3] at h2
  rw [e1, h2, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) (integral_nonneg fun φ => Finset.sum_nonneg fun x _ => sq_nonneg _)))

/-- The noise is centred. -/
theorem integral_centredGaussian_apply (S : Matrix X X ℝ) (x : X) : Integrable (fun z : X → ℝ => z x) (centredGaussian S) ∧ ∫ z, z x ∂centredGaussian S = 0 := by
  have h1 : Integrable (fun y : EuclideanSpace ℝ X => y) (multivariateGaussian 0 S) := IsGaussian.integrable_id
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm h1
  rw [integral_id_multivariateGaussian] at h2
  have hm : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (multivariateGaussian 0 S) := (WithLp.measurable_ofLp 2 _).aemeasurable
  refine ⟨(integrable_map_measure (measurable_pi_apply x).aestronglyMeasurable hm).2 ((EuclideanSpace.proj (𝕜 := ℝ) x).integrable_comp h1), ?_⟩
  rw [centredGaussian, integral_map hm (measurable_pi_apply x).aestronglyMeasurable]
  simpa using h2

end Form

end Phi44Eps.Proofs.ToSpins
