module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Proofs.Foundations.DiffusionOrder.MonotoneClass
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Forced.Compare
import Phi44Eps.Proofs.Foundations.Noise.WithInitialField
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The semigroup of a diffusion preserves order

`DiffusionPreservesOrder.Stmt` (paper `paper/phi44eps.tex`, lines 6146, 6207). The entries off the diagonal of the derivative `-Bᵀ B ∂²U` of the drift are nonnegative, so the drift at a site does not
decrease if the field increases at the other sites (`drift_le`). By `forcedEquationCompare` the flow is increasing in the initial value for almost every path of the noise, and so is the mean of an
increasing function over the flow, on the set of full measure where it converges. The resolvent is an average of the semigroup, and the classes with an increasing representative are a closed convex set.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

namespace DiffusionOrder

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem spinHessian_symm {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (φ : X → ℝ) (x y : X) : spinHessian U φ x y = spinHessian U φ y x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ U) φ := (hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero φ
  have h (a b : X) : spinHessian U φ a b = fderiv ℝ (fderiv ℝ U) φ (Pi.single a 1) (Pi.single b 1) := by
    simp only [spinHessian, spinGradient]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hU.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- The drift at the site `x` does not decrease if the field increases at the other sites. -/
private theorem drift_le {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hoff : ∀ φ x y, x ≠ y → ((Bᵀ * B) * spinHessian U φ) x y ≤ 0) {φ ψ : X → ℝ} {x : X} (h : φ ≤ ψ)
    (hx : φ x = ψ x) : diffusionDrift B U φ x ≤ diffusionDrift B U ψ x := by
  let D := Bᵀ * B
  let d := ψ - φ
  let z : ℝ → X → ℝ := fun t => φ + t • d
  have hd (y : X) : 0 ≤ d y := sub_nonneg.2 (h y)
  have hdx : d x = 0 := sub_eq_zero.2 hx.symm
  have hz (t : ℝ) : HasDerivAt z d t := by
    have h1 := ((hasDerivAt_id t).smul_const d).const_add φ
    rw [one_smul] at h1
    exact h1
  have hg (t : ℝ) (y : X) : HasDerivAt (fun s => spinGradient U (z s) y) (∑ w, d w * spinHessian U (z t) w y) t := by
    have hc : ContDiff ℝ 1 fun ψ => spinGradient U ψ y := (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have h1 := ((hc.differentiable one_ne_zero) (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
    have e : fderiv ℝ (fun ψ => spinGradient U ψ y) (z t) d = ∑ w, d w * spinHessian U (z t) w y := by
      have hs : d = ∑ w, d w • Pi.single w (1 : ℝ) := by
        simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
      conv_lhs => rw [hs]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, spinHessian]
    rwa [e] at h1
  let F : ℝ → ℝ := fun t => -∑ y, D x y * spinGradient U (z t) y
  have hF (t : ℝ) : HasDerivAt F (-∑ y, D x y * ∑ w, d w * spinHessian U (z t) w y) t :=
    (HasDerivAt.fun_sum fun y _ => (hg t y).const_mul (D x y)).neg
  have hm := monotone_of_hasDerivAt_nonneg hF fun t => by
    have e : ∑ y, D x y * ∑ w, d w * spinHessian U (z t) w y = ∑ w, d w * (D * spinHessian U (z t)) x w := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
      rw [spinHessian_symm hU (z t) w y]
      ring
    rw [Pi.zero_apply, e, neg_nonneg]
    refine Finset.sum_nonpos fun w _ => ?_
    by_cases hw : x = w
    · rw [← hw, hdx, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hd w) (hoff _ x w hw)
  have h01 := hm (zero_le_one (α := ℝ))
  have h0 : z 0 = φ := by simp [z]
  have h1 : z 1 = ψ := by simp [z, d]
  simp only [F, h0, h1] at h01
  exact h01

/-- The flow of the diffusion exists on some probability space. -/
private theorem exists_flow {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ), IsProbabilityMeasure P ∧ IsDiffusionFlow B U W Φ P := by
  have hprob := hU.isProbabilityMeasure
  obtain ⟨Ω, mΩ, P, W, φ₀, hP, hdata⟩ := noiseWithInitialField X (gibbsMeasure U)
  have hex (ω : Ω) (u₀ : X → ℝ) : ∃ u : ℝ≥0 → X → ℝ, (∀ x, Continuous fun t => W x t ω) → u 0 = u₀ ∧ IsDiffusionPath B U (noisePath W ω) u := by
    by_cases h : ∀ x, Continuous fun t => W x t ω
    · obtain ⟨u, hu, -⟩ := (diffusionPathExistsUnique X B U hB hU.contDiff hU.semiconvex).2 (noisePath W ω) h u₀
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Φ hΦ using hex
  exact ⟨Ω, mΩ, P, W, Φ, hP, hdata.noise, (Reversible.ae_continuous_noise hdata.noise).mono fun ω hω u₀ => hΦ ω u₀ hω⟩

end DiffusionOrder

open DiffusionOrder in
/-- **The semigroup of a diffusion preserves order**, and so does its resolvent. -/
public theorem diffusionPreservesOrder : Phi44Eps.DiffusionPreservesOrder.Stmt := by
  intro X _ _ B U hB hU hoff f hf hmono
  have hprob := hU.isProbabilityMeasure
  have hμ : volume ≪ gibbsMeasure U :=
    withDensity_absolutelyContinuous' (Real.measurable_exp.comp hU.contDiff.continuous.measurable.neg).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun φ => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  obtain ⟨Ω, _, P, W, Φ, hP, hΦ⟩ := exists_flow hB hU
  have hdis := (diffusionPathExistsUnique X B U hB hU.contDiff hU.semiconvex).1
  -- the flow is increasing in the initial value
  have hflow : ∀ᵐ ω ∂P, ∀ u v : X → ℝ, u ≤ v → ∀ t, Φ ω u t ≤ Φ ω v t := by
    filter_upwards [hΦ.solution] with ω hω u v huv
    exact forcedEquationCompare X _ _ hdis.continuous hdis.continuous hdis.locallyLipschitz (fun _ _ _ _ h hx => drift_le hU.contDiff hoff h hx) _ _ _ (hω u).2 (hω v).2
      (by rwa [(hω u).1, (hω v).1])
  have key (t : ℝ) (ht : 0 ≤ t) : diffusionSemigroup B (gibbsMeasure U) t (hf.toLp f) ∈ increasingClass (gibbsMeasure U) := by
    lift t to ℝ≥0 using ht
    have h := (diffusionSemigroupOfDynamics X B U hB hU Ω P W).2 Φ hΦ f hf t
    obtain ⟨g, hg, hgA⟩ := exists_monotone_eqOn hμ (A := {u | Integrable (fun ω => f (Φ ω u t)) P}) (h.mono fun _ hu => hu.1) (F := flowAverage Φ P t f)
      fun u hu v hv huv => integral_mono_ae hu hv (hflow.mono fun ω hω => hmono (hω u v huv t))
    exact ⟨g, hg, h.mono fun u hu => hu.2.trans (hgA hu.1).symm⟩
  refine ⟨key, fun κ hκ => ?_⟩
  obtain ⟨-, -, -, -, hn, hc, hr⟩ := (diffusionSemigroupProperties X B U hB hU.contDiff (gibbsMeasure U) rfl hprob).2 (hf.toLp f)
  rw [hr κ hκ]
  exact integral_mem_increasingClass hμ hκ hc hn key

end Phi44Eps.Proofs
