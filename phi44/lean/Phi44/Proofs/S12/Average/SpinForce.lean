module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Exist.IntegrationByParts
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S8b.Exports.WaveGenerator
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Generator domain of the spin wave and its force

The linear wave in the base increment at paper line 4239 has a polynomial
force. These domain facts permit testing the short-length limit with the
projected force itself.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff Matrix

namespace Phi44.Proofs.Average

open S12Exist

variable {N : ℕ} [NeZero N]

private theorem hess_memLp (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy N mass g)) (i j : TorusSite N) :
    MemLp (fun φ => hessian (gibbsEnergy N mass g) φ i j) 2 (torusGibbs N mass g) := by
  let μ := torusGibbs N mass g
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  simp_rw [← TwoGrad.gibbsHessian_eq mass g]
  by_cases hij : i = j
  · subst j
    simp only [gibbsHessian, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq]
    have h₁ : MemLp (fun _ => -laplacian N i i) 2 μ := memLp_const _
    have h₂ : MemLp (fun _ => mass) 2 μ := memLp_const _
    exact h₁.add (h₂.add ((torusPower_memLp mass g hg hd i 2).const_mul (3 * g)))
  · simp only [gibbsHessian, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_ne _ hij, add_zero]
    exact memLp_const _

/-- The linear wave is in the domain of the spin generator. Its generator
value also has a square-integrable weak gradient. -/
public theorem spin_wave_domains (hD : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g) (k : TorusSite N) :
    let H := gibbsEnergy N mass g
    let μ := torusGibbs N mass g
    let X := wave k
    let P := generator H X
    IsWeakGenerator μ X (fun _ => waveCoeff k) P ∧ IsWeakGrad μ P (classicalGrad P) := by
  intro H μ X P
  have hd := torusDensity hD mass g hg (L := N)
  have hH := smoothEnergy mass g (L := N)
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hX : MemLp X 2 μ := wave_memLp (fun i => by
    simpa only [pow_one] using torusPower_memLp mass g hg hd i 1) k
  have hscore (i : TorusSite N) : MemLp (sitePartial i H) 2 μ := score_memLp mass g hg hd i
  have hsc (i : TorusSite N) : MemLp (fun φ => (sitePartial i H φ : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (hscore i)
  have hP : MemLp P 2 μ := by
    rw [show P = fun φ => -∑ i, (sitePartial i H φ : ℂ) * waveCoeff k i from
      funext (exports_generator_wave H k)]
    exact (memLp_finsetSum _ (fun i _ => (hsc i).mul_const _)).neg
  refine ⟨⟨waveWeakGrad hX, hP, ?_⟩, ?_⟩
  · intro f V hf
    have hgI (i : TorusSite N) : Integrable (fun φ => conj (V φ i) * waveCoeff k i) μ :=
      OneForm.integrableInner (hf.2.1 i) (memLp_const _)
    have hP₀ : ∀ φ, P φ = -∑ i, (sitePartial i H φ : ℂ) * waveCoeff k i :=
      exports_generator_wave H k
    unfold l2InnerField l2Inner
    simp_rw [hP₀, mul_neg, Finset.mul_sum, ← mul_assoc, integral_neg, neg_neg]
    rw [integral_finsetSum _ (fun i _ => hgI i), integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, integral_mul_const]
      congr 1
      have hh := meanGradient_eq_score hH hd hf i (hscore i)
      unfold meanField l2Inner at hh
      have hconj := congrArg (fun z : ℂ => conj z) hh
      have hleft := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm ((hf.2.1 i).integrable (by norm_num))
      have hright := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (OneForm.integrableInner (hsc i) hf.1)
      change (∫ φ, conj (V φ i) ∂μ) = conj (∫ φ, V φ i ∂μ) at hleft
      change (∫ φ, conj (conj (sitePartial i H φ : ℂ) * f φ) ∂μ) =
        conj (∫ φ, conj (sitePartial i H φ : ℂ) * f φ ∂μ) at hright
      rw [hleft]
      have h' := hconj.trans hright.symm
      simpa only [map_mul, Complex.conj_ofReal, mul_comm, μ, H, gibbsLaw, torusGibbs] using h'

    · intro i _
      have h := (OneForm.integrableInner hf.1 (hsc i)).mul_const (waveCoeff k i)
      simpa only [Complex.conj_ofReal] using h
  · have hPd : Differentiable ℝ P := by
      rw [show P = -(∑ i, fun φ => (sitePartial i H φ : ℂ) * waveCoeff k i) by
        funext φ
        simp only [Pi.neg_apply, Finset.sum_apply, exports_generator_wave, P, X]]
      apply Differentiable.neg
      refine Differentiable.sum fun i _ => ?_
      have hsi : ContDiff ℝ ∞ (sitePartial i H) :=
        (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact (Complex.ofRealCLM.differentiable.comp (hsi.differentiable (by simp))).mul_const _
    refine Lift.weakGradOfDifferentiable hH.continuous hd hPd hP fun i => ?_
    rw [show partialAt P i = fun φ => -∑ j, (hessian H φ i j : ℂ) * waveCoeff k j from
      funext (exports_partialAt_generator_wave hH k i)]
    exact (memLp_finsetSum _ fun j _ => (Complex.ofRealCLM.comp_memLp' (hess_memLp mass g hg hd i j)).mul_const _).neg

end Phi44.Proofs.Average
