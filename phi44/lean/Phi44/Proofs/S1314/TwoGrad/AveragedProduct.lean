module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.ConditionalProductL2

/-!
# Averaging the product of a bounded test and a corrector

The conditional variance estimate and the corrector second
moment give the squared product bound at line 5319.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- A pointwise bound on the posterior variance combines
with the norm of the conditioned fluctuation. -/
public theorem backward_product_sq_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (θ u : TorusField (C.extSide e) → ℂ),
      MemLp θ 2 μ → MemLp u 2 μ →
      ∀ a v : ℝ, 0 ≤ a → 0 ≤ v →
      (∀ x, ‖θ x‖ ≤ a) → (∀ᵐ y ∂ν, C.condVarUp e d he θ y ≤ ENNReal.ofReal v) →
      sqNorm ν (C.condExpUp e d he (fun x => θ x * u x)) ≤
        ENNReal.ofReal (2 * a ^ 2) * sqNorm ν (C.condExpUp e d he u) +
        ENNReal.ofReal (2 * v) * sqNorm μ u := by
  intro C μ ν θ u hθ hu a v ha hv hbound hVar
  let K := C.stepLawUp e d he
  let P := C.condExpUp e d he
  obtain ⟨hm, hp, hb⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d he
  change ν.bind K = μ at hb
  let κ : Kernel (TorusField (C.extSide (e + d))) (TorusField (C.extSide e)) := ⟨K, hm⟩
  have hmk : IsMarkovKernel κ := ⟨hp⟩
  have heq : κ ∘ₘ ν = μ := hb
  have hprod : MemLp (fun x => θ x * u x) 2 μ := by
    refine (hu.const_mul (a : ℂ)).mono (hθ.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  have heθ := condExpUp_ae_posterior hD hCons b Q M mass g hg e d he θ hθ
  have hvK : ∀ᵐ y ∂ν, ∫ x, ‖θ x - ∫ z, θ z ∂κ y‖ ^ 2 ∂κ y ≤ v := by
    filter_upwards [hVar, heθ] with y hy hy'
    have hP : IsProbabilityMeasure (κ y) := hp y
    have hc : MemLp (fun x => θ x - ∫ z, θ z ∂κ y) 2 (κ y) := hy'.1.sub (memLp_const _)
    have hL := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc
    have hb' : (∫ x, ‖θ x - ∫ z, θ z ∂κ y‖ ^ 2 ∂κ y) =
        (C.condVarUp e d he θ y).toReal := by
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hL.aestronglyMeasurable |>.trans
        (congrArg ENNReal.toReal (lintegral_congr fun x => by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          rfl))
    rw [hb', ← ENNReal.toReal_ofReal hv]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  have hh := conditional_product_sq_le ν κ θ u (heq.symm ▸ hθ) (heq.symm ▸ hu) ha hv hbound hvK
  rw [heq] at hh
  have hF := condExpUp_ae_posterior hD hCons b Q M mass g hg e d he _ hprod
  have hU := condExpUp_ae_posterior hD hCons b Q M mass g hg e d he u hu
  have hEqL : sqNorm ν (P (fun x => θ x * u x)) =
      ∫⁻ y, ‖∫ x, θ x * u x ∂κ y‖ₑ ^ 2 ∂ν :=
    lintegral_congr_ae (hF.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hy.2)
  have hEqR : sqNorm ν (P u) = ∫⁻ y, ‖∫ x, u x ∂κ y‖ₑ ^ 2 ∂ν :=
    lintegral_congr_ae (hU.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hy.2)
  rw [hEqL, hEqR]
  exact hh

end Phi44.Proofs.TwoGrad
