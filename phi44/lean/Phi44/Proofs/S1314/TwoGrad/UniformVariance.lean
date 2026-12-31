module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.ConditionalSquared
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Uniform conditional variance of a bounded-gradient test

The pointwise version of (T2) applied to the lifted amplitude
gives the variance used at line 5317.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

/-- Uniformly bounded squared gradient implies a uniformly
bounded reverse conditional variance. -/
public theorem transfer_uniform_variance (hT : TransferOfGradients.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1)
        (f : TorusField (Ch.extSide e) → ℂ) (V : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
        IsWeakGrad (Ch.extLaw e) f V →
        ∀ A : ℝ, 0 ≤ A → (∀ φ, ∑ x, ‖V φ x‖ ^ 2 ≤ A) →
          ∀ᵐ ψ ∂Ch.extLaw (e + (d + 1)),
            Ch.condVarUp e (d + 1) h f ψ ≤
              ENNReal.ofReal (C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2 * A) := by
  refine MobilityAux.tunedEventually_mono ?_ hT
  intro D hD'
  obtain ⟨_,_,C,hC,hT⟩ := hD'
  refine ⟨C,hC,?_⟩
  filter_upwards [hT] with g hTg
  intro hg T M hM Ch J hJ e d h f V hf A ha hA
  let F (φ : TorusField (Ch.extSide e)) := ∑ x, ‖V φ x‖ₑ ^ 2
  let r := (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹
  have hm (x) : AEMeasurable (fun φ => ‖V φ x‖ₑ ^ 2) (Ch.extLaw e) :=
    ((hf.2.1 x).aestronglyMeasurable.aemeasurable.enorm).pow_const _
  have hF : AEMeasurable F (Ch.extLaw e) := by dsimp only [F]; fun_prop
  have hF' (φ : TorusField (Ch.extSide e)) : F φ ≤ ENNReal.ofReal A := by
    have hh := ENNReal.ofReal_le_ofReal (hA φ)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hh
    simpa only [F, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hh
  have hT₂ := (hTg T M hM J hJ e d h).2.2 f V hf
  have hP := (backwardLaw_marginal hD hCons D.b D.Q M (T.lam M) g hg e (d + 1) h).2.1
  filter_upwards [condSqUp_eq_posterior_ae hD hCons D.b D.Q M (T.lam M) g hg e (d + 1) h F hF]
    with ψ hψ
  have := hP ψ
  have hA' : Ch.condSqUp e (d + 1) h F ψ ≤ ENNReal.ofReal A := by
    rw [hψ]
    exact (lintegral_mono hF').trans_eq (by simp)
  have ht : Ch.condVarUp e (d + 1) h f ψ ≤ ENNReal.ofReal (C * r ^ 2) * Ch.condSqUp e (d + 1) h F ψ :=
    hT₂ ψ
  refine ht.trans ((mul_le_mul' le_rfl hA').trans_eq ?_)
  exact (ENNReal.ofReal_mul (mul_nonneg hC.le (sq_nonneg _))).symm

end Phi44.Proofs.TwoGrad
