module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.ConditionalSquared
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-! Integrating (T2) against the last marginal, as used in lines 4379–4381. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

theorem integrated_transfer_variance (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (e d : ℕ) (he : e + (d + 1) ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (F : TorusField (C.extSide e) → ℂ) (V : TorusField (C.extSide e) → TorusSite (C.extSide e) → ℂ),
      IsWeakGrad (C.extLaw e) F V → ∀ A : ℝ≥0∞,
      (∀ ψ, C.condVarUp e (d + 1) he F ψ ≤
        A * C.condSqUp e (d + 1) he (fun φ => ∑ x, ‖V φ x‖ₑ ^ 2) ψ) →
      (∫⁻ ψ, C.condVarUp e (d + 1) he F ψ ∂C.extLaw (e + (d + 1))) ≤
        A * sqNormField (C.extLaw e) V := by
  intro C F V hV A h
  let S := fun φ : TorusField (C.extSide e) => ∑ x, ‖V φ x‖ₑ ^ 2
  have hm (x : TorusSite (C.extSide e)) : AEMeasurable (fun φ => ‖V φ x‖ₑ ^ 2) (C.extLaw e) :=
    ((hV.2.1 x).aestronglyMeasurable.aemeasurable.enorm).pow_const _
  have hS : AEMeasurable S (C.extLaw e) := by dsimp only [S]; fun_prop
  obtain ⟨hK, _, hM⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e (d + 1) he
  have hM' : (C.extLaw (e + (d + 1))).bind (C.stepLawUp e (d + 1) he) = C.extLaw e := hM
  have hmeas : AEMeasurable S ((C.extLaw (e + (d + 1))).bind (C.stepLawUp e (d + 1) he)) := hM'.symm ▸ hS
  have hcond := condSqUp_eq_posterior_ae hD hCons b Q M mass g hg e (d + 1) he S hS
  calc
    _ ≤ ∫⁻ ψ, A * (∫⁻ φ, S φ ∂C.stepLawUp e (d + 1) he ψ) ∂C.extLaw (e + (d + 1)) := by
      apply lintegral_mono_ae
      filter_upwards [hcond] with ψ hψ
      rw [← hψ]
      exact h ψ
    _ = A * (∫⁻ φ, S φ ∂(C.extLaw (e + (d + 1))).bind (C.stepLawUp e (d + 1) he)) := by
      have ha : AEMeasurable (fun ψ => ∫⁻ φ, S φ ∂C.stepLawUp e (d + 1) he ψ)
          (C.extLaw (e + (d + 1))) :=
        (Measure.aemeasurable_lintegral hmeas).comp_aemeasurable hK.aemeasurable
      exact (lintegral_const_mul'' A ha).trans
        (congrArg (A * ·) (Measure.lintegral_bind hK.aemeasurable hmeas).symm)
    _ = _ := by rw [hM']; rfl

end Phi44.Proofs.S12Step
