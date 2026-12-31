module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Step.SpinVariance
import Phi44.Proofs.S12.Step.Variance
import Phi44.Proofs.S1314.TwoGrad.RareEventShift

/-! The old part of the spin response contributes only its second moment
to the conditional fluctuation, paper lines 4379–4381. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

private theorem enorm_add_sq_le (a b : ℂ) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have hh : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans (by
      nlinarith only [sq_nonneg (‖a‖ - ‖b‖)])
  have he := ENNReal.ofReal_le_ofReal hh
  simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖a‖ ^ 2)
      (by positivity : 0 ≤ 2 * ‖b‖ ^ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using he

theorem spins_variance_comparison (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let ν := levelLaw b Q M mass g j
    ∀ F U : TorusField (C.side 0) → ℂ, MemLp F 2 (C.extLaw 0) → MemLp U 2 (C.extLaw 0) →
      (∫⁻ ψ, ∫⁻ φ, ‖(F φ + U φ) - C.spinsTo j hj (F + U) ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν) ≤
        2 * (∫⁻ ψ, ∫⁻ φ, ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν) +
          2 * sqNorm (C.extLaw 0) U := by
  intro C ν F U hF hU
  let K := C.spinsLawGiven j hj
  let V (ψ : TorusField (C.side j)) := ∫⁻ φ, ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2 ∂K ψ
  let B (φ : TorusField (C.side 0)) := ‖U φ‖ₑ ^ 2
  obtain ⟨hK, hM⟩ := spinsLawGiven_marginal hD hCons b Q M mass g hg j hj
  have hm : ν.bind K = C.extLaw 0 := hM
  have hB : AEMeasurable B (ν.bind K) :=
    hm.symm ▸ hU.aestronglyMeasurable.aemeasurable.enorm.pow_const _
  have hnew : ∀ᵐ ψ ∂ν, MemLp F 2 (K ψ) ∧ C.spinsTo j hj F ψ = ∫ φ, F φ ∂K ψ :=
    spinsTo_ae_posterior hD hCons hg j hj F hF
  have htot : ∀ᵐ ψ ∂ν, MemLp (F + U) 2 (K ψ) ∧
      C.spinsTo j hj (F + U) ψ = ∫ φ, (F + U) φ ∂K ψ :=
    spinsTo_ae_posterior hD hCons hg j hj (F + U) (hF.add hU)
  calc
    _ ≤ ∫⁻ ψ, 2 * V ψ + 2 * (∫⁻ φ, B φ ∂K ψ) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hnew, htot, hK.aemeasurable.ae_of_bind hB] with ψ hψ hψ' hBψ
      let : IsProbabilityMeasure (K ψ) :=
        (hDom b Q M mass g hg 0 j (by omega) (castField (C.extSide_spins j).symm ψ)).1
      have hAψ : AEMeasurable (fun φ => ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2) (K ψ) :=
        ((hψ.1.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable.enorm).pow_const _
      have hsplit := conditional_sq_error hψ'.1 (C.spinsTo j hj F ψ)
      have hprev : (∫⁻ φ, ‖(F φ + U φ) - C.spinsTo j hj (F + U) ψ‖ₑ ^ 2 ∂K ψ) ≤
          ∫⁻ φ, ‖(F φ + U φ) - C.spinsTo j hj F ψ‖ₑ ^ 2 ∂K ψ := by
        have hu : (∫ φ, (F + U) φ ∂K ψ) = C.spinsTo j hj (F + U) ψ := hψ'.2.symm
        rw [hu] at hsplit
        exact (le_self_add : _ ≤ _).trans_eq hsplit.symm
      refine hprev.trans ?_
      calc
        _ ≤ ∫⁻ φ, 2 * ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2 + 2 * B φ ∂K ψ := by
          apply lintegral_mono
          intro φ
          change ‖F φ + U φ - C.spinsTo j hj F ψ‖ₑ ^ 2 ≤ _
          rw [show (F φ + U φ) - C.spinsTo j hj F ψ = F φ - C.spinsTo j hj F ψ + U φ by ring]
          exact enorm_add_sq_le _ _
        _ = _ := by
          rw [lintegral_add_right' _ (hBψ.const_mul _), lintegral_const_mul'' _ hAψ,
            lintegral_const_mul'' _ hBψ]
    _ = _ := by
      have he : AEMeasurable (fun ψ => ∫⁻ φ, B φ ∂K ψ) ν :=
        (Measure.aemeasurable_lintegral hB).comp_aemeasurable hK.aemeasurable
      calc
        _ = (∫⁻ ψ, 2 * V ψ ∂ν) + (∫⁻ ψ, 2 * (∫⁻ φ, B φ ∂K ψ) ∂ν) :=
          lintegral_add_right' _ (he.const_mul _)
        _ = _ := by
          have hBint : (∫⁻ ψ, ∫⁻ φ, B φ ∂K ψ ∂ν) = sqNorm (C.extLaw 0) U :=
            (Measure.lintegral_bind hK.aemeasurable hB).symm.trans (congrArg (fun μ => ∫⁻ φ, B φ ∂μ) hm)
          exact congrArg₂ (· + ·) (lintegral_const_mul' 2 V (by norm_num))
            ((lintegral_const_mul'' 2 he).trans (congrArg (2 * ·) hBint))

end Phi44.Proofs.S12Step
