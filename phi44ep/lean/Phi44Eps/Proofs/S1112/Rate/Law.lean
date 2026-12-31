module

public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Proofs.S9.LatticeChain.LatticeKernel
import Phi44Eps.Proofs.S9.LatticeChain.Main
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Conditional averages on the common probability space

Paper lines 4062, 4068 and 4074–4079. A source sampled with the observation law
has the same conditional averages as a source in an observation chain.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

open LatticeChain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ε R : ℝ} {g : ℝ≥0∞}

/-- The conditional law can be evaluated on the coupling space, using the
measurable kernel in the source. Its expectation is the unconditional mean. -/
theorem exists_conditionalKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g)
    (hR : 0 < R) (hw : CriticalObjectsWellDefined ε g)
    {k : Ω → Field} (hk : Measurable k)
    (hlaw : ∀ (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') (φ : Ω' → Field)
      (H : ℝ → Ω' → Field), IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H Q →
      P.map k = Q.map (H R)) :
    ∃ κ : Kernel Field Field, IsMarkovKernel κ ∧
      (∀ h ∈ linearSources, κ h = criticalCutLaw ε g R h) ∧
      (∀ᵐ ω ∂P, k ω ∈ linearSources) ∧
      ∀ F : Field → ℝ, Measurable F → Integrable F (criticalLaw ε g) →
        Integrable (fun ω => ∫ ψ, F ψ ∂κ (k ω)) P ∧
        (∫ ω, (∫ ψ, F ψ ∂κ (k ω)) ∂P) = (∫ ψ, F ψ ∂criticalLaw ε g) ∧
        (Integrable (fun ψ => F ψ ^ 2) (criticalLaw ε g) →
          Integrable (fun ω => (∫ ψ, F ψ ∂κ (k ω)) ^ 2) P ∧
          (∫ ω, (∫ ψ, F ψ ∂κ (k ω)) ^ 2 ∂P) ≤ ∫ ψ, F ψ ^ 2 ∂criticalLaw ε g) := by
  let lam := criticalMass ε g
  let J := interactionKernel ε lam (cutKernel ε R)
  have hgb : IsFerroParam g (-lam) := (susceptibilityThresholdDivergence ε hε g hg).1
  have hex : CutLawTopExists ε g lam ⊤ 0 := by
    simpa [CutLawTopExists, cutKernelTop] using hw.latticeLawExists lam hw.criticalIsingMass
  obtain ⟨Ω', m, Q, φ, H, ch⟩ :=
    observationChainExists.2 ε g lam ⊤ 0 hε.1 hε.2 hgb
      ⟨ENNReal.zero_lt_top, fun _ => rfl⟩ hex
  have hQ := ch.isProbabilityMeasure
  have hHm : Measurable (H R) := ch.measurable_obs R (mem_chainLengths_top.2 hR)
  have hφ : Q.map φ = criticalLaw ε g := by
    rw [ch.field_law, cutLawTop_top, criticalLaw]
  obtain ⟨cond, hae⟩ := latticeObservationChain ε g lam hε.1 hε.2 hgb le_rfl Ω' Q φ H ch R hR
  obtain ⟨κ, hκ, hκeq⟩ := exists_latticeKernel hg (J := J) fun u hu =>
    latticeLawExists_of_mem hε hgb le_rfl hR hu
  have hmap := hlaw Ω' Q φ H ch
  have haeg : ∀ᵐ ω ∂Q, H R ω ∈ linearSources := hae.mono fun ω h => h.2.1
  have hNeg : MeasurableSet linearSourcesᶜ := measurableSet_linearSources.compl
  have hkAE : ∀ᵐ ω ∂P, k ω ∈ linearSources := by
    rw [ae_iff]
    change P (k ⁻¹' linearSourcesᶜ) = 0
    rw [← Measure.map_apply hk hNeg, hmap, Measure.map_apply hHm hNeg]
    exact ae_iff.1 haeg
  refine ⟨κ, hκ, hκeq, hkAE, fun F hF hFi => ?_⟩
  let M : Field → ℝ := fun u => ∫ ψ, F ψ ∂κ u
  have hM : Measurable M := hF.stronglyMeasurable.integral_kernel.measurable
  have hFi' : Integrable (fun ω => F (φ ω)) Q :=
    Integrable.comp_measurable (hφ ▸ hFi) ch.measurable_field
  have hcond := cond.field F hF hFi'
  have heq : Q[fun ω => F (φ ω) | obsSigma H (coarseLengths R ⊤)] =ᵐ[Q] fun ω => M (H R ω) := by
    filter_upwards [hcond, haeg] with ω h₁ h₂
    refine h₁.trans ?_
    change _ = ∫ ψ, F ψ ∂κ (H R ω)
    rw [hκeq _ h₂]
    rfl
  have hint : Integrable (fun ω => M (H R ω)) Q := integrable_condExp.congr heq
  have hsig : obsSigma H (coarseLengths R ⊤) ≤ m := by
    refine Measurable.comap_le (Measurable.of_eval fun u => ?_)
    exact ch.measurable_obs u (mem_chainLengths_top.2 (hR.trans_le u.2.1))
  have hiM : Integrable M (P.map k) := by
    rw [hmap, integrable_map_measure hM.aestronglyMeasurable hHm.aemeasurable]
    exact hint
  refine ⟨hiM.comp_measurable hk, ?_, ?_⟩
  · change ∫ ω, M (k ω) ∂P = _
    rw [← integral_map hk.aemeasurable hM.aestronglyMeasurable, hmap,
      integral_map hHm.aemeasurable hM.aestronglyMeasurable, ← integral_congr_ae heq,
      integral_condExp hsig, ← hφ, integral_map ch.measurable_field.aemeasurable hF.aestronglyMeasurable]
  · intro hF2
    have hF2' : Integrable (fun ω => F (φ ω) ^ 2) Q := by
      rw [← hφ] at hF2
      exact hF2.comp_measurable ch.measurable_field
    let N := fun ω => Q[fun ω => F (φ ω) | obsSigma H (coarseLengths R ⊤)] ω
    have heq2 : (fun ω => N ω ^ 2) =ᵐ[Q] fun ω => M (H R ω) ^ 2 :=
      heq.mono fun ω h => congrArg (fun x : ℝ => x ^ 2) h
    have hF2norm : Integrable (fun ω => ‖F (φ ω)‖ ^ (2 : ℝ)) Q := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hF2'
    have hN2 : Integrable (fun ω => N ω ^ 2) Q := by
      have hLp := (memLp_two_iff_integrable_sq (hF.comp ch.measurable_field).aestronglyMeasurable).2 hF2'
      exact (hLp.condExp (m := obsSigma H (coarseLengths R ⊤)) (by norm_num)).integrable_sq
    have hM2Q := hN2.congr heq2
    have hM2m : Measurable (fun u => M u ^ 2) := hM.pow_const 2
    have hM2P : Integrable (fun u => M u ^ 2) (P.map k) := by
      rw [hmap, integrable_map_measure hM2m.aestronglyMeasurable hHm.aemeasurable]
      exact hM2Q
    refine ⟨hM2P.comp_measurable hk, ?_⟩
    change (∫ ω, M (k ω) ^ 2 ∂P) ≤ _
    rw [← integral_map hk.aemeasurable hM2m.aestronglyMeasurable, hmap,
      integral_map hHm.aemeasurable hM2m.aestronglyMeasurable, ← integral_congr_ae heq2,
      ← hφ, integral_map ch.measurable_field.aemeasurable (hF.pow_const 2).aestronglyMeasurable]
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, N] using
      integral_norm_condExp_rpow_le (m := obsSigma H (coarseLengths R ⊤)) (by norm_num : (1 : ℝ) ≤ 2) hF2norm

end Phi44Eps.Proofs.AverageRates
