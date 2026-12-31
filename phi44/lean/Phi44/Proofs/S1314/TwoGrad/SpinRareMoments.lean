module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.RareEventShift
import Phi44.Proofs.S1314.TwoGrad.RareRowMoments

/-!
# Rare-event moments under the spin posterior

The weighted spin second moment is measurable for the
conditional law used by both transferred gradients.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- Apply the clipping-event estimate under the actual spin
posterior, using its fine marginal to justify integration. -/
public theorem spin_rare_row_moments_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := C.extLaw (j + 1)
    ∀ (E : Set (TorusField (C.side j))) (G₁ G₂ : TorusField (C.side j) → ℂ)
      (U : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ) (w : TorusSite (C.side 0) → ℝ≥0∞)
      (s K B : ℝ), 0 < s → 0 ≤ K → 0 ≤ B →
      MemLp G₁ 2 ν → MemLp G₂ 2 ν → (∀ x, MemLp (fun φ => U φ x) 2 μ) →
      let S (φ : TorusField (C.side 0)) := ∑ x, w x * ‖U φ x‖ₑ ^ 2
      let F (ψ : TorusField (C.side j)) := ∫⁻ φ, S φ ∂C.spinsLawGiven j hj ψ
      (∫⁻ ψ in E, F ψ ∂ν) ≤ ENNReal.ofReal B →
      (∀ᵐ ψ ∂ν, ‖G₁ ψ‖ₑ ^ 2 ≤ ENNReal.ofReal (K * s ^ 2) * F ψ ∧
        ‖G₂ ψ‖ₑ ^ 2 ≤ ENNReal.ofReal K * F ψ) →
      (∫ ψ in E, ‖((s⁻¹ : ℝ) : ℂ) * G₁ ψ‖ ^ 2 ∂ν) ≤ K * B ∧
        (∫ ψ in E, ‖G₂ ψ‖ ^ 2 ∂ν) ≤ K * B := by
  intro C μ ν E G₁ G₂ U w s K B hs hK hB h₁ h₂ hU S F hInt hRow
  obtain ⟨hm,hbind⟩ := spinsLawGiven_marginal hD hCons b Q M mass g hg j hj
  have hW (x) : AEMeasurable (fun φ => w x * ‖U φ x‖ₑ ^ 2) μ :=
    ((hU x).aestronglyMeasurable.aemeasurable.enorm.pow_const _).const_mul _
  have hS : AEMeasurable S μ := by dsimp only [S]; fun_prop
  have hS' : AEMeasurable S (ν.bind (C.spinsLawGiven j hj)) := hbind.symm ▸ hS
  have hF : AEMeasurable F ν := (Measure.aemeasurable_lintegral hS').comp_aemeasurable hm.aemeasurable
  exact rare_row_moments_le E G₁ G₂ s K B hs hK hB h₁ h₂ F hF hInt hRow

end Phi44.Proofs.TwoGrad
