module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.ConditionalSquared
import Phi44.Proofs.S1314.TwoGrad.KernelContraction
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.WeightedRows

/-!
# Weighted conditioning for the rare-event estimate

The row bound at line 5264 may be inserted before or after
conditioning. In the first gradient it follows an application
of (T2) at the intermediate level.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- A finite real row acting on a posterior has the spatially
weighted estimate used at line 5264. -/
public theorem backward_weighted_row_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) {X : Type*} [Fintype X] :
    let C := depthChain b Q M mass g
    ∀ (u : TorusField (C.extSide e) → X → ℂ) (B w : X → ℝ),
      (∀ x, MemLp (fun φ => u φ x) 2 (C.extLaw e)) →
      ∀ {m : ℝ}, 0 < m → (∑ x, B x ^ 2 ≤ 1) → (∀ x, B x ≠ 0 → m ≤ w x) →
      ∀ᵐ y ∂C.extLaw (e + d),
        ‖C.condExpUp e d he (fun φ => ∑ x, (B x : ℂ) * u φ x) y‖ₑ ^ 2 ≤
          ENNReal.ofReal (m⁻¹ ^ 2) *
            C.condSqUp e d he (fun φ => ∑ x, ‖(w x : ℂ) * u φ x‖ₑ ^ 2) y := by
  intro C u B w hu m hm hB hw
  let V (φ : TorusField (C.extSide e)) := ∑ x, (B x : ℂ) * u φ x
  let S (φ : TorusField (C.extSide e)) := ∑ x, ‖(w x : ℂ) * u φ x‖ₑ ^ 2
  have hV : MemLp V 2 (C.extLaw e) := memLp_finsetSum _ fun x _ => (hu x).const_mul _
  have hS (x : X) : AEMeasurable (fun φ => ‖(w x : ℂ) * u φ x‖ₑ ^ 2) (C.extLaw e) :=
    (((hu x).const_mul _).aestronglyMeasurable.aemeasurable.enorm).pow_const _
  have hSa : AEMeasurable S (C.extLaw e) := by dsimp only [S]; fun_prop
  have hpp := (backwardLaw_marginal hD hCons b Q M mass g hg e d he).2.1
  have hUm := ae_all_iff.mpr (fun x =>
    (condExpUp_ae_posterior hD hCons b Q M mass g hg e d he _ (hu x)).mono fun _ hy =>
      hy.1.aestronglyMeasurable.aemeasurable)
  filter_upwards [condExpUp_ae_posterior hD hCons b Q M mass g hg e d he V hV,
    condSqUp_eq_posterior_ae hD hCons b Q M mass g hg e d he S hSa, hUm] with y hy hSy hau
  have := hpp y
  change ‖C.condExpUp e d he V y‖ₑ ^ 2 ≤ ENNReal.ofReal (m⁻¹ ^ 2) * C.condSqUp e d he S y
  rw [hy.2, hSy]
  exact conditional_weighted_row_sq_le _ B w u hm hB hw hau

/-- A deterministic factor may be brought outside the conditional
lower integral on an almost-everywhere measurable input. -/
public theorem condSqUp_const_mul_ae
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (F : TorusField (C.extSide e) → ℝ≥0∞), AEMeasurable F (C.extLaw e) → ∀ A : ℝ≥0∞,
      ∀ᵐ y ∂C.extLaw (e + d), C.condSqUp e d he (fun x => A * F x) y = A * C.condSqUp e d he F y := by
  intro C F hF A
  obtain ⟨hm, _, hb⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d he
  have hFm : ∀ᵐ y ∂C.extLaw (e + d), AEMeasurable F (C.stepLawUp e d he y) := by
    apply hm.aemeasurable.ae_of_bind
    rwa [hb]
  filter_upwards [hFm,
    condSqUp_eq_posterior_ae hD hCons b Q M mass g hg e d he F hF,
    condSqUp_eq_posterior_ae hD hCons b Q M mass g hg e d he _ (hF.const_mul A)] with y hmy h₁ h₂
  rw [h₂, h₁, lintegral_const_mul'' _ hmy]

end Phi44.Proofs.TwoGrad
