module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Step.Variance
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-! Conditional variance and the conditional mean in the spin–level joint law. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

theorem spinsTo_ae_posterior (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ F : TorusField (C.side 0) → ℂ, MemLp F 2 (C.extLaw 0) →
      ∀ᵐ ψ ∂C.extLaw (j + 1), MemLp F 2 (C.spinsLawGiven j hj ψ) ∧
        C.spinsTo j hj F ψ = ∫ φ, F φ ∂C.spinsLawGiven j hj ψ := by
  intro C F hF
  let ie : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  let P (ψ : TorusField (C.extSide (0 + (j + 1)))) :=
    MemLp F 2 (C.stepLawUp 0 (j + 1) ie ψ) ∧
      C.condExpUp 0 (j + 1) ie F ψ = ∫ φ, F φ ∂C.stepLawUp 0 (j + 1) ie ψ
  have he : ∀ᵐ ψ ∂C.extLaw (0 + (j + 1)), P ψ :=
    condExpUp_ae_posterior hD hCons b Q M mass g hg 0 (j + 1) ie F hF
  have aux {e n : ℕ} (h : e = n) (p : TorusField (C.extSide e) → Prop)
      (hp : ∀ᵐ ψ ∂C.extLaw e, p ψ) :
      ∀ᵐ ψ ∂C.extLaw n, p (castField (congrArg C.extSide h.symm) ψ) := by
    subst n
    exact hp
  exact aux (Nat.zero_add (j + 1)) P he

theorem spins_sq_error_split (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let ν := levelLaw b Q M mass g j
    ∀ F : TorusField (C.side 0) → ℂ, MemLp F 2 (C.extLaw 0) →
    ∀ K : TorusField (C.side j) → ℂ, MemLp K 2 ν →
      (∫⁻ ψ, ∫⁻ φ, ‖F φ - K ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν) =
        (∫⁻ ψ, ∫⁻ φ, ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν) +
          sqNorm ν (fun ψ => C.spinsTo j hj F ψ - K ψ) := by
  intro C ν F hF K hK
  have hp : ∀ᵐ ψ ∂ν, MemLp F 2 (C.spinsLawGiven j hj ψ) ∧
      C.spinsTo j hj F ψ = ∫ φ, F φ ∂C.spinsLawGiven j hj ψ :=
    spinsTo_ae_posterior hD hCons hg j hj F hF
  have hmem : MemLp (C.spinsTo j hj F) 2 ν := by
    have hm := (condExpUp_memLp hD hCons b Q M mass g hg 0 (j + 1) (by omega) F hF).1
    have aux {e n : ℕ} (h : e = n) (p : TorusField (C.extSide e) → ℂ)
        (hp : MemLp p 2 (C.extLaw e)) :
        MemLp (fun ψ => p (castField (congrArg C.extSide h.symm) ψ)) 2 (C.extLaw n) := by
      subst n
      exact hp
    exact aux (Nat.zero_add (j + 1)) _ hm
  have hMean := hmem.aestronglyMeasurable
  have hErr : AEMeasurable (fun ψ => ‖C.spinsTo j hj F ψ - K ψ‖ₑ ^ 2) ν :=
    ((hMean.sub hK.aestronglyMeasurable).aemeasurable.enorm).pow_const _
  let V (ψ : TorusField (C.side j)) :=
    ∫⁻ φ, ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ
  calc
    _ = ∫⁻ ψ, V ψ + ‖C.spinsTo j hj F ψ - K ψ‖ₑ ^ 2 ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hp] with ψ hψ
      let : IsProbabilityMeasure (C.spinsLawGiven j hj ψ) :=
        (hDom b Q M mass g hg 0 j (by omega) (castField (C.extSide_spins j).symm ψ)).1
      dsimp only [V]
      rw [hψ.2]
      exact conditional_sq_error hψ.1 (K ψ)
    _ = _ := lintegral_add_right' V hErr

end Phi44.Proofs.S12Step
