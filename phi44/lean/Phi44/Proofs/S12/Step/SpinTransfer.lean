module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Step.TransferVariance
import Phi44.Proofs.S12.Step.SpinVariance

/-! The spin case of (T2) used at line 4379. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

theorem spin_transfer_variance (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ F G, IsWeakGrad (C.extLaw 0) F G → ∀ A : ℝ≥0∞,
      (∀ ψ, C.condVarUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) F ψ ≤
        A * C.condSqUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega)
          (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ) →
      (∫⁻ ψ, ∫⁻ φ, ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂C.extLaw (j + 1)) ≤
        A * sqNormField (C.extLaw 0) G := by
  intro C F G hFG A h
  have hp : ∀ᵐ ψ ∂C.extLaw (j + 1),
      C.spinsTo j hj F ψ = ∫ φ, F φ ∂C.spinsLawGiven j hj ψ :=
    (spinsTo_ae_posterior hD hCons hg j hj F hFG.1).mono fun _ h => h.2
  have hEq : (∫⁻ ψ, ∫⁻ φ, ‖F φ - C.spinsTo j hj F ψ‖ₑ ^ 2
      ∂C.spinsLawGiven j hj ψ ∂C.extLaw (j + 1)) =
      ∫⁻ ψ, ∫⁻ φ, ‖F φ - ∫ x, F x ∂C.spinsLawGiven j hj ψ‖ₑ ^ 2
        ∂C.spinsLawGiven j hj ψ ∂C.extLaw (j + 1) := by
    apply lintegral_congr_ae
    filter_upwards [hp] with ψ hψ
    exact congrArg (fun z => ∫⁻ φ, ‖F φ - z‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ) hψ
  let s : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  have aux {e n : ℕ} (a : e = n) (U : TorusField (C.extSide e) → ℝ≥0∞) :
      (∫⁻ ψ, U (castField (congrArg C.extSide a.symm) ψ) ∂C.extLaw n) =
        ∫⁻ ψ, U ψ ∂C.extLaw e := by
    subst n
    rfl
  calc
    _ = _ := hEq
    _ = ∫⁻ ψ, C.condVarUp 0 (j + 1) s F ψ ∂C.extLaw (0 + (j + 1)) :=
      aux (Nat.zero_add (j + 1)) (C.condVarUp 0 (j + 1) s F)
    _ ≤ _ := integrated_transfer_variance hD hCons hg 0 j s F G hFG A h

end Phi44.Proofs.S12Step
