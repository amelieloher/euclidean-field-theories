module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-! Linearity of the composed conditional mean at every field, with
integrability under each posterior supplied by domination. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

theorem condExpUp_sub (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ F U : TorusField (C.extSide e) → ℂ, MemLp F 2 (C.extLaw e) → MemLp U 2 (C.extLaw e) →
      C.condExpUp e d he (F - U) = C.condExpUp e d he F - C.condExpUp e d he U := by
  intro C F U hF hU
  induction d with
  | zero => rfl
  | succ d ih =>
    let hd : e + d ≤ C.M := by change e + d ≤ M; omega
    let hprev : e + d ≤ C.M + 1 := by change e + d ≤ M + 1; omega
    have hF' : MemLp (C.condExpUp e d hprev F) 2 (C.extLaw (e + d)) :=
      (condExpUp_memLp hD hCons b Q M mass g hg e d hprev F hF).1
    have hU' : MemLp (C.condExpUp e d hprev U) 2 (C.extLaw (e + d)) :=
      (condExpUp_memLp hD hCons b Q M mass g hg e d hprev U hU).1
    funext ψ
    let K := C.stepLaw (e + d) hd ψ
    obtain ⟨hp, B, hB, hle⟩ := hDom b Q M mass g hg (e + d) 0 (by omega) ψ
    have hEq : C.stepLawUp (e + d) 1 (by omega) ψ = K := by
      change K.bind (fun x => Measure.dirac x) = K
      exact Measure.bind_dirac
    let : IsProbabilityMeasure K := hEq ▸ hp
    have hle' : K ≤ B • C.extLaw (e + d) := hEq ▸ hle
    have hiF := (hF'.of_measure_le_smul hB.ne hle').integrable (by norm_num)
    have hiU := (hU'.of_measure_le_smul hB.ne hle').integrable (by norm_num)
    change (∫ φ, C.condExpUp e d hprev (F - U) φ ∂K) =
      (∫ φ, C.condExpUp e d hprev F φ ∂K) - (∫ φ, C.condExpUp e d hprev U φ ∂K)
    have hlin : C.condExpUp e d hprev (F - U) =
        C.condExpUp e d hprev F - C.condExpUp e d hprev U := ih hprev
    rw [hlin]
    exact integral_sub hiF hiU

theorem spinsTo_sub (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ F U : TorusField (C.side 0) → ℂ, MemLp F 2 (C.extLaw 0) → MemLp U 2 (C.extLaw 0) →
      C.spinsTo j hj (F - U) = C.spinsTo j hj F - C.spinsTo j hj U := by
  intro C F U hF hU
  have he := condExpUp_sub hD hCons hDom hg 0 (j + 1) (by omega) F U hF hU
  funext ψ
  exact congrFun he (castField (C.extSide_spins j).symm ψ)

end Phi44.Proofs.S12Step
