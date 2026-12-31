module

public import Phi44.Defs.S7b.ConditionalLaw

/-!
# The shift by the mode (paper, e.mode, line 1405, and Step 1 of the proof of Proposition 7.13, lines 1412–1420)

* `IsMode b H φ' φ⋆`: `φ⋆ = argmin_φ (H(φ) + ½|Tφ - φ'|²)` (e.mode).
* `shiftedEnergy H φ⋆ s u = H_{s,u} = H + u H^e_{φ⋆} + s H^o_{φ⋆}` (line 1414).
* `ModeShift.Stmt`: the facts of Step 1 which the proofs of Propositions 7.13 and 7.14 share.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

variable (b : ℕ) [NeZero b] {N' : ℕ} [NeZero N']

/-- `φ⋆` minimises `φ ↦ H(φ) + ½|Tφ - φ'|²` (e.mode, paper line 1405). For an admissible `H` of small size the minimiser exists and
is unique; this is part of `AdmissibilityPreserved.Stmt`. -/
def IsMode (H : TorusField (b * N') → ℝ) (φ' : TorusField N') (φs : TorusField (b * N')) : Prop :=
  ∀ φ, conditionalPotential b H φ' φs ≤ conditionalPotential b H φ' φ

/-- `H_{s,u} = H + u H^e_{φ⋆} + s H^o_{φ⋆}` (paper line 1414). -/
noncomputable def shiftedEnergy {N : ℕ} (H : TorusField N → ℝ) (φs : TorusField N) (s u : ℝ) (z : TorusField N) : ℝ :=
  H z + u * evenIncrement H φs z + s * oddIncrement H φs z

/-- **Intermediate statement for Propositions 7.13 and 7.14** (Step 1 of both proofs, paper lines 1412–1420 and 1575–1586).

Paper: *for `|s| ≤ u ≤ 1` let `H_{s,u} = H + uH^e + sH^o`. This is a mixture, and `∂H_{s,u}(0) = 0` as `∂H` is odd. Substituting `φ = φ⋆ ± z` in
(e.Rmap) and using the equation of the mode gives, up to a constant, `H'(φ' ± z') = ∓⟨Tφ⋆ - φ', z'⟩ + H'_{±1,1}(z')`.* And line 1577: *the law
of `φ_j` given `φ_{j+1} = φ' + z'` is that of `φ⋆ + z`, where `z` has the law of `H_{1,1}` given `z'`; the translation by `φ⋆` carries `𝒥_j` at `φ⋆ + z`
to `𝒥_{1,1}` at `z`.*

No condition on the constants is needed: `K` is arbitrary. The integrability of the step, `StepDomain b N' H` (`S7`), which holds
for small sizes by `MixtureCoercivity.Stmt` and `GibbsLaw.ExpMoments.Stmt` (or `StepImage.Regular.Stmt`), is a hypothesis, since
otherwise `rgStep` and `conditionalLaw` are junk values; it is automatic at every use (Propositions 7.13 and 7.14 have energies of size
at most `ε₀(b)`). The conclusion asserts it for the two shifted energies `H_{±1,1}` whose step and law it reads; it follows from the
identities. The additive constant `a` does not depend on `z'`. -/
def ModeShift.Stmt : Prop :=
  ∀ (K : AdmConstants) (b : ℕ) [NeZero b] (N' : ℕ) [NeZero N'] (m : ℕ) (ε : ℝ) (H : TorusField (b * N') → ℝ),
    IsStepAdmissible K b m (b * N') ε H →
    StepDomain b N' H →
    ∀ (φ' : TorusField N') (φs : TorusField (b * N')), IsMode b H φ' φs →
      StepDomain b N' (shiftedEnergy H φs 1 1) ∧ StepDomain b N' (shiftedEnergy H φs (-1) 1) ∧
      (∀ s u : ℝ, |s| ≤ u → u ≤ 1 →
        IsMixture K b m (b * N') ε (shiftedEnergy H φs s u) ∧ fderiv ℝ (shiftedEnergy H φs s u) 0 = 0) ∧
      (∃ a : ℝ, ∀ z' : TorusField N',
        rgStep b N' H (φ' + z') =
          -((blockAvg b N' *ᵥ φs - φ') ⬝ᵥ z') + rgStep b N' (shiftedEnergy H φs 1 1) z' + a ∧
        rgStep b N' H (φ' - z') =
          (blockAvg b N' *ᵥ φs - φ') ⬝ᵥ z' + rgStep b N' (shiftedEnergy H φs (-1) 1) z' + a) ∧
      ∀ z' : TorusField N',
        conditionalLaw b H (φ' + z') = (conditionalLaw b (shiftedEnergy H φs 1 1) z').map (fun z => φs + z) ∧
        ∀ J, IsTransfer b H (φ' + z') J → IsTransfer b (shiftedEnergy H φs 1 1) z' fun z => J (φs + z)

end Phi44
