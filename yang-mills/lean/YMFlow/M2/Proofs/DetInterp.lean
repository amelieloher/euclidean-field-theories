module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Proofs.DetInterp.Step1

/-!
# x.detinterp (11:346-369): the interpolation between the two regulated determinants

`pathDomain_of` is the domain of the path `𝒜_ϑ`, `ℬ_ϑ`; `step1` is Step 1 for `𝔈_f` (blocking and the gauge
transformation `g_∘`); `assemble` is the block form of `𝔈_n` and Step 2 (the derivative in `ϑ`, the endpoints and
`[t²]𝔧(𝒜) = [t²]𝔧(ℬ) = 0`).
-/

public section

namespace YMFlow.M2.Proofs.DetInterp

/-- **x.detinterp**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.ChangeVariables.Stmt N ε K) → (_root_.YMFlow.M2.Covariant.Stmt) →
      (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.CovOps.Stmt N ε K) →
        _root_.YMFlow.M2.DetInterp.Stmt N ε K := by
  intro N ε K hCV _ _ hCO q hq Fd X hX η hη
  exact ⟨pathDomain_of K hCV hCO hq Fd X hX hη,
    assemble K hCV hCO hq Fd X hX hη (step1 K hCV hCO hq Fd X hX hη)⟩

end YMFlow.M2.Proofs.DetInterp
