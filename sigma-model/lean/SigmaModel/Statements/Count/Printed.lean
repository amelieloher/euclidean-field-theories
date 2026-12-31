module

public import SigmaModel.Statements.Count.RuleAssembly

/-! # l.count.contract as a statement of its own (L6965–L6971) -/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- l.count.contract, L6965–L6971 in corrected form: the update `𝒜_k(𝔭,·)` contracts the norm by one
half, for the data `𝔭` of either grid, `1 ≤ k < N` (here `k = j` steps are left
and `i = N - k`), and any two real lists on
the same indices with the linear conditions and norm at most `B`, both as in Step 1 (L6978). Here `B = 2`,
which is above the real norm bound. The norm of the input is the printed one, with seven derivatives and
exponent 32. The output is one list, without the separation of folded terms and discrepancies, and is
bounded with exponent 64; the printed norm of the output is smaller. `CountRuleRestores` says that
`countRule` is the restored update, `CountCommon` and `CountFoldedInput` supply the data and the first
lists. The remainders of the two calculations satisfy the hypotheses. -/
def CountRuleContract.Stmt : Prop :=
  CountContinuityFrame fun {n} {_ _} h T V 𝒞 φ L H P Dlog W Kc C₀ =>
  ∀ j : ℕ, 1 ≤ j →
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (U : Periods G) (U' : Periods G') (w w' : ℝ),
    Periods.IsCoarse (ordinaryGrid φ L) U U' → U.Long w → U'.Long w' → (L : ℝ) * w' ≤ w →
    C₀ * stepM n L H j ≤ w → C₀ * stepM n L H (j - 1) ≤ w' →
    ∀ i, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ F : CountTower, F = T ∨ F = V →
      ∀ a d : CountRemainder n G, a.Admitted U turnCodes s i 7 32 2 w →
        d.Admitted U turnCodes s i 7 32 2 w →
        let X := F.stepData 𝒞 s i b W Kc
        ((countRule h G G' X U U' a).remainder - (countRule h G G' X U U' d).remainder).atLevel
          U' s (i + 1) 7 64 ≤ ENNReal.ofReal (1 / 2) * (a - d).atLevel U s i 7 32

end SigmaModel
