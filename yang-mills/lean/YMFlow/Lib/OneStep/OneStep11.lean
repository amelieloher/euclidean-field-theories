module

public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Paper.Defs.S6
public import YMFlow.Lib.Misc.Misc32
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep10

/-!
# YMFlow.Lib.OneStep.OneStep11

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Actions.Lin`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A point-symmetric family of local terms which vanishes at `1` is a local action. -/
def toLA (W : LocalTerms N c Cj) (hP : PtSym W.a) (hflat : ∀ X, W.a X 1 = 0) : LocalAction N c Cj :=
  { W with
    flat := hflat
    symm := fun Θ U V _ => YMFlow.Lib.Misc.diff_symPull W hP Θ U V }

theorem coverForm_symInv (W : LocalTerms N c Cj) (hP : PtSym W.a) (hflat : ∀ X, W.a X 1 = 0)
    {l : ℕ} (hl : 1 ≤ l) : (coverForm W.a l hl).SymInv := by
  have h := coverForm_normalize_symInv W l hl
  rwa [normalize_fixed hP hflat] at h

end YMFlow.Lib.OneStep
