module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step

/-!
# YMFlow.Lib.Majorant.Majorant03

Library subject `Majorant`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Major`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Majorant

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem gaugeInv_S (F : Flow K) (m : ℕ) (hm : F.Def m) : GaugeInv (F.S m hm) := fun g U => by
  have h1 := (F.adm m hm).W_inv.1 g U
  have h2 : ∑ X, (F.adm m hm).E X (gaugeAct g U) = ∑ X, (F.adm m hm).E X U :=
    (F.adm m hm).E_inv.1 g U
  simp only [Flow.S, Flow.Wt, Flow.Em, h1, h2]

end YMFlow.Lib.Majorant
