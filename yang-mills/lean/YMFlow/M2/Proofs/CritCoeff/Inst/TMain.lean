module

public import YMFlow.M2.Proofs.CritCoeff.Inst.ZMain
public import YMFlow.M2.Proofs.CritCoeff.Lat.Fix
public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Paper.Defs.S11
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14

/-!
# The conclusions on the tori
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology Matrix
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁} {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h} {Lc Lf : ℕ+}
  {G cM r ρB : ℝ}

/-- The bundle of assumptions on a torus. -/
abbrev PT (K : Construction N ε) (W0 : LocalAction N c Cj) (D : Lib.Critical.JetC K h) (G cM r ρB : ℝ) (Lc Lf : ℕ+)
    (hL : (Lf : ℕ) = K.b * Lc) (Γ : Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N)) : Prop :=
  Pack K W0.toLocalTerms D (Lib.Critical.LT K Lc Lf hL) Lib.Misc.S G cM r ρB Γ (Lib.Critical.PsiT K W0 Lc Lf)

variable {hL : (Lf : ℕ) = K.b * Lc} {Γ : Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N)}

end YMFlow.M2.Proofs.CritCoeff
