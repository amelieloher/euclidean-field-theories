module

public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor08

/-!
# l.twovertices, helper: Taylor coefficients of matrix functions and transports

Copied from Compositions/Taylor.lean, Compositions/Trans.lean and Compositions/Product.lean (M3 proofs,
not imported): `tcM n M` is `[tⁿ]` of a matrix function entry by entry, linear and Leibniz for `C²` entries
(`SmM`); `Υ(x,y) = ex(kU x y · t)`, `[t^m]Υ(x,y) = kU(x,y)^m A_m`; the raw entries of a kernel are
`Υ(x,y)` times its value in transport frames; the frame coefficients of `ofFrame Fr` are those of `Fr`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow

/-! ## Matrix functions -/

section Mat

variable {ι κ μ : Type} [Fintype κ]

end Mat

/-! ## Polynomials of degree two: `eval` -/

section Eval

variable {N : ℕ} {S S' : Type}

end Eval

/-! ## The exponentials `t ↦ exp(a(t)M)` -/

section Exp

open scoped Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι]

end Exp

section Trans

open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

variable {S S' : Type}

theorem tcM_Upsilon (X : Lie N) (x y : Dir → ℝ) (m : ℕ) :
    Lib.Taylor.tcM_Scaling m (fun t => Upsilon X t x y) = Lib.Misc.kU x y ^ m • Lib.Misc.Am X m := by
  simp only [Lib.SUChart.Upsilon_eq]
  exact Lib.Misc.tcM_ex_mul X _ m

/-- **The raw coefficients of a kernel** from its coefficients in transport frames. -/
theorem raw_eq_frame (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (n : Fin 3) (s : S)
    (s' : S') : K n s s' = ∑ i ∈ Finset.range ((n : ℕ) + 1),
      Lib.Misc.kU (dS.pos s) (dS'.pos s') ^ i • (Lib.Misc.Am X i * Lib.Taylor.tcM_Scaling ((n : ℕ) - i) (fun t => K.frame X dS dS' t s s')) := by
  rw [← Lib.Taylor.tcM_eval_Scaling K s s' n]
  simp only [Lib.SUChart.eval_eq_frame X dS dS' K]
  rw [Lib.Taylor.tcM_mul_Scaling (Lib.Taylor.smM_Upsilon X _ _) (Lib.Taylor.smM_frame X dS dS' K s s') (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tcM_Upsilon, Matrix.smul_mul]

end Trans

end YMFlow.M3.Proofs.TwoVertices
