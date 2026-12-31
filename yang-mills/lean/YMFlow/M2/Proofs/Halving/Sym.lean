module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.Taylor.Taylor13

/-!
# x.halving: the symmetry of the third derivative, and the terms in arbitrary directions

The note of l.gauge: `R.deriv A (es ∘ σ) (Xs ∘ σ) = R.deriv A es Xs` for the
transpositions `σ` of the slots `0, 1` and `1, 2`, term by term: the terms are `C³` functions of the
coordinates of their supports (`contDiff_gX`), and the third derivative of a `C³` function is symmetric
(Mathlib's second-order symmetry `ContDiffAt.isSymmSndFDerivAt`, applied to `D²g` and to `Dg`).
The lemmas on directions are copied (not imported) from M2 `Proofs/ThirdGauge/{Expect,Pair}.lean`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## The third derivative of a `C³` function is symmetric -/

section Third

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}

theorem iter3_swap12 (hg : ContDiff ℝ 3 g) (x v0 v1 v2 : E) :
    iteratedFDeriv ℝ 3 g x ![v0, v1, v2] = iteratedFDeriv ℝ 3 g x ![v0, v2, v1] := by
  have hsym : ∀ y, iteratedFDeriv ℝ 2 g y ![v1, v2] = iteratedFDeriv ℝ 2 g y ![v2, v1] := fun y =>
    IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hg.contDiffAt.isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast (by norm_num : 2 ≤ 3)))
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 g) :=
    hg.differentiable_iteratedFDeriv (by norm_num)
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
  have t1 : (Fin.tail ![v0, v1, v2] : Fin 2 → E) = ![v1, v2] := rfl
  have t2 : (Fin.tail ![v0, v2, v1] : Fin 2 → E) = ![v2, v1] := rfl
  rw [t1, t2, ← fderiv_continuousMultilinear_apply_const_apply (hd x),
    ← fderiv_continuousMultilinear_apply_const_apply (hd x)]
  simp_rw [hsym]
  rfl

end Third

/-! ## The terms -/

section Term

variable {β : ℝ} (R : WeaklyLocal N β)

theorem dirDeriv_term_swap01 (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (e0 e1 e2 : Link ℤ) (X0 X1 X2 : Lie N) :
    dirDeriv (R.term t) A ![e1, e0, e2] ![X1, X0, X2] = dirDeriv (R.term t) A ![e0, e1, e2] ![X0, X1, X2] := by
  rw [Lib.Taylor.dirDeriv_term_eq R le_rfl, Lib.Taylor.dirDeriv_term_eq R le_rfl]
  rw [Lib.LatticeSym.iter3_fin3 (fun i => Lib.Taylor.projF β t (atLink (![e1, e0, e2] i) (![X1, X0, X2] i))),
    Lib.LatticeSym.iter3_fin3 (fun i => Lib.Taylor.projF β t (atLink (![e0, e1, e2] i) (![X0, X1, X2] i)))]
  exact (Lib.LatticeSym.iter3_swap01 (Lib.Taylor.contDiff_gX (R.smooth t.2)) _ _ _ _).symm

theorem dirDeriv_term_swap12 (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (e0 e1 e2 : Link ℤ) (X0 X1 X2 : Lie N) :
    dirDeriv (R.term t) A ![e0, e2, e1] ![X0, X2, X1] = dirDeriv (R.term t) A ![e0, e1, e2] ![X0, X1, X2] := by
  rw [Lib.Taylor.dirDeriv_term_eq R le_rfl, Lib.Taylor.dirDeriv_term_eq R le_rfl]
  rw [Lib.LatticeSym.iter3_fin3 (fun i => Lib.Taylor.projF β t (atLink (![e0, e2, e1] i) (![X0, X2, X1] i))),
    Lib.LatticeSym.iter3_fin3 (fun i => Lib.Taylor.projF β t (atLink (![e0, e1, e2] i) (![X0, X1, X2] i)))]
  exact (iter3_swap12 (Lib.Taylor.contDiff_gX (R.smooth t.2)) _ _ _ _).symm

theorem deriv_swap01 (A : Field ℤ (Lie N)) (e0 e1 e2 : Link ℤ) (X0 X1 X2 : Lie N) :
    R.deriv A ![e1, e0, e2] ![X1, X0, X2] = R.deriv A ![e0, e1, e2] ![X0, X1, X2] :=
  tsum_congr fun t => dirDeriv_term_swap01 R t A e0 e1 e2 X0 X1 X2

theorem deriv_swap12 (A : Field ℤ (Lie N)) (e0 e1 e2 : Link ℤ) (X0 X1 X2 : Lie N) :
    R.deriv A ![e0, e2, e1] ![X0, X2, X1] = R.deriv A ![e0, e1, e2] ![X0, X1, X2] :=
  tsum_congr fun t => dirDeriv_term_swap12 R t A e0 e1 e2 X0 X1 X2

end Term

end YMFlow.M2.Proofs.Halving
