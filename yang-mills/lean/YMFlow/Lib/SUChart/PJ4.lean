module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.RJ1
public import YMFlow.Defs.Admissible
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Field
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Heat
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Paper.Defs.S8
public import YMFlow.Paper.Defs.S9

/-!
# YMFlow.Lib.SUChart.PJ4

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Output.Conj`: `rho_conj`, `integral_conj`, `treeOne_conj`, `qLocal_conj`, already in the library: imported from
  `YMFlow.Lib.SUChart.RJ1`
- `YMFlow.M2.Proofs.Output.Fix`: `segPos_gaugeAct`, `segNeg_gaugeAct`, `segProd_gaugeAct`, `pathPt_succ`, `pathPt_four`, `pathProd_gaugeAct`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.SUChart

variable {N : ℕ} {ε : ℝ}

section Paths

variable {R : Type} [CommRing R]

theorem segPos_gaugeAct (g : Gauge R N) (U : Field R (SU N)) (p : Pt R) (i : Dir) (k : ℕ) :
    segPos (gaugeAct g U) p i k = g p * segPos U p i k * (g (p + (k : R) • unit i))⁻¹ := by
  induction k with
  | zero => simp [segPos]
  | succ k ih =>
    simp only [segPos, ih, gaugeAct, Link.tgt]
    have : p + (k : R) • unit i + unit i = p + ((k + 1 : ℕ) : R) • unit i := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [this]
    group

theorem segNeg_gaugeAct (g : Gauge R N) (U : Field R (SU N)) (p : Pt R) (i : Dir) (k : ℕ) :
    segNeg (gaugeAct g U) p i k = g p * segNeg U p i k * (g (p - (k : R) • unit i))⁻¹ := by
  induction k with
  | zero => simp [segNeg]
  | succ k ih =>
    simp only [segNeg, ih, gaugeAct, Link.tgt]
    have : p - ((k + 1 : ℕ) : R) • unit i + unit i = p - (k : R) • unit i := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [this]
    group

theorem segProd_gaugeAct (g : Gauge R N) (U : Field R (SU N)) (p : Pt R) (i : Dir) (t : ℤ) :
    segProd (gaugeAct g U) p i t = g p * segProd U p i t * (g (p + (t : R) • unit i))⁻¹ := by
  unfold segProd
  split_ifs with ht
  · rw [segPos_gaugeAct]
    congr 4
    have : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht
    rw [← this]
    push_cast
    rfl
  · rw [segNeg_gaugeAct]
    congr 4
    have : (((-t).toNat : ℕ) : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    have h2 : (((-t).toNat : ℕ) : R) = ((-t : ℤ) : R) := by rw [← this]; push_cast; rfl
    rw [h2]
    push_cast
    rw [neg_smul, sub_neg_eq_add]

theorem pathPt_succ (o : Pt R) (z : Pt ℤ) (k : Dir) :
    pathPt o z k + ((z k : ℤ) : R) • unit k = pathPt o z ((k : ℕ) + 1) := by
  unfold pathPt
  rw [add_assoc]
  congr 1
  fin_cases k <;> simp [Fin.sum_univ_four, add_assoc]

theorem pathPt_four (o : Pt R) (z : Pt ℤ) : pathPt o z 4 = o + fun k => ((z k : ℤ) : R) := by
  unfold pathPt
  congr 1
  funext k
  have : ∀ l : Dir, (l : ℕ) < 4 := fun l => l.2
  simp [this, unit, Pi.single_apply]

theorem pathProd_gaugeAct (g : Gauge R N) (U : Field R (SU N)) (o : Pt R) (z : Pt ℤ) :
    pathProd (gaugeAct g U) o z = g o * pathProd U o z * (g (o + fun k => ((z k : ℤ) : R)))⁻¹ := by
  unfold pathProd
  simp only [segProd_gaugeAct]
  have h0 : pathPt o z 0 + ((z 0 : ℤ) : R) • unit 0 = pathPt o z 1 := pathPt_succ o z 0
  have h1 : pathPt o z 1 + ((z 1 : ℤ) : R) • unit 1 = pathPt o z 2 := pathPt_succ o z 1
  have h2 : pathPt o z 2 + ((z 2 : ℤ) : R) • unit 2 = pathPt o z 3 := pathPt_succ o z 2
  have h3 : pathPt o z 3 + ((z 3 : ℤ) : R) • unit 3 = pathPt o z 4 := pathPt_succ o z 3
  rw [h0, h1, h2, h3, YMFlow.Lib.Resolvent.pathPt_zero, pathPt_four]
  group

end Paths

section Bounds

variable {R : Type} [CommRing R]

end Bounds

end YMFlow.Lib.SUChart
end
end
