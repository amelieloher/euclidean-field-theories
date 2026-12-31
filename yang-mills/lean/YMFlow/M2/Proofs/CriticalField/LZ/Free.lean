module
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import YMFlow.Paper.Defs.S11
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import YMFlow.Defs.LocalTerms
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import YMFlow.Lib.SUChart.SUChart01
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.ContinuousMap.Compact
public import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Graphs.PD1
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Taylor.Taylor27

/-!
# l.criticalfield, helper: the free coordinates of `ℤ⁴` as pairs (coarse point, free cell coordinate)

`freeEquiv : Pt ℤ × FreeIdx b N ≃ FreeLinkZ b N`, `(y, a) ↦ (a.link y, α)` (the tree `𝒯` is invariant under
`bℤ⁴`), the distance `dC` of the coarse cells (a `PDist`), and sums over the free coordinates of decaying weights
(`sum_free_bound`, `erows_dC`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ}

/-! ## Sums over the free coordinates -/

/-- The distance of the coarse cells. -/
def dC (b : ℕ) (p q : FreeLinkZ b N) : ℝ := (pdist (M2.cellZ b p.1.1.1) (M2.cellZ b q.1.1.1) : ℝ)

/-- The weight `1 + |⌊x_p/b⌋|`. -/
def xw (b : ℕ) (p : FreeLinkZ b N) : ℝ := 1 + (pdist (M2.cellZ b p.1.1.1) 0 : ℝ)

theorem xw_pos (b : ℕ) (p : FreeLinkZ b N) : 0 < xw b p := by
  unfold xw; positivity

theorem one_le_xw (b : ℕ) (p : FreeLinkZ b N) : 1 ≤ xw b p := by
  unfold xw; have : (0 : ℝ) ≤ pdist (M2.cellZ b p.1.1.1) 0 := Nat.cast_nonneg _; linarith

theorem dC_nonneg (b : ℕ) (p q : FreeLinkZ b N) : 0 ≤ dC b p q := Nat.cast_nonneg _

theorem pDist_dC (b : ℕ) : Lib.Resolvent.PDist (dC (N := N) b) where
  nonneg := dC_nonneg b
  self p := by unfold dC; rw [Lib.LatticeSym.pdist_self']; simp
  symm p q := by unfold dC; rw [Lib.LatticeSym.pdist_comm']
  tri p q r := by unfold dC; exact_mod_cast Lib.LatticeSym.pdist_triangle _ _ _

/-- `xw q ≤ xw p (1 + d(p,q))`. -/
theorem xw_le (b : ℕ) (p q : FreeLinkZ b N) : xw b q ≤ xw b p * (1 + dC b p q) := by
  unfold xw dC
  have h1 : (pdist (M2.cellZ b q.1.1.1) 0 : ℝ) ≤ pdist (M2.cellZ b p.1.1.1) (M2.cellZ b q.1.1.1) +
      pdist (M2.cellZ b p.1.1.1) 0 := by
    have := Lib.LatticeSym.pdist_triangle (M2.cellZ b q.1.1.1) (M2.cellZ b p.1.1.1) 0
    rw [Lib.LatticeSym.pdist_comm' (M2.cellZ b q.1.1.1) (M2.cellZ b p.1.1.1)] at this
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ pdist (M2.cellZ b p.1.1.1) (M2.cellZ b q.1.1.1) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ pdist (M2.cellZ b p.1.1.1) 0 := Nat.cast_nonneg _
  nlinarith

/-- The row sums of `e^{-l d}`. -/
def SdC (b N : ℕ) (l : ℝ) : ℝ := Fintype.card (FreeIdx b N) * ∑' y : Pt ℤ, Real.exp (-(l * (pdist y 0 : ℝ)))

theorem erows_dC {b : ℕ} (hb : 0 < b) : Lib.Resolvent.ERows (dC (N := N) b) (SdC b N) := by
  intro l hl
  have hs := Lib.Series.summable_decay l hl
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => (Real.exp_pos _).le), fun p => ?_⟩
  have hnn : ∀ q, 0 ≤ Real.exp (-(l * dC b p q)) := fun q => (Real.exp_pos _).le
  have hsh : ∀ x : Pt ℤ, Summable (fun y : Pt ℤ => Real.exp (-(l * (pdist x y : ℝ)))) ∧
      ∑' y : Pt ℤ, Real.exp (-(l * (pdist x y : ℝ))) = ∑' y : Pt ℤ, Real.exp (-(l * (pdist y 0 : ℝ))) := by
    intro x
    constructor
    · rw [← (Equiv.addRight x).summable_iff]
      refine hs.congr fun z => ?_
      simp [Lib.LatticeSym.pdist_comm' x, Lib.Critical.pdist_add_self]
    · rw [← (Equiv.addRight x).tsum_eq]
      refine tsum_congr fun z => ?_
      simp [Lib.LatticeSym.pdist_comm' x, Lib.Critical.pdist_add_self]
  have e : ∀ y (i : FreeIdx b N), Real.exp (-(l * dC b p (Lib.Graphs.freeOf b y i))) =
      Real.exp (-(l * pdist (M2.cellZ b p.1.1.1) y)) := by
    intro y i; simp only [dC, Lib.Graphs.cellZ_freeOf b hb]
  have hsum : Summable fun q => Real.exp (-(l * dC b p q)) := by
    rw [Lib.Graphs.summable_free_iff hb hnn]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ((hsh _).1).mul_left _
  refine ⟨hsum, le_of_eq ?_⟩
  rw [Lib.Graphs.tsum_free hb hsum]
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [tsum_mul_left, (hsh _).2]
  rfl

end YMFlow.M2.Proofs.CriticalField
