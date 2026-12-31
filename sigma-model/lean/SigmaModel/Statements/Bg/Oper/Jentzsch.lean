module

public import SigmaModel.Statements.Bg.Oper.TraceClass
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# b.jentzsch

u.s1415.topsimple uses the simple positive top mode at every width (L6560, L6570–L6576).
u.s16.hs then subtracts its rank-one kernel (L7282–L7286). e.point.tail uses simplicity
and invariance of the positive normalised eigenfunction (L7820).
The kernel is the real strictly positive Boltzmann factor (L275–L278). The row law is
finite and nonzero for n ≥ 1. Compactness, self-adjoint positivity and square summable eigenvalues
are supplied by the row-kernel/trace argument at L2779 and L6570.
There is no estimate constant.
-/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

universe u v

/-- Positive eigenfunction and simplicity at fixed width (L6560, L6570–L6576). -/
def Jentzsch.Stmt : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ], μ ≠ 0 →
    ∀ (k : X × X → ℝ), Continuous k → (∀ p, 0 < k p) →
    ∀ (A : OperatorL2 μ →L[ℂ] OperatorL2 μ), IsCompactOperator A → A.IsPositive →
      RepresentsKernel μ μ (fun p => k p) A →
      0 < ‖A‖ ∧ ∃ (ψ : C(X, ℝ)) (v : OperatorL2 μ),
        (∀ x, 0 < ψ x) ∧ (v =ᵐ[μ] fun x => (ψ x : ℂ)) ∧ ‖v‖ = 1 ∧
        A v = (‖A‖ : ℂ) • v ∧
        (∀ f, A f = (‖A‖ : ℂ) • f → ∃ c : ℂ, f = c • v)

/-- The total weight of the remaining modes tends to zero for u.s1415.topsimple
and u.s16.hs (L6570–L6576, L7282–L7286). -/
def JentzschTail.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (v : E), 0 < ‖A‖ → ‖v‖ = 1 → A v = (‖A‖ : ℂ) • v →
    (∀ f, A f = (‖A‖ : ℂ) • f → ∃ c : ℂ, f = c • v) →
    ∀ (ι : Type v) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ), TraceClass.IsEigenbasis A e ev →
      Summable (fun i => ev i ^ 2) →
      ∃! j : ι, ev j = ‖A‖ ∧
        Tendsto (fun m : ℕ => ∑' i : {i // i ≠ j},
          (ev i.val / ‖A‖) ^ (m + 2)) atTop (𝓝 0)

end SigmaModel.Bg
