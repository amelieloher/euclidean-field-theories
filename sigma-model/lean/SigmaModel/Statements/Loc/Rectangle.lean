module

public import SigmaModel.Defs.Loc.Pressure
public import SigmaModel.Statements.Model.Trace

/-! l.loc.rectangle/i and u.s89.excess-upper (L2770-L2779, L3185, L3212-L3216). -/

@[expose] public section

open MeasureTheory Filter

namespace SigmaModel

/-- Existence of the joint pressure limit (L2779). Use comparison under deletion of microscopic
bonds and tiling with rectangles. The reference measures are probability measures for `n ≥ 3`.
The pressure is unique by uniqueness of limits. -/
def LocPressureExists.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β → ∃ p : ℝ, IsPressure n β p

/-- The two normalized excess comparisons and nonnegativity (l.loc.rectangle/i, L2771, L2779).
Inputs are `RowTrace.Stmt` and the joint pressure limit. The names `t,w` denote legal microscopic
sides. Convexity is written on the integer mesh, separately in both directions. -/
def LocRectanglePressure.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β p : ℝ, 0 < β → IsPressure n β p →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
      let g := excess n β p t w
      0 ≤ g ∧
      2 * excess n β p (t + 1) w ≤ g + excess n β p (t + 2) w ∧
      2 * excess n β p t (w + 1) ≤ g + excess n β p t (w + 2) ∧
      excess n β p (t + 1) w / (((t + 1 : ℕ) : ℝ) * w) ≤ g / ((t : ℝ) * w) ∧
      excess n β p t (w + 1) / ((t : ℝ) * (w + 1 : ℕ)) ≤ g / ((t : ℝ) * w)

/-- Cylinder comparison needed at L7286 and L7829. The row operator is the one in
`RowTrace.Stmt`. The finite-cylinder partition functions are positive by compact integration. -/
def LocCylinderPressure.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β p : ℝ, 0 < β → IsPressure n β p →
    ∀ (w : ℕ) [NeZero w], 3 ≤ w →
    let μ := productUnif (Fin w) n
    ∀ K : Bg.OperatorL2 μ →L[ℂ] Bg.OperatorL2 μ,
      Bg.RepresentsKernel μ μ (rowTransferKernel β) K →
      0 < ‖K‖ ∧ (w : ℝ) * p ≤ Real.log ‖K‖ ∧
      Tendsto (fun t : ℕ => Real.log (partitionFn β (t + 3) w n) / (t + 3 : ℕ))
        atTop (nhds (Real.log ‖K‖))

/-- The spectral extension used at real times in Section 16 (L7115-L7125).
`RowTrace.Stmt` identifies the integer values. Squared summability from the row kernel
and `Bg.TraceClass` suffice for spectral powers at `t ≥ 2`, as used by
`CountRealTime.Stmt`. -/
def LocRectangleRealTime.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β p : ℝ, 0 < β → IsPressure n β p →
    ∀ (w : ℕ) [NeZero w], 3 ≤ w →
    let μ := productUnif (Fin w) n
    ∀ (K : Bg.OperatorL2 μ →L[ℂ] Bg.OperatorL2 μ),
      Bg.RepresentsKernel μ μ (rowTransferKernel β) K →
    ∀ (ι : Type) (e : HilbertBasis ι ℂ (Bg.OperatorL2 μ)) (s : ι → ℝ),
      Bg.TraceClass.IsEigenbasis K e s →
    let tr := fun t : ℝ => ∑' j, (s j) ^ t
    let g := fun t : ℝ => Real.log (tr t) - t * w * p
    (∀ t : ℝ, 2 ≤ t → Summable (fun j => (s j) ^ t) ∧ 0 < tr t ∧ 0 ≤ g t) ∧
    (∀ (t : ℕ) [NeZero t], 3 ≤ t → g t = excess n β p t w) ∧
    ConvexOn ℝ (Set.Ici 2) g ∧
    AntitoneOn (fun t : ℝ => g t / (t * w)) (Set.Ici 2)

end SigmaModel

