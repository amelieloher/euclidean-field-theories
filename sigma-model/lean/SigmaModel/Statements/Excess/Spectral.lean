module

public import SigmaModel.Defs.Excess.Limit
public import SigmaModel.Defs.Excess.Spectral
public import SigmaModel.Statements.Bg.Oper.Jentzsch

/-! x.s16.excess (L7115–L7119), u.s16.excess-bound (L7121–L7124). -/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- Availability of row spectra, including the simple normalized top mode, L7115–L7119
and L6560–L6570. Inputs: `RowTrace.Stmt`, `Bg.Jentzsch.Stmt`, `Bg.JentzschTail.Stmt`.
The continuous row kernel is bounded on the compact product of spheres. -/
def CountSpectra.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → Nonempty (CountFamily n)

/-- Real-time extension, L7115–L7119. Inputs: `RowTrace.Stmt`,
`LocRectangleRealTime.Stmt` and `LocCylinderPressure.Stmt`. The mass-normalized
formula uses an absolutely convergent series, from `CountSpectrum.summable_sq`. -/
def CountRealTime.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β p : ℝ, 0 < β → IsPressure n β p →
    ∀ (w : ℕ) [NeZero w], 3 ≤ w → ∀ D : CountSpectrum n β w,
      0 ≤ D.rate p ∧
      (∀ t : ℝ, 2 ≤ t →
        Summable (fun i : {i : D.Index // i ≠ D.top} => D.weight i.val ^ t) ∧
        0 ≤ D.excited t ∧ 0 ≤ D.realExcess p t) ∧
      AntitoneOn D.excited (Set.Ici 2) ∧
      Tendsto D.excited atTop (𝓝 0) ∧
      ConvexOn ℝ (Set.Ici 2) (D.realExcess p) ∧
      AntitoneOn (fun t => D.realExcess p t / (t * w)) (Set.Ici 2) ∧
      ∀ t : ℕ, ∀ [NeZero t], 3 ≤ t → D.realExcess p t = excess n β p t w

/-- Comparing with a smaller square, L7121–L7124. `CountRealTime.Stmt` and
`LocRectanglePressure.Stmt` supply the comparisons. At the application take
`b = 32 * r₀`, with bounded square excess from the screening entry estimate. -/
def CountExcessBound.Stmt : Prop :=
  ∀ (g : ℝ → ℕ → ℝ), CountMesh g → ∀ b : ℕ, 3 ≤ b →
    ∀ t : ℝ, ∀ w : ℕ, (b : ℝ) ≤ t → b ≤ w → 0 ≤ g t w →
      0 ≤ g t w ∧ g t w ≤ (t * w / (b : ℝ) ^ 2) * g b b

end SigmaModel
