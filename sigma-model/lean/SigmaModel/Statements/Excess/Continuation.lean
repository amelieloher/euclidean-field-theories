module

public import SigmaModel.Defs.Excess.Continuation
public import SigmaModel.Statements.Excess.Limits
public import SigmaModel.Statements.Bg.Complex.TracePowers
public import SigmaModel.Statements.Reflection.Shifted
public import SigmaModel.Statements.Reflection.Slit

/-! l.count.slope/continuation (L7163–L7191), l.count.slope (L7150–L7214). -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

/-- The normalized shifted power, L7163–L7184 (G12). Inputs:
`RowShiftedTrace.Stmt`, `Bg.TracePowers.Stmt` and `quotientPartition_secondAxis`.
The complex series is absolutely convergent for real part at least two.
The integer value identifies the positive shifted partition function. -/
def CountShiftedPower.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ∀ (w y : ℕ) [NeZero w], 3 ≤ w → ∀ D : CountSpectrum n β w,
    let ν := productUnif (Fin w) n
    ∃ U : Bg.OperatorL2 ν →L[ℂ] Bg.OperatorL2 ν,
      (∀ f, U f =ᵐ[ν] fun q => f (fun i => q (Bg.cycleNext^[y] i))) ∧
      let f := D.shiftedPower U
      DifferentiableOn ℂ f {z | 2 < z.re} ∧
      (∀ z : ℂ, 2 ≤ z.re → Summable (fun i => ‖D.shiftedTerm U z i‖) ∧
        ‖f z‖ ≤ 1 + D.excited z.re) ∧
      ∀ (t : ℕ) [Finite (Bg.Lattice ⧸ Bg.periodLattice !![(t : ℤ), 0; y, w])],
        3 ≤ t → f t =
          ((quotientPartition (Bg.periodLattice !![(t : ℤ), 0; y, w]) n β : ℝ) : ℂ) /
          (‖D.operator‖ : ℂ) ^ t

/-- The bounds for the slit, L7163–L7191 and L7199–L7202.
Inputs: `CountShiftedPower.Stmt`, `CountNormLimit.Stmt` and the rotation limit at the
single point 24/7. The first input bound is in microscopic time. The integer second-axis
bound uses width 625*m*t and the rotation input is stated as the scalar limit at 24*k*h.
Holomorphy and the half-plane bound at finite temperature give Cauchy control between mesh
points on the slit. The limit order is first temperature at fixed k and m, then m. -/
def CountContinuation.Stmt : Prop :=
  ∀ (U : Ultrafilter ℝ), (U : Filter ℝ) ≤ atTop →
  ∀ (h : ℝ → ℕ) (g s : ℝ → ℝ → ℕ → ℝ) (a : ℝ → ℕ → ℝ)
    (s₀ C : ℝ) (G : ℝ → ℝ → ℝ) (k : ℕ),
    0 < s₀ → 2 * s₀ < (k : ℝ) / 4 → Tendsto h atTop atTop →
    CountLimit U h g s₀ C G → CountLimitShape s₀ C G → CountNormLimits U h s₀ G a s →
    (∀ᶠ β in (U : Filter ℝ), ∀ w ≥ 3, AntitoneOn (fun t => s β t w) (Set.Ici 2)) →
    (∀ m : ℕ, 1 ≤ m →
      let Y : ℝ := (4375 * m * k : ℕ)
      let w := fun β => 4375 * m * k * h β
      let y := fun β => 7 * k * h β
      ∃ f : ℝ → ℂ → ℂ,
        (∀ᶠ β in (U : Filter ℝ),
          DifferentiableOn ℂ (f β) {z | 2 < z.re} ∧
          (∀ z : ℂ, 2 < z.re → ‖f β z‖ ≤ 1 + s β z.re (w β)) ∧
          ∀ t : ℕ, 3 ≤ t →
            ‖f β t‖ ≤ Real.exp (g β (y β) (625 * m * t) - t * a β (w β))) ∧
        Tendsto (fun β => ‖f β ((24 * k * h β : ℕ) : ℂ)‖) (U : Filter ℝ)
          (𝓝 (Real.exp (countResidual s₀ G (25 * k) (24 * Y / 25) -
            24 * k * countSlope s₀ G Y)))) →
    CountSlitData (countSlope s₀ G) k

/-- Power decay of the limiting slope, L7150–L7155 and L7199–L7213.
Use `CountContinuation.Stmt` and `CountSlitContraction.Stmt` before iterating
the scalar inequality. The constants are common to all limit functions. -/
def CountSlopeDecay.Stmt : Prop :=
  ∀ (s₀ C : ℝ) (k₀ : ℕ), 0 < s₀ → 0 < C → 2 * s₀ < (k₀ : ℝ) / 4 →
    ∃ C' δ : ℝ, 0 < C' ∧ 0 < δ ∧ δ < 1 ∧
      ∀ G : ℝ → ℝ → ℝ, CountLimitShape s₀ C G →
      (∀ k : ℕ, k₀ ≤ k → CountSlitData (countSlope s₀ G) k) →
      ∀ X : ℝ, 2 * s₀ ≤ X → countSlope s₀ G X ≤ C' * X ^ (-δ)

end SigmaModel
