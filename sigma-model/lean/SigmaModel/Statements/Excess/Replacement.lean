module

public import SigmaModel.Defs.Excess.Rows
public import SigmaModel.Statements.Bg.Oper.HSTrace

/-! u.s16.hs (L7282–L7286), u.s16.replace (L7295–L7305), u.s16.sides (L7295–L7306). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Ground-state projection and Hilbert–Schmidt identities, L7282–L7286.
Inputs: `Bg.Jentzsch.Stmt`, `Bg.TraceIteratedKernel.Stmt`,
`Bg.HSKernelNorm.Stmt`. The three kernels are continuous on the compact row product. -/
def CountHS.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ∀ w : ℕ, 3 ≤ w → ∀ D : CountSpectrum n β w,
    ∃ ψ : C(Config (Fin w) n, ℝ), D.IsGroundState ψ ∧
      ∀ j : ℕ, 1 ≤ j →
        let ν := productUnif (Fin w) n
        let k := fun q : Config (Fin w) n × Config (Fin w) n => D.kernel j q.1 q.2
        let P := fun q : Config (Fin w) n × Config (Fin w) n => ψ q.1 * ψ q.2
        Integrable (fun q => (k q - P q) ^ 2) (ν.prod ν) ∧
        (∫ q, (k q - P q) ^ 2 ∂ν.prod ν) = D.excited (2 * (j : ℝ)) ∧
        Integrable (fun q => k q ^ 2) (ν.prod ν) ∧
        (∫ q, k q ^ 2 ∂ν.prod ν) = 1 + D.excited (2 * (j : ℝ))

/-- Integrate the discarded rows of a finite rectangle, L7295–L7302. Inputs:
`RowPartitionCycle.Stmt` and `Bg.TraceIteratedKernel.Stmt`.
The row restriction and the path densities are continuous. -/
def CountStripLaw.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ∀ (a b w : ℕ) [NeZero (a + b)] [NeZero w], 3 ≤ a + b → 3 ≤ w → 1 ≤ b →
    ∀ D : CountSpectrum n β w,
      let ν := Measure.pi fun _ : Fin (a + 1) => productUnif (Fin w) n
      let density := fun q => ENNReal.ofReal (D.stripWeight (D.kernel b) q)
      (∫⁻ q, density q ∂ν) = ENNReal.ofReal (1 + D.excited (a + b : ℕ)) ∧
      Measure.map (countStripRestrict (a := a) (b := b)) (torusLaw β (a + b) w n) =
        normalize (ν.withDensity density)

/-- Closing-power replacement, L7297–L7305. Inputs: `CountStripLaw.Stmt`,
`CountHS.Stmt`, `Bg.TotalVariationDensity.Stmt`, and the ground-state equation.
Cauchy–Schwarz uses two square-integrable kernels and the strip has mass one. -/
def CountReplace.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ∀ (a b w : ℕ) [NeZero (a + b)] [NeZero w], 3 ≤ a + b → 3 ≤ w →
    1 ≤ a → 1 ≤ b → ∀ (D : CountSpectrum n β w) (ψ : C(Config (Fin w) n, ℝ)),
      D.IsGroundState ψ →
      IsProbabilityMeasure (D.openStrip a ψ) ∧
      Bg.tv (Measure.map (countStripRestrict (a := a) (b := b)) (torusLaw β (a + b) w n))
        (D.openStrip a ψ) ≤ ENNReal.ofReal (D.closingError a b)

/-- Change one period, L7295–L7305. Inputs: `CountReplace.Stmt` and
`Bg.TotalVariation.Stmt`. The translated test square is a measurable restriction
of the same retained rows after recentering on each torus. -/
def CountOneSide.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
    ∀ (R U w : ℕ) [NeZero R] [NeZero U] [NeZero w], 12 ≤ R → R ≤ U → U ≤ 2 * R →
    R ≤ w → w ≤ 2 * R → ∀ (D : CountSpectrum n β w),
    ∀ (o : Site 0 0) (s : ℕ), 3 * s ≤ R →
      Bg.tv (countRectMarginal (n := n) (t := R) (w := w) β (square o s))
        (countRectMarginal (n := n) (t := U) (w := w) β (square o s)) ≤
        ENNReal.ofReal (D.closingError (R / 3) (R - R / 3)) +
          ENNReal.ofReal (D.closingError (R / 3) (U - R / 3))

end SigmaModel
