module

public import SigmaModel.Statements.Range.Weighted

/-!
# t.range/upper (P2:L6544–6560, L6567–6611)
The length comparison and the empty-support cases used in assembly.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

/-- Separation in pairwise form gives the radius bounds needed for
the two heat estimates. This uses the triangle inequality of siteDist. -/
def RelaxRadiusSeparation.Stmt : Prop :=
  ∀ (R : ℕ) (A B : Finset (Site R R)), A.Nonempty → B.Nonempty →
    ∀ s : ℕ, (∀ x ∈ A, ∀ y ∈ B, s ≤ siteDist x y) →
      (∀ x, s ≤ rangeRadius A x + rangeRadius B x) ∧
      ∀ x ∈ B, s ≤ rangeRadius A x

/-- P2:L6547–6549. Change from the scale h=g+z and ell=max(1,√(β/h))
to the printed ξ with g=d/Tβ. The constants precede β and the shift. -/
def RelaxRangeScale.Stmt : Prop :=
  ∀ (d c C : ℝ), 0 < d → d ≤ 1 → 0 < c → 0 < C →
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (β z : ℝ), 1 ≤ β → 0 ≤ z → z ≤ β →
      let g := d / tBeta n β
      let ell := relaxHeatLength β g z
      let ξ := rangeLength n β z
      0 < g ∧ g ≤ β ∧ 0 < ξ ∧ z ≤ β / ξ ^ 2 ∧
      (∀ s : ℝ, 0 ≤ s →
        ∀ (f m : ℝ), 0 ≤ f → 0 ≤ m →
          m ≤ 2 * C * Real.exp (-(c * s / (2 * ell))) * f →
          m ≤ C' * Real.exp (-(c' * s / ξ)) * f) ∧
      ∀ s : ℝ, 0 ≤ s →
        ∀ (f m : ℝ), 0 ≤ f → 0 ≤ m →
          √(g + z) * m ≤ √(C / c) * Real.exp (-(c * s / (2 * ell))) * f →
          √β / ξ * m ≤ C' * Real.exp (-(c' * s / ξ)) * f

/-- P2:L312–320, empty supports. A centred empty-support scalar is
zero, and its graph derivative vanishes by single-valuedness.
The inverse of zero is zero by uniqueness; the empty mask is zero. -/
def RelaxEmptySupport.Stmt : Prop :=
  ∀ {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ],
    Bg.Spectrum.IsClosedGraph (gradGraph μ) →
    ∀ (A B : Finset ι) (F G : RangeState μ) (X : FormL2 μ) (z : ℝ), 0 ≤ z →
      IsCentredOn μ A F → IsCentredOn μ B G → IsGradientInverse μ z F.snd X →
      (A = ∅ ∨ B = ∅) → ⟪G.snd, X⟫_ℂ = 0 ∧ formRestrict B X = 0

end SigmaModel
