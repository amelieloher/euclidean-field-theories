module

public import SigmaModel.Defs.Spin.Inverse
public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# Bounds for the chart inverse

e.spin.flow (L3345–L3356). Use the finite series instead of the diffusion.
`Bg.GaussianNeumannInverse` supplies the weak identity and the integrability of its terms.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- e.spin.flow, L3351–L3356. Measurability jointly with the output.
Input: `Bg.GaussianNeumannMeasurable` applied to the jointly measurable score. -/
def SpinInverseMeasurable.Stmt : Prop :=
  ∀ {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : Ω → I → ℝ) (W f : Ω → (I → ℝ) → ℝ) (J : ℕ),
    Measurable m → Measurable (Function.uncurry f) →
    Measurable (fun z : Ω × (I → ℝ) => fun i => Bg.coordDeriv i (W z.1) z.2) →
    Measurable (fun z : Ω × (I → ℝ) => fun i =>
      spinInverse P (m z.1) (W z.1) (f z.1) J z.2 i)

/-- e.spin.flow, L3349–L3356. Locality of the series.
Inputs: `Bg.GaussianNeumannEnvelope` and weighted kernel composition. The bounds are
weighted row sums. The column indices are individual chart coordinates, including
their site. The second weighted row sum is small in the application but only its
finiteness is needed for a fixed series order. -/
def SpinInverseLocality.Stmt : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → I → ℝ),
    (∀ i j, 0 ≤ d i j) → (∀ i, d i i = 0) →
    (∀ i j k, d i k ≤ d i j + d j k) →
    ∀ (α σ : ℝ), 0 < α → 0 < σ →
    ∀ (P : Matrix I I ℝ) (m : I → ℝ) (W f : (I → ℝ) → ℝ) (a s : I → ℝ)
      (H : Matrix I I ℝ) (A T : ℝ), P.PosDef →
      0 ≤ A → 0 ≤ T → ContDiff ℝ 2 W → ContDiff ℝ 1 f →
      (∀ z i, |Bg.coordDeriv i W z| ≤ s i) →
      (∀ z i j, |Bg.coordDeriv j (Bg.coordDeriv i W) z| ≤ H i j) →
      (∀ z i, |Bg.coordDeriv i f z| ≤ a i) →
      let N := spinInverseEnvelope P s H
      let w := fun i j => spinInverseWeight α σ (d i j)
      (∀ i, ∑ j, w i j * |P i j| ≤ A) →
      (∀ i, ∑ j, w i j * |N i j| ≤ T) →
      ∀ (J : ℕ) z i, |spinInverse P m W f J z i| ≤
        A * (∑ h ∈ Finset.range (J + 1), T ^ h) * ∑ j, (w i j)⁻¹ * a j

end SigmaModel
