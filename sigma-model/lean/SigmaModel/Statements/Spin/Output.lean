module

public import SigmaModel.Statements.Spin.Contraction
public import SigmaModel.Defs.Spin.Divergence

/-!
# Output differentiation and window moments

u.s89.output (L5212–L5218) and the moment half of e.spin.value
(L3402–L3404). The bounded input test is allowed to be merely measurable.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

/-- u.s89.output, L5212–L5218. Input: `SpinOutputShift` and
`SpinAuxPotentialBound`. The terms without a derivative on the source are
integrable by its uniform bound. The derivative at the central output follows by
equivariance. The formula is the cutoff extension of the same Q_i. -/
def SpinOutputRegular.Stmt : Prop :=
  open Classical in
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (A : ℕ → ℝ) (F : FormClass) (c C : ℝ),
  0 < c → 0 < C → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
  ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
  ∀ (l : ℕ) (a K : ℝ), 1 ≤ l → 1 ≤ a → 0 < K →
  ∃ (C' b₀ : ℝ) (h : ℕ), 0 < C' ∧ 1 < b₀ ∧
  ∀ (b b' : ℝ), b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
  ∀ (D : SpinAuxiliary L (spinRadius a b) n) (O : StepOps Lattice Lattice),
    SpinStepChart φ A F c C b σpoly C_L A₀ d D O a →
    let g := ordinaryGrid φ L
    ∀ o : Lattice,
    let S := spinWindow o (spinRadius a b)
    let S' := spinWindow (g.index o) (spinOutputRadius a b')
    ∀ Y : S', Y.1 = g.index o →
    ∀ (f : (S → Amb n) → Tensor n l) (M : ℝ), 0 ≤ M → SpinTensorEquivariant f →
      StronglyMeasurable (fun q : Config S n => f (Bg.ambientConfig q)) →
      (∀ q : Config S n, ‖f (Bg.ambientConfig q)‖ ≤ M) →
    ∃ out : (S' → Amb n) → Tensor n l, SpinCOne out ∧ SpinTensorEquivariant out ∧
      ∀ V : Config S' n,
        let V₀ := Bg.ambientConfig V
        out V₀ = (if spinGood b' 3 V then
          spinChordCutoff (Bg.descendingCutoff 1 2) b' V₀ • D.predictOn g o Y f V else 0) ∧
        ‖out V₀‖ ≤ M ∧ ∀ y,
          spinSiteDeriv out V y ≤ ENNReal.ofReal (C' * M * (spinNoise b)⁻¹ * D.σ ^ h)

/-- e.spin.value, L3402 and L3404. The fixed-order chord estimate, applied along
nearest-neighbour paths, supplies the displayed input. Using an order q>2 makes
the quotient sum over the lifted planar square finite uniformly in its radius. -/
def SpinWindowSizeMoment.Stmt : Prop :=
  ∀ (p q : ℝ≥0) (C J : ℝ), 1 ≤ p → p ≤ q → 2 < q → 0 < C → 1 ≤ J →
  ∃ C' : ℝ, 0 < C' ∧
  ∀ (S : Finset Lattice) (o : S) (b : ℝ) (n : ℕ), 1 < b →
  ∀ (μ : Measure (Config S n)) [IsProbabilityMeasure μ],
    (∀ y : S, SpinLpLe μ q (fun v => ‖(v y : Amb n) - v o‖)
      (C * spinNoise b * euclNorm (y.1 - o.1))) →
    SpinLpLe μ p (fun v => (spinSize o b J v).toReal) C'

end SigmaModel

