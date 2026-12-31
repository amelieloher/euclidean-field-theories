module

public import SigmaModel.Statements.Spin.Expansion

/-!
# Covariance expansion of a small tilt

u.s89.cov-expansion (L3678–L3687) and l.spin.contraction/ii
(L3483–L3487). Parity means orthogonality of the output tensor components
under reflection at the pole, with no symmetry assumption on the Gaussian mean.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- Covariance with full contraction over the output components. -/
def spinContractedCovariance {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) (f g : X → E) : ℝ :=
  ∫ z, inner ℝ (f z - ∫ x, f x ∂μ) (g z - ∫ x, g x ∂μ) ∂μ

/-- Fully centred triple contraction, with one real insertion. -/
def spinContractedTriple {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X) (f g : X → E) (W : X → ℝ) : ℝ :=
  ∫ z, inner ℝ (f z - ∫ x, f x ∂μ) (g z - ∫ x, g x ∂μ) *
    (W z - ∫ x, W x ∂μ) ∂μ

/-- u.s89.cov-expansion, L3678–L3687. Use moment differentiation of the normalized
tilt in `Bg.JointCumulantDerivative`. The scalar perturbation W₂ has no assumed
parity. Boundedness and strong measurability give integrability of all displayed
terms, including at intermediate tilts. -/
def SpinCovarianceTilt.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (g K : ℝ) (f h : X → E) (e : E) (A B : ℕ → X → E) (W U : X → ℝ),
    0 < g → g ≤ 1 → 1 ≤ K → K * g ^ 2 ≤ 1 →
    StronglyMeasurable f → StronglyMeasurable h → Measurable W → Measurable U →
    (∀ m, StronglyMeasurable (A m) ∧ StronglyMeasurable (B m)) →
    (∀ m z, 1 ≤ m → m ≤ 4 → ‖A m z‖ + ‖B m z‖ ≤ K) →
    (∀ m k z y, Odd (m + k) → inner ℝ (A m z) (B k y) = 0) →
    (∀ z, |W z| ≤ K * g ^ 2 ∧ |U z| ≤ K ∧ |W z - g ^ 2 * U z| ≤ K * g ^ 4) →
    (∀ z, ‖f z - e - ∑ m ∈ Finset.Icc 1 4, g ^ m • A m z‖ ≤ K * g ^ 5 ∧
      ‖h z - e - ∑ m ∈ Finset.Icc 1 4, g ^ m • B m z‖ ≤ K * g ^ 5) →
    let μ' := μ.tilted (fun z => -W z)
    let lead := spinContractedCovariance μ (A 1) (B 1)
    let corr := (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (B (4 - m))) -
      spinContractedTriple μ (A 1) (B 1) U
    |spinContractedCovariance μ' f h - g ^ 2 * lead - g ^ 4 * corr| ≤ C * K ^ 6 * g ^ 6

end

end SigmaModel
