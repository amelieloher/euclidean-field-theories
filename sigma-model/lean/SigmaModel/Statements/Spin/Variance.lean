module

public import SigmaModel.Statements.Spin.Means
public import SigmaModel.Statements.Spin.Planar

/-!
# Spin variance of a zero-mass array

t.spin.variance (L3652–L3659), e.spin.cov and e.spin.same (L3668–L3738),
u.s89.variance-sum (L3740–L3783), and the normalization (L3796–L3802).
The Fourier side uses the finite lifted array, including on translated squares.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- Spin sum of one component on a period, with coefficients lifted to the plane. -/
def spinVarianceObservable {n : ℕ} {G : Type} [AddCommGroup G] (T : Periods G)
    (s : Fin n) (c : Lattice →₀ ℂ) (q : Config G n) : ℂ :=
  c.sum fun x a => a * (((q (T.proj x) : Amb n) s : ℝ) : ℂ)

/-- Conditional covariance summed in the spin components, as in L3668. -/
def spinConditionalCov {n i : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (F G : Config (X.Grp i) n → Amb n) : ℝ :=
  ∫ V, let π := X.locBelow g b β i V
       let f := ∫ q, F q ∂π
       let h := ∫ q, G q ∂π
       ∫ q, inner ℝ (F q - f) (G q - h) ∂π
    ∂X.locMarginal g b β (i + 1)

/-- Periodized V_i of L3668. The two arguments are lifted microscopic sites. -/
def spinPeriodCov {G : Type} [AddCommGroup G] (T : Periods G)
    (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (i : ℕ) (x y : Lattice) : ℝ :=
  foldKernel T.lift T.proj (spinPlanarCov g C i) (T.proj x) (T.proj y)

/-- The error E_xy after subtracting the Gaussian leading term (L3669–L3672). -/
def spinCovError {n i : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (C : ℕ → Lattice → Lattice → ℝ) (F : Lattice → Config (X.Grp i) n → Amb n)
    (x y : Lattice) : ℝ :=
  spinConditionalCov X g b β (F x) (F y) -
    ((n : ℝ) - 1) * spinNoise (b i) ^ 2 * spinPeriodCov (X.per 0) g C i x y

/-- L3655–L3656 with a real component index. The Bochner integral is the
squared L² norm. Boundedness of the finite linear combination and the probability
property of `torusLaw` give integrability. -/
def SpinVarianceBound {n R : ℕ} [NeZero R] (L j : ℕ) (β B A : ℝ)
    (s : Fin n) (c : Lattice →₀ ℂ) : Prop :=
  let μ := torusLaw β R R n
  let f := spinVarianceObservable (Periods.square R R) s c
  Integrable (fun q => ‖f q‖ ^ 2) μ ∧
  |β / mobilityScale n β B * (∫ q, ‖f q‖ ^ 2 ∂μ) -
      (((n : ℝ) - 1) / n) * spinMinusSq c| ≤
    A * ((L : ℝ) ^ j) ^ 2 / B * c.sum (fun _ a => ‖a‖ ^ 2)

/-- t.spin.variance, L3652–L3659. Inputs: the estimate of the covariance sums,
`SpinPlanarDecomposition`, `SpinPlanarRemainder` and rotation invariance.
The enlarged power of the margin is chosen before the stiffness threshold.
Every component has the same estimate, including the first one of the paper. -/
def SpinVariance.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H ≥ H₀, ∀ mStar : ℕ, 1 ≤ mStar →
    ∃ A P₀ : ℝ, 0 < A ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (β B : ℝ) (j R : ℕ) [NeZero R], H ≤ β → b₀ ≤ B → 3 ≤ R →
      j ≤ gridTop n L H β → IsRemaining n β ((L : ℝ) ^ j) B →
      (IsFullWeakPeriod n L mStar H β R ∨
        LocMargin L (gridTop n L H β) j R R B Pper) →
    ∀ (o : Lattice) (c : Lattice →₀ ℂ), c.sum (fun _ a => a) = 0 →
      c.support ⊆ (spinDescendants (L ^ j) 0 none).image (fun x => o + x) →
      ∀ s : Fin n, SpinVarianceBound (R := R) L j β B A s c

end

end SigmaModel
