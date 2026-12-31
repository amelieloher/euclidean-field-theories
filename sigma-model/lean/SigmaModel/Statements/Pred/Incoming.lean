module

public import SigmaModel.Defs.Pred.Matrix

/-!
# a.clk.step, u.clk.history-input, u.grad.weightsRef
P2:L945–965, L2313–2338, L2440–2457, L2897, L3230–3256.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix ContDiff

namespace SigmaModel

/-- Rotation invariance gives zero row sums of the scalar Hessian at
alignment (P2:L2382). This includes all legal sides, n=3 and level zero. -/
def CutScalarHessian.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ τ : ℝ, 0 < τ →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      ContDiffOn ℝ ∞ (normalizedExtension U) (ambientChart (chart τ)) →
      (∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig a q) = U q) →
      IsScalarHessian U K → K.transpose = K ∧ ∀ x, ∑ y, K x y = 0

/-- Transfer the regularity of F and the quadratic estimate to the Compact
incoming regularity of U. Constants depend on n and on the incoming bounds
through order four and the agreement bound M'. Uniform in τ and b.
P2:L949–953, L2316–2323, L2440–2450. -/
def CutIncomingRegular.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ csp B : ℝ, 0 < csp → 0 < B →
    ∀ M₄ M' : ℝ, 0 < M₄ → 0 < M' →
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → ∀ b τ p M, 0 < b → 0 < τ →
      M 4 = M₄ → ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      StepRegular τ csp b M M' p U K →
      (∀ x y, |K x y| ≤ B * Real.exp (-2 * csp * siteDist x y)) →
      IsRegularEnergy τ C a U

/-- Uniform graph geometry in both directions, including wrap. P2:L2440–2457.
The constant in the averaging estimates depends only on α. -/
def CutGridDistance.Stmt : Prop :=
  (∀ g : Grid, g.Legal →
    (∀ x y : g.X, (g.L : ℝ) * ((siteDist (g.index x) (g.index y) : ℝ) - 2) ≤
      siteDist x y) ∧
    (∀ x y : Lattice, (g.L : ℝ) *
      ((stepNorm (g.liftIndex x - g.liftIndex y) : ℝ) - 2) ≤ stepNorm (x-y)) ∧
    (∀ x y : Lattice, (stepNorm (x-y) : ℝ) ≤ (g.L + 1 : ℝ) *
      (stepNorm (g.liftIndex x - g.liftIndex y) + 2)) ∧
    ∀ x : g.X, (g.L : ℝ) * ((cutDistance (g.index x) : ℝ) - 1) ≤ cutDistance x) ∧
  ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ g : Grid, g.Legal →
    ∀ Y : g.Y,
      (∑ x ∈ g.block Y, Real.exp (-α * cutDistance x)) ≤
        C * g.L * Real.exp (-α * cutDistance Y) ∧
      (∑ x ∈ g.block Y, Real.exp (-α * cutDistance x / g.L)) ≤
        C * (g.L : ℝ)^2 * Real.exp (-α * cutDistance Y) ∧
      (∑ x ∈ g.block Y, (Real.sqrt (1 + cutDistance x : ℝ))⁻¹) ≤
        C * (g.L : ℝ) ^ (3 / 2 : ℝ) * (Real.sqrt (1 + cutDistance Y : ℝ))⁻¹

/-- Row contraction on zero sums and ordinary row sums, in counting norms
with exponential distance weights. C,s depend only on the prediction bounds.
P2:L3230–3236, L3242. The L₀ bound permits absorption of the fine path factor. -/
def CutPredictionRows.Stmt : Prop :=
  ∀ a B : ℝ, 0 < a → 0 < B →
    ∃ s C : ℝ, 0 < s ∧ s < a ∧ 0 < C ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ g : Grid, g.Legal → L₀ ≤ g.L →
    ∀ φ G, PlanePredictionBound g φ G a B →
      (∀ x, HasSum (g.liftP φ G x) 1) →
      (∀ x, Summable (fun Y => Real.exp (s * stepNorm (g.liftIndex x - Y)) *
        |g.liftP φ G x Y|) ∧
      (∑' Y, Real.exp (s * stepNorm (g.liftIndex x - Y)) *
        |g.liftP φ G x Y|) ≤ C) ∧
      ∀ z (f : Lattice → ℝ),
        HasSum f 0 → Summable (fun y => |f y| * Real.exp (s * stepNorm (y-z))) →
        (∀ Y, Summable (fun y => f y * g.liftP φ G y Y)) ∧
        (Summable (fun Y => Real.exp (s * stepNorm (g.liftIndex z-Y)) *
          |∑' y, f y * g.liftP φ G y Y|)) ∧
        (∑' Y, Real.exp (s * stepNorm (g.liftIndex z-Y)) *
          |∑' y, f y * g.liftP φ G y Y|) ≤
          C / g.L * ∑' y, |f y| * Real.exp (s * stepNorm (y-z))

end SigmaModel
