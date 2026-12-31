module

public import SigmaModel.Defs.Pred.Matrix

/-!
# l.clk.pred for the clock: constants before the width h
P2:L2345–2350, L2363–2379, L2400–2408.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

/-- l.clk.pred with the constants c, B, a chosen before the width h of the symbols, as in the
paper ("constants fixed before the strip parameters", P2:L2400–2404). `CutGridPrediction` alone
gives constants depending on h, and the clock needs h below half the output rates, which depend
on c, B, a (P2:L2346, L2983). Proof: apply `CutGridPrediction` with the width F.rate/8 to the
free kernel κ₀ and the same discrepancy, K₀ = fold κ₀ + (K - fold κ). At fixed h and L the
remaining change K - K₀ = fold (κ - κ₀) has zero sums and entries at most
C(h) C_L/b exp(-h d), so the resolvent identity gives all bounds at rate a/L ≤ h/2 for b ≥ b₀;
the threshold b₀ may depend on everything before it. -/
def UniformPrediction.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ F : FormClass, ∃ c B a : ℝ, 0 < c ∧ 0 < B ∧ 0 < a ∧
  ∀ h : ℝ, 0 < h → h ≤ F.rate / 8 →
  ∀ cK csp α A E ε : ℝ, 0 < csp → 8 * csp < cK → cK < h / 4 → 0 < α → α < cK / 8 →
    0 < A → 0 < E → 0 < ε →
  ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ C_L : ℝ, 0 < C_L → ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ b ≥ b₀, ∀ g : Grid, g.Legal → g.L = L →
  ∀ (κ κ₀ : Lattice → ℝ) (K : Matrix g.X g.X ℝ), ReferenceBound F h C_L b κ κ₀ →
    K.transpose = K → (∀ x, ∑ y, K x y = 0) →
    StripBound L α A E cK K (planeFold g.fine (convKer κ)) →
    IsQuadratic c B csp K ∧
    IsQuadratic c B csp (planeFold g.fine (convKer κ)) ∧
    SparseDefect ε csp K (planeFold g.fine (convKer κ)) ∧
    (g.A φ K).transpose = g.A φ K ∧
    (∀ f, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic (g.A φ K) f) ∧
    (∀ x, ∑ y, |g.A φ K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) ∧
    g.A φ K * g.P φ K = (g.Q φ).transpose ∧
    g.PredictionBound φ K a B ∧ (∀ x, ∑ Y, g.P φ K x Y = 1) ∧
    ∀ x y, |g.C φ K x y| ≤ B * (g.L : ℝ)^2 * Real.exp (-a * siteDist x y / g.L)

end SigmaModel
