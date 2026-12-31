module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import SigmaModel.Defs.Observations

/-!
# b.flat-cutoff

u.s45.selector uses the exact selector and its complement (L765–775).
x.s45.marks and the chart cutoffs use rescaled smooth profiles (L1226, L1317, L1435,
L1577). p.obs.scalar/pred and l.count.incline need absolute sums of sampled bump differences
(L763, L853, L6654, L6683). For the inclined grid use the bump composed with O*.
x.s1011.chart, p.lift.one/construct, l.pin.local/bounds and e.pin.transport use
rescaled cutoffs (L3875, L4020, L4519, L4608–4610).
-/

@[expose] public section

namespace SigmaModel.Bg

noncomputable section

/-- The selector and its complement satisfy the relative derivative bound of L775
on their positive sets, including on the constant-one sides. C and p depend only
on j, with the two numeric thresholds fixed in the formula. -/
def SelectorFlatDeriv.Stmt : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) selector ∧
  (∀ s, 0 ≤ selector s ∧ selector s ≤ 1) ∧
  (∀ s ≤ 1 / 2, selector s = 0) ∧
  (∀ s ≥ 3 / 4, selector s = 1) ∧
  ∀ j : ℕ, ∃ (C : ℝ) (p : ℕ), 0 < C ∧
    ∀ (w : ℝ → ℝ), (w = selector ∨ w = fun s => 1 - selector s) →
    ∀ s, 0 < w s → |iteratedDeriv j w s| ≤ C * w s * (1 + |Real.log (w s)|) ^ p

/-- The quantitative flatness of exp(-1/x), the ingredient of L765–775.
C depends only on j. -/
def FlatExpDeriv.Stmt : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
    |iteratedDeriv j expNegInvGlue s| ≤
      C * expNegInvGlue s * (1 + |Real.log (expNegInvGlue s)|) ^ (2 * j)

/-- A descending cutoff on the interval with endpoints a < b. For squared-length
profiles the caller supplies the squared endpoints. -/
def descendingCutoff (a b : ℝ) (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - a) / (b - a))

/-- One bounded profile for each interval, with no endpoint dependence in C.
C depends only on j. Positivity, the plateaus and smoothness reduce to
`Real.smoothTransition`; the derivative bound uses the fixed transition on [0,1]. -/
def RescaledCutoff.Stmt : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b →
    let f := descendingCutoff a b
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧
      (∀ s ≤ a, f s = 1) ∧ (∀ s ≥ b, f s = 0) ∧
      (∀ s, |iteratedDeriv j f s| ≤ C / (b - a) ^ j)

/-- Repeated forward difference in direction h, on any additive parameter space. -/
def forwardDiff {V : Type*} [Add V] (h : V) : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | j + 1, f => fun x => forwardDiff h j f (x + h) - forwardDiff h j f x

/-- In L853, x is a fine lattice site and θ is the block center. Scaling by L⁻²
accounts for the two-dimensional bump normalization. A uniformly bounded inverse
normalization factor from L763 can then be multiplied back. The support radius R and
derivative bound M come from the fixed bump. C depends only on j and R and is
uniform in L, the center, and the coordinate direction. -/
def SampledBumpDifferences.Stmt : Prop :=
  ∀ (j : ℕ) (R : ℝ), 0 ≤ R → ∃ C : ℝ, 0 < C ∧
    ∀ (f : (Fin 2 → ℝ) → ℝ) (M L : ℝ) (θ : Fin 2 → ℝ) (i : Fin 2),
    0 ≤ M → 1 ≤ L → ContDiff ℝ j f →
    Function.support f ⊆ Metric.closedBall 0 R →
    (∀ v, ‖iteratedFDeriv ℝ j f v‖ ≤ M) →
    let h : Fin 2 → ℤ := fun k => if k = i then 1 else 0
    let a : (Fin 2 → ℤ) → ℝ := fun x => L⁻¹ ^ 2 * f (L⁻¹ • (fun k => (x k : ℝ) - θ k))
    let d := fun x => |forwardDiff h j a x|
    Summable d ∧ (∑' x, d x) ≤ C * M / L ^ j

end

end SigmaModel.Bg
