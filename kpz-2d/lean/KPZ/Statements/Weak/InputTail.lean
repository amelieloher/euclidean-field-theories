module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Window

/-!
# Paper 1, Lemma A.7, second bound: the tail of `m_s`, on tori of side at least one

The first bound of Lemma A.7 (`l.input`) is part of `KPZ.Weak.SmoothedHeightGrowth.Stmt`
(`KPZ/Statements/Weak/SmallTorus.lean`). This file states the second bound.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Lemma A.7 of paper 1, second bound** (`l.input`, `paper-weak/sections/08-decay.tex:361-366`),
"Growth of the smoothed height", on every torus of side `L ≥ 1`.

"Let `u⋆` be as in Lemma A.4, `u ≤ u⋆` and `p ≥ 1`. Then, with `C` depending only on `p` and `ρ`,
`‖sup_{|x|≤r} |G(x)|‖_p ≤ C r^{3/4}` (`r ≥ 1`), `E[∫_{|a|≥D} m_s(a) da] ≤ C D^{-p}`
(`1 ≤ s ≤ 2`, `D ≥ 1`)."
Here `H₀` has the law `μ` and `m_s(a) = p_s(a) e^{H₀(a) - F_s(H₀,0)}` is the density (e.m) on `ℝ²`
(`01-introduction.tex:100-102`, `08-decay.tex:352`).

Lean form. As in `KPZ.Weak.SmoothedHeightGrowth.Stmt` (the first bound), the hypothesis `u ≤ u⋆`
with constants depending on `ρ` is the window `(d, v) ∈ 𝔉(C₀)` (`Window C₀ d v`, `C₀ ≥ 1`), with
`d ≤ L` and `1 ≤ L < ∞`; `μ` is the stationary law (`IsStationaryLaw`), and `C` depends on `η`,
`C₀` and `p` only. The measure with density `m_s` is `maximiser s h 0` (the planar lift of the
maximiser), and `E` is the integral over `h ~ μ`; since the integrand depends only on the law of
`H₀`, no probability space, noise or independence appears. The integral is the lower Lebesgue
integral in `ℝ≥0∞`, so no measurability is presupposed. Quantifiers and constants as printed:
`p ≥ 1`, `1 ≤ s ≤ 2`, `D ≥ 1`, the set `|a| ≥ D`. -/
def InputTail.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ p : ℝ), 1 ≤ C₀ → 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (l : ℝ≥0∞), 1 ≤ l → l < ⊤ →
  ∀ (d v : ℝ), Window C₀ d v → ENNReal.ofReal d ≤ l →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ s : ℝ, 1 ≤ s → s ≤ 2 → ∀ D : ℝ, 1 ≤ D →
    ∫⁻ h, maximiser s h 0 {a | D ≤ ‖a‖} ∂μ ≤ ENNReal.ofReal (C * D ^ (-p))

end KPZ.Weak
