module

public import SigmaModel.Statements.Main

/-!
# l.point.heat, l.point.early and e.point.law (L7665–L7804)

The time scale, running diffusion length, and pointwise bound use the fixed spin correlation
and the increasing branch of the remaining stiffness from the main statements.
-/

@[expose] public section

namespace SigmaModel

noncomputable section

/-- The diffusion time at length `r`. -/
def pointTime (β r : ℝ) : ℝ := r ^ 2 / β

/-- Brownian length with the microscopic cutoff at one, L7744. -/
def pointLength (β t : ℝ) : ℝ := max 1 (Real.sqrt (β * t))

/-- The gradient size of L7745 at the running remaining stiffness `B`. -/
def pointGradientScale (n l : ℕ) (β r B : ℝ) : ℝ :=
  (B / β) ^ ((harmonicExponent n l - 1) / 2) / r

/-- The relative pointwise estimate, with its explicit constant. -/
def PointRelativeLaw {R n : ℕ} (μ : MeasureTheory.Measure (Config (Site R R) n))
    [MeasureTheory.IsFiniteMeasure μ] (l : ℕ) (β C B₀ : ℝ) : Prop :=
  ∀ (x y : Site R R) (t : ℝ), 0 ≤ t → ∀ B,
    IsRemaining n β (max 1 (max (siteDist x y : ℝ) √(β * t))) B → B₀ ≤ B →
      |corrHarmonic μ l t x y - (B / β) ^ harmonicExponent n l| ≤
        C / B * (B / β) ^ harmonicExponent n l

end

end SigmaModel
