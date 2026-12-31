module

public import SigmaModel.Statements.Main
public import SigmaModel.Statements.Point.Heat

/-! # l.point.heat and l.point.early in all the laws of t.slow (L7665–L7737)
The printed lemmas speak of the laws of Theorem t.slow (L444–L447): the tori with `R ≥ a r_β` and the
periodic plane limit, both covered by `IsModelLaw`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel

/-- l.point.early, L7730–L7737, in every law of t.slow, including the periodic plane limit. It also says
that the correlation is differentiable at positive times. `PointEarly.Stmt` is the case of the tori. -/
def PointEarlyModel.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ c C B₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β r B : ℝ), IsRemaining n β r B → B₀ ≤ B →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → ∀ (x y : Site R R), r ≤ (siteDist x y : ℝ) →
      let F := fun t => corrHarmonic μ l t x y
      let T := pointTime β r
      let bound := C / B * (B / β) ^ harmonicExponent n l * Real.exp (-c * siteDist x y / r)
      (∀ t, 0 < t → DifferentiableAt ℝ F t) ∧
      IntervalIntegrable (fun t => |deriv F t|) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, |deriv F t|) ≤ bound ∧ ∀ t ∈ Set.Icc 0 T, |F t - F T| ≤ bound

/-- The second line of l.point.heat, L7668–L7672, in every law of t.slow. `PointHeatGradient.Stmt` is the
case of the tori. The first line of the lemma on all these laws is part 1 of `TheoremF.Stmt` at
`t = pointTime β r`. -/
def PointHeatGradientModel.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β r B : ℝ), IsRemaining n β r B → B₀ ≤ B →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → ∀ (x : Site R R),
      let t := pointTime β r
      ∃ d : (Fin l → Fin n) → FormL2 μ,
        (∀ i, WithLp.toLp 2 (heat μ t (harmonicL2 μ l x i), d i) ∈ gradGraph μ) ∧
        t * (∑ i, ‖d i‖ ^ 2) ≤ C / B * (B / β) ^ harmonicExponent n l

end SigmaModel
