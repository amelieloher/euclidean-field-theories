module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-! # The spatial growth and time increments of the smoothed stationary height -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Proposition 10.4 (The stationary height).

"There is K such that the following holds for 1 ≤ p < ∞. If t ≥ 2 and l ≥ K𝔯(t), then
‖supₓ |F₁(H₀,x)−F₁(H₀,0)|/(1+|x|/𝔯(t))^(9/10)‖ₚ ≤ C(p)A(t).
If t ≥ 0, b ≥ 1 and l ≥ K𝔯(t∨b∨2), then
‖F_b(H_t,0)−F₁(H₀,0)−γ̄t‖ₚ ≤ C(p)A(t∨b∨2)."

Use the Section 9 two-sided window, a finite torus with l ≥ 8, and a separate planar noise
for A, 𝔯 and γ̄. Translation invariance gives both estimates at every deterministic centre y,
with the spatial weight centred at y. H₀ is measurable with law μ and independent of the
future noise. The first supremum is in ℝ≥0∞; both estimates give `MemLp`. -/
def StationaryHeightBounds.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K : ℝ, 1 ≤ K ∧
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ H₀ : Ωl → Height, Measurable H₀ → Pl.map H₀ = μ →
  Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξl (Set.Ici 0 ×ˢ Set.univ)) Pl →
  ∀ y : Plane,
    (∀ t : ℝ, 2 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
      let X := fun ω => ⨆ x : Plane, ENNReal.ofReal
        (|smoothedHeight 1 (H₀ ω) x - smoothedHeight 1 (H₀ ω) y| /
          (1 + ‖x - y‖ / growthRadius η d v P ξ t) ^ (9 / 10 : ℝ))
      MemLp X (ENNReal.ofReal p) Pl ∧
        eLpNorm X (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (C * twoEndedGrowthSize η d v P ξ t)) ∧
    ∀ (t b : ℝ), 0 ≤ t → 1 ≤ b → K * growthRadius η d v P ξ (max t (max b 2)) ≤ l.toReal →
      let V := fun ω => smoothedHeight b (flow η d v ξl 0 t (H₀ ω) ω) y -
        smoothedHeight 1 (H₀ ω) y - velocity η d v P ξ * t
      MemLp V (ENNReal.ofReal p) Pl ∧
        eLpNorm V (ENNReal.ofReal p) Pl ≤
          ENNReal.ofReal (C * twoEndedGrowthSize η d v P ξ (max t (max b 2)))

end KPZ
