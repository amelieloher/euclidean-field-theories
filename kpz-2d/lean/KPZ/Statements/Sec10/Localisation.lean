module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-! # Localisation of a path sampled from the stationary height -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Proposition 10.5 (Localisation).

"There is K such that the following holds for t ≥ 0, b ≥ 1, y ∈ ℝ², M ≥ 1 and 1 ≤ p < ∞.
If l ≥ K𝔯((t+b)∨2), then the path Y sampled from the derivative of F_b(H_t,y) satisfies
P_*[sup_{0≤s≤t+b}|Y_s−y| > M𝔯((t+b)∨2)] ≤ C(p)M^(−p)."

The event says that some time exceeds the radius. The sampled law uses the reference
endpoint law m^y_{t+b}(H₀) ⊗ δ_y and is a probability, also for t = 0. Use the Section 9
two-sided window and the planar radius at the same d,v, with l ≥ 8 finite.
The conclusion includes the displayed corollary (10.13) of Section 10.4,
for every real j ≥ 1. Its inner moment is a nonnegative integral, so no moment can
vanish by an integrability convention. Both bounds share K. -/
def StationaryPathLocalisation.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ K : ℝ, 1 ≤ K ∧
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ j : ℝ, 1 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (d v : ℝ), TwoSidedWindow Cw d v →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ H₀ : Ωl → Height, Measurable H₀ → Pl.map H₀ = μ →
  Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξl (Set.Ici 0 ×ˢ Set.univ)) Pl →
    (∀ (t b : ℝ), 0 ≤ t → 1 ≤ b → K * growthRadius η d v P ξ (max (t + b) 2) ≤ l.toReal →
      ∀ y : Plane, ∃ ν : Kernel Ωl (Plane × Plane), IsMarkovKernel ν ∧
        (∀ᵐ ω ∂Pl, ν ω = (maximiser (t + b) (H₀ ω) y).prod (Measure.dirac y)) ∧
        let Pstar := sampledLaw η d v Pl ξl (Set.Icc 0 t) 0 (t + b) ν
        IsProbabilityMeasure Pstar ∧
        ∀ M : ℝ, 1 ≤ M → Pstar {q | ∃ s ∈ Set.Icc 0 (t + b),
          M * growthRadius η d v P ξ (max (t + b) 2) < ‖q.2 s - y‖} ≤
            ENNReal.ofReal (C * M ^ (-p))) ∧
    ∀ b : ℝ, 1 ≤ b → K * growthRadius η d v P ξ (max b 2) ≤ l.toReal →
      let Z := fun ω => (∫⁻ x, ENNReal.ofReal (‖x‖ ^ j) ∂maximiser b (H₀ ω) 0) ^ j⁻¹
      MemLp Z (ENNReal.ofReal p) Pl ∧
        eLpNorm Z (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (Cj * growthRadius η d v P ξ (max b 2))

end KPZ
