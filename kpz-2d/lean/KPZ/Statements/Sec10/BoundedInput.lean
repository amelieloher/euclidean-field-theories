module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Window

/-! # The stationary input and its sampled path over bounded times -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 8.11 (Bounded times).

"Let (d,v) ∈ 𝔉(C₀), 8 ≤ l < ∞, T₁ ≥ 1 and 0 < p < ∞, and let H₀ have law μ.
For r ≥ 1, ‖sup_{|x|≤r}|F₁(H₀,x)−F₁(H₀,0)|‖ₚ ≤ C(p)r^(3/4).
For 0 ≤ t ≤ T₁, 1 ≤ b ≤ T₁, y ∈ ℝ² and D ≥ 1, the path sampled from the derivative of
F_b(H_t,y) satisfies ‖F_b(H_t,y)−F₁(H₀,y)‖ₚ ≤ C(T₁,p),
P_*[sup_{0≤s≤t+b}|Y_s−y| > D] ≤ C(T₁,p)D^(−p)."

Keep d ≤ l (the standing assumption, also for the rescaled parameters of Lemma 8.12).
The spatial constant is chosen before T₁. The spatial supremum is in ℝ≥0∞, and the path
event says that some time exceeds D. The initial height is measurable and independent of
future noise. The endpoint kernel has initial marginal m^y_{t+b}(H₀), terminal point y,
and its sampled law is a probability, including when t = 0. -/
def BoundedStationaryInput.Stmt : Prop :=
  ∀ (η : Mollifier) (C₀ p : ℝ), 1 ≤ C₀ → 0 < p →
  ∃ C : ℝ, 0 < C ∧
  ∀ T₁ : ℝ, 1 ≤ T₁ → ∃ D₁ : ℝ, 0 < D₁ ∧
  ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (d v : ℝ), Window C₀ d v → ENNReal.ofReal d ≤ l →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
  ∀ H₀ : Ω → Height, Measurable H₀ → P.map H₀ = μ →
  Indep (MeasurableSpace.comap H₀ inferInstance) (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P →
    (∀ r : ℝ, 1 ≤ r →
      let X := fun ω => ⨆ x : {x : Plane // ‖x‖ ≤ r}, ENNReal.ofReal
        |smoothedHeight 1 (H₀ ω) x - smoothedHeight 1 (H₀ ω) 0|
      MemLp X (ENNReal.ofReal p) P ∧
        eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * r ^ (3 / 4 : ℝ))) ∧
    ∀ (t b : ℝ), t ∈ Set.Icc 0 T₁ → b ∈ Set.Icc 1 T₁ → ∀ y : Plane,
      let U := fun ω => smoothedHeight b (flow η d v ξ 0 t (H₀ ω) ω) y -
        smoothedHeight 1 (H₀ ω) y
      MemLp U (ENNReal.ofReal p) P ∧ eLpNorm U (ENNReal.ofReal p) P ≤ ENNReal.ofReal D₁ ∧
      ∃ ν : Kernel Ω (Plane × Plane), IsMarkovKernel ν ∧
        (∀ᵐ ω ∂P, ν ω = (maximiser (t + b) (H₀ ω) y).prod (Measure.dirac y)) ∧
        let Pstar := sampledLaw η d v P ξ (Set.Icc 0 t) 0 (t + b) ν
        IsProbabilityMeasure Pstar ∧
        ∀ D : ℝ, 1 ≤ D →
          Pstar {q | ∃ s ∈ Set.Icc 0 (t + b), D < ‖q.2 s - y‖} ≤
            ENNReal.ofReal (D₁ * D ^ (-p))

end KPZ
