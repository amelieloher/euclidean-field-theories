module

public import KPZ.Statements.Sec10.Defs.Covariance
public import KPZ.Statements.Sec05.Basic

/-!
# Paper 1, Appendix A: decay of the covariance and the Feynman–Kac formula

Lemmas A.1 and A.2 of paper 1 (`paper-weak/sections/08-decay.tex`). Lemma A.1 is the original paper's
Lemma 8.12 (`KPZ.BoundedCovarianceDecay.Stmt`) in the weak range, which lies inside the window
`𝔉(1)`. Lemma A.2 is the Feynman–Kac formula that defines the flow in the Lean (`KPZ.flow`,
`docs/differences-weak-strong.md`, no. 17); it is stated here as an identity in `[0, ∞]`.

The weak range "`u ≤ u⋆`" is encoded as `KPZ.WeakCoupling η u⋆ d v` with
`u = referenceCoupling η d v`, the disk-problem value; paper 1's `u_R` of (e.u) is the same number
in the weak range, and the printed hypothesis implies `KPZ.WeakCoupling` once `u⋆ ≤ v₁`
(`KPZ.Weak.weakCoupling_of_runningCoupling`, the bridge Theorems A and B of paper 1 use).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Lemma A.1 of paper 1** (`l.decay`, `paper-weak/sections/08-decay.tex:5-11`), "Decay of the
covariance".

"There is `u⋆ > 0`, depending only on `ρ`, and for every `p < ∞` there is `C`, depending only on
`p` and `ρ`, such that for `u ≤ u⋆`, `0 ≤ t ≤ 1` and `y ∈ 𝕋_L`
`|E[Cov[F_1(H_t, 0), F_1(H_t, y) | H_0]]| ≤ C (1 + |y|)^{-p}`, where `|y|` is the distance from `y`
to the origin in `𝕋_L`."

Lean form: units `R = 1` (`08-decay.tex:3`: `ε ≤ 1 ≤ L`, `u = u_1`), so `0 < d ≤ 1`, `1 ≤ l < ⊤`;
"`u ≤ u⋆`" is `KPZ.WeakCoupling η u⋆ d v`; `H_0` has a stationary law `μ`; the averaged
conditional covariance is `KPZ.stationaryMeanCovariance η d v μ P ξ t 1 0 y`; a point of `𝕋_L` is
any lift `y : Plane`, and `|y|` is `KPZ.torusNorm l y`. Every real `p` is allowed. -/
def DecayOfCovariance.Stmt : Prop :=
  ∀ η : Mollifier, ∃ uStar : ℝ, 0 < uStar ∧ ∀ p : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℝ≥0∞), 1 ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ d v : ℝ, WeakCoupling η uStar d v →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Plane,
      |stationaryMeanCovariance η d v μ P ξ t 1 0 y| ≤ C * (1 + torusNorm l y) ^ (-p)

/-- **Lemma A.2 of paper 1** (`l.de.FK`, `paper-weak/sections/08-decay.tex:61-66`), "Feynman–Kac
formula".

"Let `s < t`, and let `H` solve (e.KPZ) on `[s, t]` from a continuous height `H_s` that is
independent of the noise after time `s`. Then almost surely, for almost every `y ∈ ℝ²`,
`e^{H_t(y)} = ∫_{ℝ²} p_{t-s}(y - a) E^{a,y}_{s,t}[𝒲_{[s,t]}(X)] e^{H_s(a)} da`."

Lean form: the solution from the height `h` at time `s` is `KPZ.flow η d v ξ s t h`, which the
Lean defines by this formula, regularised to a continuous function (`KPZ.evolve`, `KPZ.toHeight`);
the integrand `p_{t-s}(y - a) E^{a,y}_{s,t}[𝒲_{[s,t]}(X)]` is
`KPZ.transitionKernel η d v ξ (Set.Icc s t) s t a y` (`KPZ/Defs/Products.lean`). The statement is
made for every `y` almost surely, and almost surely simultaneously for all periodic continuous
heights `h`; so it applies to a random `H_s(ω)` whatever its dependence on the noise. The identity is
in `[0, ∞]`, so it includes that the integral is positive and finite. Parameters: any `0 < d`,
`0 ≤ v`, `d ≤ l < ∞` and any regular white noise (paper 1: units `R = 1`, `u ≤ u⋆`). -/
def FeynmanKac.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s < t → ∀ y : Plane, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      ENNReal.ofReal (Real.exp (flow η d v ξ s t h ω y)) =
        ∫⁻ a, transitionKernel η d v ξ (Set.Icc s t) s t a y ω * ENNReal.ofReal (Real.exp (h a))

end KPZ.Weak
