module

public import KPZ.Defs.Observation.Weak
public import KPZ.Defs.WeakExpansion
public import KPZ.Statements.Sec05.Basic

/-!
# Paper 1, Section 6: the measurements, second order, summation over the scales

Propositions 6.14, 6.16 and 6.17 of paper 1 (`paper-weak/sections/06-expansion.tex`).

Encoding, as in the combined paper and its Lean (Section 6 there): the statements are made "by scaling,
R = 1" (proofs of Propositions 6.14 and 6.16, `06-expansion.tex:617`, `:676`), so a radius R is
represented by the cutoff d = ε/R and the side l = L/R, and the measurements at radius R are those
of every stationary law μ with parameters (d, v, l) (`KPZ.IsStationaryLaw`), for every regular
white noise ξ on the torus of side l. The hypothesis "v > 0 and 0 < ε ≤ R ≤ L with
0 < u_R ≤ u⋆" is `KPZ.WeakCoupling η u⋆ d v` together with `1 ≤ l < ⊤`; here u_R is
`referenceCoupling η d v`, the disk-problem value, which is the u_R of (e.u) by Proposition 5.4
(`KPZ.DiskProblem.Stmt`). `KPZ.WeakCoupling` is implied by the printed hypothesis once
u⋆ ≤ v₁ of Proposition 5.4 (`KPZ.Weak.weakCoupling_of_runningCoupling`), so the statements below
imply the printed ones; Theorem A (`KPZ.Weak.TheoremA.Stmt`) is stated with the printed
hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak

/-- Proposition 6.14 of paper 1 (`p.measurements`, `paper-weak/sections/06-expansion.tex:612-614`),
"Expansion of the measurements": for every integer k ≥ 0 there are u⋆, θ > 0 and C, depending only
on k and ρ, such that each of N_R, V_R/u_R and Q_R/u_R has an expansion of order k with constant C
and rate θ, with coefficient of order zero equal to one.

Lean form. Expansions (Definition 6.2, `06-expansion.tex:59-67`) are `KPZ.ExpansionCoefficients`
and `KPZ.ExpansionError`, as in Proposition 6.11 of the original paper (`KPZ.ScalarMeasurementsExpansion.Stmt`);
the coefficients `A i d l` (i = 0, 1, 2 for N, V/u, Q/u) depend on d = ε/R and l = L/R only, their
limits `B i`. V and Q are the single-time measurements of paper 1 (`KPZ.Weak.pointVariance`,
`KPZ.Weak.measuredNoise`). Added conclusions (not in print): the two smoothed heights at time 1
have second moments for almost every initial height, and the two conditional variances are
integrable in the initial height, so that V and Q are not Lean's junk value 0.

Hypothesis: "0 < u_R ≤ u⋆" is `KPZ.WeakCoupling η u⋆ d v` with u = `referenceCoupling η d v`,
the disk-problem value; the printed hypothesis implies it, with the same u, once u⋆ ≤ v₁
(`KPZ.Weak.weakCoupling_of_runningCoupling`), so this form implies the printed one. -/
def MeasurementsExpansion.Stmt : Prop :=
  ∀ (η : Mollifier) (k : ℕ), ∃ uStar θ C : ℝ, 0 < uStar ∧ 0 < θ ∧ 0 < C ∧
    ∃ (A : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ) (B : Fin 3 → ℕ → ℝ),
      (∀ i, B i 0 = 1 ∧ ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        A i d l 0 = 1 ∧ ExpansionCoefficients (fun x => ‖x‖ₑ) k C θ d l.toReal
          (A i d l) (B i)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η uStar d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        let u := referenceCoupling η d v
        let Φ := fun h : Height => smoothedHeight 1 h 0
        let Ψ := fun h : Height => cellMean l (smoothedHeight 1 h)
        (∀ᵐ h ∂μ, MemLp (fun ω => Φ (flow η d v ξ 0 1 h ω)) 2 P ∧
          MemLp (fun ω => Ψ (flow η d v ξ 0 1 h ω)) 2 P) ∧
        Integrable (condVariance η d v P ξ 1 Φ) μ ∧
        Integrable (condVariance η d v P ξ 1 Ψ) μ ∧
        ∀ i : Fin 3, ExpansionError (fun x : ℝ => ‖x‖ₑ) k C u
          (![spread μ, pointVariance η d v μ P ξ / u, measuredNoise η d v μ P ξ / u] i)
          (A i d l)

/-- Proposition 6.16 of paper 1 (`p.weak`, `paper-weak/sections/06-expansion.tex:667-673`),
"Second order": there are u⋆, θ > 0, C < ∞ and 𝔠₀, 𝔠₁ ∈ ℝ, depending only on ρ, such that for
v > 0 and 0 < ε ≤ R ≤ L with 0 < u_R ≤ u⋆, |N_R − 1| ≤ C u_R, |V_R − u_R| + |Q_R − u_R| ≤ C u_R²,
and (e.second.order) (`01-introduction.tex:264-266`) holds with constant C:
|1/g_R − 1/u_R − 𝔠₀ − 𝔠₁ u_R| ≤ C (u_R² + (ε/R)^θ + (R/L)^θ).

Lean form: in units of R (see the module docstring), (R/L)^θ = l^(-θ), (ε/R)^θ = d^θ;
g_R = Q_R/N_R³ is `KPZ.Weak.measuredCoupling`. Added conclusion: g_R > 0. Hypothesis: "0 < u_R ≤
u⋆" is `KPZ.WeakCoupling η u⋆ d v` with u = `referenceCoupling η d v`; the printed hypothesis
implies it, with the same u, once u⋆ ≤ v₁ (`KPZ.Weak.weakCoupling_of_runningCoupling`). -/
def SecondOrder.Stmt : Prop :=
  ∀ η : Mollifier, ∃ uStar θ C c₀ c₁ : ℝ, 0 < uStar ∧ 0 < θ ∧ 0 ≤ C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η uStar d v →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      let u := referenceCoupling η d v
      let g := measuredCoupling η d v μ P ξ
      0 < g ∧ |spread μ - 1| ≤ C * u ∧
      |pointVariance η d v μ P ξ - u| + |measuredNoise η d v μ P ξ - u| ≤ C * u ^ 2 ∧
      |g⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤ C * (u ^ 2 + d ^ θ + l.toReal ^ (-θ))

/-- Proposition 6.17 of paper 1 (`p.step`, `paper-weak/sections/06-expansion.tex:683-692`),
"Summation over the scales": let θ > 0, C₀ ≥ 0 and 𝔠₀, 𝔠₁ ∈ ℝ. There are u⋆ > 0 and C, depending
only on these numbers and ρ, with the following property. Let 0 < ε ≤ L, v > 0, R_k = 2^k ε and
u_k = u_{R_k}, and let 0 ≤ i < j with 0 < u_j ≤ u⋆ and R_j ≤ L. If the numbers g_i, …, g_j > 0
satisfy |1/g_k − 1/u_k − 𝔠₀ − 𝔠₁ u_k| ≤ C₀ (u_k² + 2^(−kθ) + (R_k/L)^θ) for i ≤ k ≤ j, then
∑_{k=i}^{j−1} |1/g_{k+1} − 1/g_k + log 2/(2π)| ≤ C (g_j + 2^(−iθ) + (R_j/L)^θ).

Lean form: u_k is the formula (e.u), `KPZ.Weak.runningCoupling η v ε (ε * 2 ^ k)`; the statement
is algebraic and holds for every mollifier η (the constants do not depend on η). -/
def SummationOverScales.Stmt : Prop :=
  ∀ θ C₀ c₀ c₁ : ℝ, 0 < θ → 0 ≤ C₀ →
    ∃ uStar C : ℝ, 0 < uStar ∧ 0 ≤ C ∧
      ∀ (η : Mollifier) (ε L v : ℝ), 0 < ε → ε ≤ L → 0 < v →
      ∀ g : ℕ → ℝ, ∀ i j : ℕ, i < j →
        let R := fun k : ℕ => ε * 2 ^ k
        let u := fun k : ℕ => runningCoupling η v ε (R k)
        0 < u j → u j ≤ uStar → R j ≤ L →
        (∀ k ∈ Finset.Icc i j, 0 < g k ∧
          |(g k)⁻¹ - (u k)⁻¹ - c₀ - c₁ * u k| ≤
            C₀ * (u k ^ 2 + (2 : ℝ) ^ (-(k : ℝ) * θ) + (R k / L) ^ θ)) →
        (∑ k ∈ Finset.Ico i j, |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)|) ≤
          C * (g j + (2 : ℝ) ^ (-(i : ℝ) * θ) + (R j / L) ^ θ)

end KPZ.Weak
