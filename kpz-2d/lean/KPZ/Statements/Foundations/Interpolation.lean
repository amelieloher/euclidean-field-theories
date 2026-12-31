module

public import KPZ.Defs.PathFunctionals

/-!
# The interpolation identity for masses of path laws

The identity below replaces the stochastic calculus of the proof of Lemma 5.2 (Itô's formula for
the density `a_t`, stochastic Fubini, `dZ_t = Z_t d𝓜_t`), of the proof of Lemma 5.8 (the
supermartingale and the martingale) and of Steps 1 to 4 of the proof of Proposition 5.15: every
use there is an identity or inequality between expectations at fixed times, and all of them are
instances of the identity below with the path representation of `FlowMass` (corollaries
`ValueDrift`, `ValueDriftCentres`, `Statements/Foundations/Value.lean`).

Formally, by Itô's formula, with `d𝒲_t(X) = 𝒲_t(X) dW_t(X_t)`,
`d⟨M_a, M_b⟩ = pairAt μ_a μ_b dt` and `d⟨M_a, A(G)⟩ = crossAt Λ μ_a G dt`, the process
`E_t Φ(M_t) A_t(F_t)` has drift `E_t D_t`. The identity is proved without stochastic integrals:
cut `[0, T]` into steps; on a step `(t, t+τ]` the new weights factor off the past by `Moments` and
`NoiseIndependence` (for each fixed tuple of paths, then Fubini); expand `Φ` to second order; the
remainder is `O(τ^{3/2})` by lognormal moments. Measurability and adaptedness are `JointTime` and
`AdaptedPathFunctionals`, the moments are `PathFunctionalMoments` (`Adapted.lean`).

Nothing here uses the equation, a regular noise, the regularity of the paths or of the tests, or
continuity in time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Interpolation in the active set.** Let `μ_1, …, μ_k` be probability laws on paths, `Λ` a
finite measure on `n`-tuples of paths, `T ≥ 0`, and `F, B` measurable functions of `(t, X)`,
bounded for `t ∈ [0, T]`, with `F_t = F_T + ∫_t^T B_r dr` on `[0, T]`. Let `Φ` be `C³` on `(0,
∞)^k` with derivatives of order `≤ 3` of polynomial growth in `m_a` and `1/m_a`, and `θ ∈ ℝ^k`.
With `M_a(t) = massAt t μ_a`, `A_t = testAt t Λ`, `E_t = killing μ θ t`: `E[E_T Φ(M_T) A_T(F_T)] =
Φ(1) ∫ F_0 dΛ + ∫_0^T E[E_t D_t] dt`, where `D_t = Φ(M_t) A_t(-B_t + ∑_{i<j} c_t(X_i, X_j) F_t) +
∑_a ∂_aΦ(M_t) crossAt Λ μ_a F_t` `  + ½ ∑_{a,b} ∂²_{ab}Φ(M_t) pairAt μ_a μ_b · A_t(F_t) - ∑_a θ_a
pairAt μ_a μ_a / M_a(t)² · Φ(M_t) A_t(F_t)`, `c_t(X, X') = w^l(X_t - X'_t)`; both expectations are
integrable.

Not a statement of the paper: it is the one calculus tool from which (5.4), Lemma 5.2 in
expectation, the two bounds of Lemma 5.8 and Corollary 5.11 at fixed times follow.
Hypotheses: a white noise (no regularity: the laws `μ_a`, `Λ` are deterministic);
`0 < d ≤ l` (`w^l(0) = w(0)`, so that `E[𝒲] = 1`), `0 ≤ v`; any `l`, the plane included. -/
def Interpolation.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
  ∀ (k n : ℕ) (μ : Fin k → Measure Path), (∀ a, IsProbabilityMeasure (μ a)) →
  ∀ (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] (T : ℝ), 0 ≤ T →
  ∀ F B : ℝ → (Fin n → Path) → ℝ, Measurable (Function.uncurry F) →
    Measurable (Function.uncurry B) → (∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ X, |F t X| ≤ C ∧ |B t X| ≤ C) →
    (∀ t ∈ Set.Icc 0 T, ∀ X, F t X = F T X + ∫ r in t..T, B r X) →
  ∀ Φ : (Fin k → ℝ) → ℝ, ContDiffOn ℝ 3 Φ {m | ∀ a, 0 < m a} →
    (∃ (C : ℝ) (N : ℕ), ∀ j ≤ 3, ∀ m : Fin k → ℝ, (∀ a, 0 < m a) →
      ‖iteratedFDeriv ℝ j Φ m‖ ≤ C * (1 + ∑ a, (m a + (m a)⁻¹)) ^ N) →
  ∀ θ : Fin k → ℝ,
    let M := fun t ω a => massAt η d v ξ t (μ a) ω
    let E := fun t ω => killing η d v ξ μ θ t ω
    let Dr := fun t ω =>
      Φ (M t ω) * testAt η d v ξ t Λ (fun X => -B t X +
          (∑ i, ∑ j ∈ Finset.Ioi i, torusPotential η d v l (X i t - X j t)) * F t X) ω
      + ∑ a, fderiv ℝ Φ (M t ω) (Pi.single a 1) * crossAt η d v ξ t Λ (μ a) (F t) ω
      + (∑ a, ∑ b, iteratedFDeriv ℝ 2 Φ (M t ω) ![Pi.single a 1, Pi.single b 1] *
          pairAt η d v ξ t (μ a) (μ b) ω) / 2 * testAt η d v ξ t Λ (F t) ω
      - (∑ a, θ a * pairAt η d v ξ t (μ a) (μ a) ω / M t ω a ^ 2) *
          (Φ (M t ω) * testAt η d v ξ t Λ (F t) ω)
    Integrable (fun ω => E T ω * Φ (M T ω) * testAt η d v ξ T Λ (F T) ω) P ∧
    Integrable (fun p : ℝ × Ω => E p.1 p.2 * Dr p.1 p.2)
      ((volume.restrict (Set.Icc 0 T)).prod P) ∧
    ∫ ω, E T ω * Φ (M T ω) * testAt η d v ξ T Λ (F T) ω ∂P =
      Φ 1 * ∫ X, F 0 X ∂Λ + ∫ t in (0 : ℝ)..T, ∫ ω, E t ω * Dr t ω ∂P

end KPZ.Foundations
