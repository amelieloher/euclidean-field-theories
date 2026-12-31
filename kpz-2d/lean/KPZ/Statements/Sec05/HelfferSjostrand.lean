module

public import KPZ.Defs.HelfferSjostrand
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The Helffer–Sjöstrand equations (2.4), (2.5) and (2.6)

Section 2 and the last two assertions of Proposition 5.1. The initial height is a fixed periodic
height `h`: a conditional expectation given `H_0` is the expectation over the noise at `h = H_0`.

The equations (2.4) and (2.6) are stated against a smooth periodic test `a`, as they are proved in
Step 4 of the proof of Proposition 5.1: "We prove (2.4) against a smooth test `a` for smooth `h`".
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Laplacian

namespace KPZ

/-- **Proposition 5.1, the formula (2.5) for the conditional variance.**

"If `Φ` is a continuously differentiable function on `C(𝕋_l)` that is Lipschitz in the supremum
norm, then (2.5) holds for every `t > 0`":
`Var[Φ(H_t) | H_0] = E[∫_0^t |n_{t-s}(H_s)|²_w ds | H_0]`.

The conclusion includes that `Φ(H_t)` is square integrable, that the conditional expectations are
differentiable on `C(𝕋_l)`, and that `|n_{t-s}(H_s)|²_w` is integrable on `[0, t] × Ω`, so that
every term has its meaning. The parameters are `0 < d ≤ l < ∞` and `v ≥ 0`. -/
def FieldAtFixedParameters.partEnergy.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ Φ : Height → ℝ, ContDiff ℝ 1 (onTorus l Φ) → (∃ K, LipschitzWith K (onTorus l Φ)) →
  ∀ h : Height, IsPeriodic l h → ∀ t : ℝ, 0 < t →
    let en := fun (s : ℝ) (ω : Ω) =>
      dualEnergy η d v l (fieldDeriv η d v P ξ (t - s) Φ (flow η d v ξ 0 s h ω))
    MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
    (∀ r ∈ Set.Icc 0 t,
      Differentiable ℝ (onTorus l fun g => ∫ ω, Φ (flow η d v ξ 0 r g ω) ∂P)) ∧
    Integrable (fun q : ℝ × Ω => en q.1 q.2) ((volume.restrict (Set.Icc 0 t)).prod P) ∧
    condVariance η d v P ξ t Φ h = ∫ s in (0 : ℝ)..t, ∫ ω, en s ω ∂P

/-- **Proposition 5.1, the Helffer–Sjöstrand equation (2.4).**

"If `Φ` is a smooth function of finitely many Fourier coefficients of the field, with derivatives of
at most polynomial growth, then (2.4) holds at smooth heights":
`∂_t n = 𝔏n + ½Δ_y n - ∇_y·(n∇H)`.

Here `Φ(h) = φ(∫_{𝕋_l} h e_1, …, ∫_{𝕋_l} h e_m)` with smooth periodic `e_i`; sines and cosines give
the Fourier coefficients. For every smooth periodic height `h`, every smooth periodic test `a` and
every `t ≥ 0`, with `n_t(h)[a]` the value of `fieldDeriv` at `a`, the generator `𝔏(n_t(·)[a])(h)`
exists and
`∂_t n_t(h)[a] = 𝔏(n_t(·)[a])(h) + n_t(h)[½Δa + ∇h·∇a]`.
The time derivative is two-sided for `t > 0` and from the right at `t = 0`. That the conditional
expectation is differentiable in the initial height is part of the conclusion. -/
def FieldAtFixedParameters.partEquation.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ (m : ℕ) (e : Fin m → Plane → ℝ) (φ : (Fin m → ℝ) → ℝ),
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (e i) ∧ IsPeriodic l (e i)) → ContDiff ℝ (⊤ : ℕ∞) φ →
    (∀ j : ℕ, ∃ C N : ℝ, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ C * (1 + ‖y‖) ^ N) →
  ∀ h : Height, IsPeriodic l h → ContDiff ℝ (⊤ : ℕ∞) h →
  ∀ a : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) a → IsPeriodic l a → ∀ t : ℝ, 0 ≤ t →
    let Φ : Height → ℝ := fun g => φ fun i => ∫ x in cell l, g x * e i x
    let n := fun (r : ℝ) (g : Height) => fieldDeriv η d v P ξ r Φ g
    Differentiable ℝ (onTorus l fun g => ∫ ω, Φ (flow η d v ξ 0 t g ω) ∂P) ∧
    ∃ b : ℝ, HasGenerator η d v P ξ (fun g => n t g (toPeriodic l a)) h b ∧
      HasDerivWithinAt (fun r => n r h (toPeriodic l a))
        (b + n t h (toPeriodic l fun y => Δ a y / 2 + fderiv ℝ h y (gradient a y)))
        (Set.Ici 0) t

/-- **The equation (2.6) of the maximiser** (Section 2).

"The derivative of the smoothed height solves the same equation with a source. At smooth heights,
Lemma 5.2 for one position gives
`∂_s m_s = 𝔏m_s + ½Δ_y m_s - ∇_y·(m_s∇H) + m_s(w * m_s - |m_s|²_w)`."

For a smooth periodic height `h`, a smooth periodic test `a` and `s > 0`, the generator
`𝔏(∫ a dm_s(·))(h)` exists and, with `m = m_s(h)`,
`∂_s ∫ a dm_s(h) = 𝔏(∫ a dm_s(·))(h) + ∫ (½Δa + ∇h·∇a) dm + ∫ a (w^l * m - |m|²_w) dm`. -/
def MaximiserEquation.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
  ∀ h : Height, IsPeriodic l h → ContDiff ℝ (⊤ : ℕ∞) h →
  ∀ a : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) a → IsPeriodic l a → ∀ s : ℝ, 0 < s →
    let m := maximiser s h 0
    ∃ b : ℝ, HasGenerator η d v P ξ (fun g => ∫ y, a y ∂maximiser s g 0) h b ∧
      HasDerivAt (fun r => ∫ y, a y ∂maximiser r h 0)
        (b + (∫ y, (Δ a y / 2 + fderiv ℝ h y (gradient a y)) ∂m) +
          ∫ y, a y * ((∫ z, torusPotential η d v l (y - z) ∂m) - pairing η d v l m m) ∂m) s

/-- **The source in (2.6)** (Section 2): "The source has integral zero and total variation at most
`2|m_s|²_w`." Here for every periodic height `h`, every centre `x` and every `s > 0`. -/
def MaximiserSource.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ h : Height, IsPeriodic l h → ∀ (x : Plane) (s : ℝ), 0 < s →
    let m := maximiser s h x
    let q := fun y => (∫ z, torusPotential η d v l (y - z) ∂m) - pairing η d v l m m
    Integrable q m ∧ ∫ y, q y ∂m = 0 ∧ ∫ y, |q y| ∂m ≤ 2 * pairing η d v l m m

/-- **The maximiser is the derivative of the smoothed height** (Section 2): "The maximiser
`m_s^x(H)` is the derivative of `F_s(·, x)` at `H`", and `F_s(·, x)` is "continuously
differentiable and Lipschitz in the supremum norm". -/
def SmoothedHeightDerivative.Stmt : Prop :=
  ∀ (l : ℝ≥0∞), 0 < l → l < ⊤ → ∀ (x : Plane) (s : ℝ), 0 < s →
    let F := onTorus l fun g => smoothedHeight s g x
    ContDiff ℝ 1 F ∧ LipschitzWith 1 F ∧
    ∀ g a : PeriodicHeight l, fderiv ℝ F g a = ∫ y, a.1 y ∂maximiser s g.1 x

end KPZ
