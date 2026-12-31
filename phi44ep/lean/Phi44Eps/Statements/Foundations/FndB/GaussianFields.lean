module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Defs.S9.Chain
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Gaussian integration by parts, suprema of fields, and limits of laws

Background for Sections 16 to 20 (paper `paper/phi44eps.tex`, lines 6109–6117, 6371, 7327, 7632–7640, 7759, 7775–7816, 8688, 9257; survey rows B15, B16, B22, B25). Wick's formula is `GaussianCumulants.Stmt` with
`LeonovShiryaev.Stmt` (folder `FndA`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Matrix Topology

namespace Phi44Eps

/-! ### Gaussian fields on a finite set -/

/-- **Gaussian integration by parts** (background; lines 6371 and 7327: "The noise `ζ_s` is Gaussian with covariance `D_{s,R}` […]. An integration by parts gives `𝔼[⟨b,ζ_s⟩F(h_s)] = 𝔼[⟨b, D_{s,R} ∂F(h_s)⟩]`"). The covariance `S`
may be singular. The function `F` is of class `C¹`, and `F` and its derivative in the direction `S a` are square integrable. -/
def GaussianByParts.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (a : X → ℝ) (F : (X → ℝ) → ℝ), S.PosSemidef → ContDiff ℝ 1 F → MemLp F 2 (centredGaussian S) →
    MemLp (fun z => (S *ᵥ a) ⬝ᵥ spinGradient F z) 2 (centredGaussian S) →
    Integrable (fun z => (a ⬝ᵥ z) * F z) (centredGaussian S) ∧ ∫ z, (a ⬝ᵥ z) * F z ∂centredGaussian S = ∫ z, (S *ᵥ a) ⬝ᵥ spinGradient F z ∂centredGaussian S

/-- **The derivative of a Gaussian mean in the shift** (background; line 8688: "We move the derivative in `h_t` from `Φ` to the density of this noise"). Let `S` be positive definite and let `Φ(k + ·)` be square integrable for every `k`.
Then `u(k) = 𝔼[Φ(k + ζ)]` is differentiable, `⟨v, ∂u(k)⟩ = 𝔼[⟨v, S⁻¹ζ⟩ Φ(k + ζ)]`, and `⟨v, ∂u(k)⟩² ≤ ⟨v, S⁻¹ v⟩ 𝔼[Φ(k + ζ)²]`. No derivative of `Φ` enters (line 9265: "Lemma 20.2(ii) does not need its derivative"). -/
def GaussianShift.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (Φ : (X → ℝ) → ℝ), S.PosDef → Measurable Φ → (∀ k, MemLp (fun z => Φ (k + z)) 2 (centredGaussian S)) →
    let u : (X → ℝ) → ℝ := fun k => ∫ z, Φ (k + z) ∂centredGaussian S
    ∀ k v, DifferentiableAt ℝ u k ∧ v ⬝ᵥ spinGradient u k = ∫ z, (v ⬝ᵥ (S⁻¹ *ᵥ z)) * Φ (k + z) ∂centredGaussian S ∧
      (v ⬝ᵥ spinGradient u k) ^ 2 ≤ (v ⬝ᵥ (S⁻¹ *ᵥ v)) * ∫ z, Φ (k + z) ^ 2 ∂centredGaussian S

/-- **The increments of a reversible diffusion** (background; lines 7755–7757: "By reversibility […] `𝔼[|h(t,x) - h(s,x)|²] ≤ 2|t-s| D_{r,R}(0)`"). -/
def StationaryIncrement.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → IsGibbsEnergy U →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : X → ℝ≥0 → Ω → ℝ) (k : ℝ≥0 → Ω → X → ℝ), IsDiffusionFrom B U (gibbsMeasure U) W k P →
      ∀ (s t : ℝ≥0) (x : X), Integrable (fun ω => (k t ω x - k s ω x) ^ 2) P ∧ ∫ ω, (k t ω x - k s ω x) ^ 2 ∂P ≤ 2 * |(t : ℝ) - s| * (Bᵀ * B) x x

/-! ### Suprema -/

/-- **The supremum of a field with sub-Gaussian increments** (background for Lemma 16.2(i); lines 6107–6117). Let `s ≥ 1`, and let `w` be a random field on a torus such that, for all `a ∈ ℝ`, all sites `x` and all neighbours `x`, `x'`,
`𝔼[e^{a w(x)}] ≤ e^{A a²}` and `𝔼[e^{a(w(x) - w(x'))}] ≤ e^{A a²/s²}`. Then, with absolute constants, for every site `x₀` and every `t ≥ C`,
`P(sup_z |w(z)| / (log(e + |z - x₀|/s))^{1/2} > t A^{1/2}) ≤ C e^{-ct²}`.
The weight is that of the size `obsSize`, and the hypothesis is the conclusion of Lemma 15.4 (`ObservationFluctuations.Stmt`). The side of the torus may be smaller than `s`. -/
def WeightedFieldSupremum.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℕ) [NeZero N] (s A : ℝ), 1 ≤ s → 0 < A →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (w : Ω → TorusField N), Measurable w →
      (∀ (a : ℝ) (x : TorusSite N), Integrable (fun ω => Real.exp (a * w ω x)) P ∧ ∫ ω, Real.exp (a * w ω x) ∂P ≤ Real.exp (A * a ^ 2)) →
      (∀ (a : ℝ) (x : TorusSite N) (i : Fin 3), Integrable (fun ω => Real.exp (a * (w ω x - w ω (x + Pi.single i 1)))) P ∧
        ∫ ω, Real.exp (a * (w ω x - w ω (x + Pi.single i 1))) ∂P ≤ Real.exp (A * a ^ 2 / s ^ 2)) →
      ∀ (x₀ : TorusSite N) (t : ℝ), C ≤ t →
        P.real {ω | t * √A < ⨆ z : TorusSite N, |w ω z| / √(Real.log (Real.exp 1 + torusNorm (z - x₀) / s))} ≤ C * Real.exp (-c * t ^ 2)

/-- **Kolmogorov's criterion for a continuous field on `ℝ³`** (background; lines 7807–7809: "By Kolmogorov's criterion the maximum of `|k₀|` over a unit cube has a bounded eighth moment"). If `𝔼[|k(z)|⁸] ≤ A` and
`𝔼[|k(z) - k(z')|⁸] ≤ A|z - z'|⁸`, then the eighth moments of the maximum over a unit ball and of the constant of Hölder continuity there with the exponent `1/2` are at most `C A`. The second bound gives the tightness. -/
def KolmogorovSupremum.Stmt : Prop :=
  ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : Ω → Space → ℝ) (A : ℝ), (∀ z, Measurable fun ω => k ω z) → (∀ ω, Continuous (k ω)) →
    (∀ z, ∫⁻ ω, .ofReal (k ω z ^ 8) ∂P ≤ .ofReal A) → (∀ z z', ∫⁻ ω, .ofReal ((k ω z - k ω z') ^ 8) ∂P ≤ .ofReal (A * ‖z - z'‖ ^ 8)) →
    ∀ a : Space, ∫⁻ ω, ⨆ z ∈ Metric.closedBall a 1, .ofReal (k ω z ^ 8) ∂P ≤ .ofReal (C * A) ∧
      ∫⁻ ω, ⨆ z ∈ Metric.closedBall a 1, ⨆ z' ∈ Metric.closedBall a 1, .ofReal ((k ω z - k ω z') ^ 8 / ‖z - z'‖ ^ 4) ∂P ≤ .ofReal (C * A)

/-- **The maximum of linear functions is attained once** (background; lines 7632–7640 and 9257: "For almost every `h_{-1}` the supremum in the amplitude is attained at exactly one site `z`"). For finitely many different vectors `a_i`,
almost every `φ` has exactly one `i` with the largest `⟨a_i, φ⟩`, and there the maximum is differentiable with the gradient `a_i`. For the maximum of `|⟨a_i, φ⟩|` with `a_i ≠ ± a_j ≠ 0` apply it to the vectors `± a_i`. -/
def MaximumOfLinear.Stmt : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] (a : ι → X → ℝ), Function.Injective a →
    ∀ᵐ φ : X → ℝ, ∃ i, (∀ j, j ≠ i → a j ⬝ᵥ φ < a i ⬝ᵥ φ) ∧ DifferentiableAt ℝ (fun ψ : X → ℝ => ⨆ j, a j ⬝ᵥ ψ) φ ∧ spinGradient (fun ψ : X → ℝ => ⨆ j, a j ⬝ᵥ ψ) φ = a i

/-! ### Limits of laws -/

/-- **Converging maps with a common Lipschitz constant** (background; line 7811: "Maps with a common Lipschitz constant that converge at every point converge uniformly on compact sets. By (e.exist.chain) and induction on `j` the pair
`(k₀, k_j)` converges in law"). If the laws `μ_n` converge weakly to `μ` on a separable metric space, and `F_n → F` at every point with a common Lipschitz constant, then the images `F_n(μ_n)` converge weakly to `F(μ)`. -/
def LipschitzMapsOfLaws.Stmt : Prop :=
  ∀ (E E' : Type) [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MetricSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    (μs : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E) (Fs : ℕ → E → E') (F : E → E') (L : ℝ≥0), Tendsto μs atTop (𝓝 μ) → (∀ n, LipschitzWith L (Fs n)) → (∀ x, Tendsto (fun n => Fs n x) atTop (𝓝 (F x))) →
      Continuous F ∧ Tendsto (fun n => (μs n).map (Fs n)) atTop (𝓝 (μ.map F))

/-- **Weak convergence with a bounded higher moment** (background; lines 7811–7815, the means of the products `m_r(k₀;q_r) m_r(k_j;q_r)`). If `μ_n → μ` weakly, `f` is continuous and the means of `f²` under `μ_n` are bounded, then the
means of `f` converge. -/
def MeansOfWeakLimit.Stmt : Prop :=
  ∀ (E : Type) [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (μs : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E) (f : E → ℝ) (M : ℝ), Tendsto μs atTop (𝓝 μ) → Continuous f →
    (∀ n, ∫⁻ x, .ofReal (f x ^ 2) ∂(μs n : Measure E) ≤ .ofReal M) →
    ∫⁻ x, .ofReal (f x ^ 2) ∂(μ : Measure E) ≤ .ofReal M ∧ Tendsto (fun n => ∫ x, f x ∂(μs n : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E)))

end Phi44Eps
