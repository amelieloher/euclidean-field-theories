module

public import KPZ.Defs.Noise
public import KPZ.Defs.Bridge
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Background statements: Gaussian measures, products and the noise

General facts about Gaussian vectors, product measures, white noise and the bridge that several
proofs of Sections 8 and 9 use and that Mathlib does not have. Each is a proposition
`<Name>.Stmt`; its proof is a theorem of exactly this type. `𝒩 = cdf (gaussianReal 0 1)` is the
standard normal distribution function and `N̄ = 1 - 𝒩`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace KPZ.Foundations

/-- **Prékopa's theorem.** The marginal `z ↦ ∫ f(z, y) dy` of a log-concave function `f ≥ 0` on
`ℝ × ℝ^m` is log-concave. Values in `[0, ∞]`, no integrability needed.

Used in Step 3 of the proof of Lemma 8.2 (integration in the dyadic positions and the first
Gaussian coordinates) and in Step 4 (convolution of the log-concave distribution function with
the exponential density). The paper cites Saumard–Wellner, Thm 3.3. -/
def PrekopaMarginal.Stmt : Prop :=
  ∀ (m : ℕ) (f : ℝ → (Fin m → ℝ) → ℝ≥0∞), Measurable (Function.uncurry f) →
    (∀ (z₀ z₁ : ℝ) (y₀ y₁ : Fin m → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      f z₀ y₀ ^ (1 - t) * f z₁ y₁ ^ t ≤ f ((1 - t) * z₀ + t * z₁) ((1 - t) • y₀ + t • y₁)) →
    ∀ z₀ z₁ t : ℝ, 0 ≤ t → t ≤ 1 →
      (∫⁻ y, f z₀ y) ^ (1 - t) * (∫⁻ y, f z₁ y) ^ t ≤ ∫⁻ y, f ((1 - t) * z₀ + t * z₁) y

/-- **Gaussian tails.** With `φ` the standard normal density: Mills' bounds
`u/(1+u²) φ(u) ≤ N̄(u) ≤ φ(u)/u` for `u > 0`; `N̄(u) ≤ e^{-u²/2}/2` and `N̄(u) ≥ e^{-u²}/4` for
`u ≥ 0`; and `log 𝒩` is concave on `ℝ`.

Used in Step 1 of the proof of Lemma 8.4 ("`h(2b) ≤ -log P[Z > 2b] ≤ Cb²` by the Gaussian tail
bound"), in Step 4 of the proof of Lemma 8.2 ("`𝒩` is increasing and log-concave"), in the proof
of Lemma 9.1 (`N̄(√Q) ≥ e^{-Q}` for `Q ≥ 4`, `N̄(u) ≤ e^{-u²/2}`), in the proof of Lemma 9.14
(`N̄(u) ≥ e^{-u²/2}/(6u)`, `u ≥ 1`) and in the proof of Corollary 9.18. -/
def GaussianTail.Stmt : Prop :=
  (∀ u : ℝ, 0 < u →
    u / (1 + u ^ 2) * gaussianPDFReal 0 1 u ≤ 1 - cdf (gaussianReal 0 1) u ∧
      1 - cdf (gaussianReal 0 1) u ≤ gaussianPDFReal 0 1 u / u) ∧
  (∀ u : ℝ, 0 ≤ u →
    1 - cdf (gaussianReal 0 1) u ≤ Real.exp (-u ^ 2 / 2) / 2 ∧
      Real.exp (-u ^ 2) / 4 ≤ 1 - cdf (gaussianReal 0 1) u) ∧
  ConcaveOn ℝ Set.univ (fun u => Real.log (cdf (gaussianReal 0 1) u))

/-- **Coordinates of the noise.** For a white noise `ξ`: (i) the values `ξ(e_i)` on an orthogonal
family are independent, `ξ(e_i) ~ N(0, ‖e_i‖²)`; (ii) for a Hilbert basis `(e_j)` of `H`,
`∑_{j<N} ⟨e_j, h⟩ ξ(e_j) → ξ(h)` almost surely, and every event of the noise agrees almost surely
with an event of the coordinates `ξ(e_j)`.

Used in Steps 1 and 2 of the proof of Lemma 8.2 (`g_j = ξ(e_j)` independent standard normals,
`𝒢_N`, martingale convergence `V_N → V`), in the proof of Lemma 8.10 (association: the cell
integrals `Y_Q`) and in the construction in `RegularVersion`. -/
def NoiseCoordinates.Stmt : Prop :=
  ∀ (l : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
    (∀ {ι : Type} (e : ι → NoiseSpace l), Pairwise (fun i j => ⟪e i, e j⟫_ℝ = 0) →
      iIndepFun (fun i => ξ (e i)) P ∧ ∀ i, P.map (ξ (e i)) = gaussianReal 0 (‖e i‖₊ ^ 2)) ∧
    ∀ e : HilbertBasis ℕ ℝ (NoiseSpace l),
      (∀ h : NoiseSpace l, ∀ᵐ ω ∂P,
        Tendsto (fun N => ∑ j ∈ Finset.range N, ⟪e j, h⟫_ℝ * ξ (e j) ω) atTop (𝓝 (ξ h ω))) ∧
      ∀ A : Set Ω, MeasurableSet[noiseSigma ξ Set.univ] A →
        ∃ A' : Set Ω, MeasurableSet[⨆ j, MeasurableSpace.comap (ξ (e j)) inferInstance] A' ∧
          A =ᵐ[P] A'

/-- **Gaussian change of measure for the bridge.** Let `s < t` and `f(X) = c₀ + ∑_k ⟨a_k, X(r_k)⟩`
be affine in finitely many positions, with mean `m₀` and variance `V` under `μ = P^{x,y}_{s,t}`.
Weighting `μ` by `exp(f - m₀ - V/2)` translates the bridge by the deterministic path `κ`,
`κ(u) = Cov(f(X), X_u) = E[(f(X) - m₀)(X_u - E X_u)]`.

Used in the proof of Lemma 8.3 ("weighting by `e^{uf(X)-u²/2}` translates `X_r` by `uκ(r)`, where
`κ(r)` is its covariance with `f(X)`") and in Step 4 of the proof of Lemma 9.24 (`f = -∫φ'·dX`
for piecewise linear `φ` vanishing at the ends, `V = ∫|φ'|²`, `κ = -φ`). -/
def BridgeTilt.Stmt : Prop :=
  ∀ (s t : ℝ), s < t → ∀ (x y : Plane) (m : ℕ) (r : Fin m → ℝ) (a : Fin m → Plane) (c₀ : ℝ),
    let μ : Measure Path := bridge s t x y
    let f : Path → ℝ := fun X => c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ
    let m₀ : ℝ := ∫ X, f X ∂μ
    let V : ℝ := ∫ X, (f X - m₀) ^ 2 ∂μ
    ∃ κ : Path, (∀ u : ℝ, κ u = ∫ X, (f X - m₀) • (X u - ∫ X', X' u ∂μ) ∂μ) ∧
      μ.withDensity (fun X => ENNReal.ofReal (Real.exp (f X - m₀ - V / 2))) =
        μ.map (fun X => X + κ)

end KPZ.Foundations
