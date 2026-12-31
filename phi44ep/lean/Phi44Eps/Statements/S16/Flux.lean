module

public import Phi44Eps.Defs.S16.Response

/-!
# The flux and the first moments of gradients (paper, Lemmas 16.10 and 16.11, lines 6572–6637)

`J_b`, `∇U_b` are random vectors, functions of `η` with the law `M.etaLaw R h`. `K_s^{1/2} ∂E_{s,h_s}[F]` is a random vector, a function of `h_s = k` with the law `M.obsLaw s R h`. All means are asserted to converge.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-- **Lemma 16.10, The flux, fourth moments** (`l.obs.flux`, e.obs.flux4, line 6575). Paper: "Let `(R,h)` be a base with `4s₀ ≤ R ≤ R_max`, and let `0 < κ ≤ θ`. For every `b` and every `x`,
`‖J_b(x)‖_{L⁴(R,h)} ≤ C s₀^{-3/2} θ^{1/2} R^{α/2} |b|`." -/
def FluxFourthMoment.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ κ : ℝ, 0 < κ → κ ≤ M.θ → ∀ (b : M.Fld) (x : TorusSite M.N),
      eLpNorm (fun η => M.flux (.ofReal R) h κ b η x) 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (C * M.s₀ ^ (-(3 / 2) : ℝ) * √M.θ * R ^ (M.α / 2) * √(sqNorm b))

/-- **Lemma 16.10, The flux, tail** (`l.obs.flux`, e.obs.tail, line 6580). Paper: "Let `c₂ = c₁/8`, let `x₀ ∈ 𝕋_n` and `b ≥ 0`, and put `|b|_*² = ∑ₓ e^{2c₂|x-x₀|/R} b(x)²`. For every real `j ≥ 0`,
`E_{R,h}[∑_{|x-x₀|>2^jR} (1+|x-x₀|/R)⁸ J_b(x)²] ≤ C (R/s₀)⁵ e^{-c₂2^j/4} |b|_*²`."

Form: `|b|_*²` is `starNormSq (c₁/8) R x₀ b`. The sum is finite, and each `J_b(x)²` is asserted to be integrable. -/
def FluxTail.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ κ : ℝ, 0 < κ → κ ≤ M.θ → ∀ (x₀ : TorusSite M.N) (b : M.Fld), 0 ≤ b → ∀ j : ℝ, 0 ≤ j →
      (∀ x, Integrable (fun η => M.flux (.ofReal R) h κ b η x ^ 2) (M.etaLaw (.ofReal R) h)) ∧
      ∫ η, ∑ x with (2 : ℝ) ^ j * R < torusNorm (x - x₀), (1 + torusNorm (x - x₀) / R) ^ 8 * M.flux (.ofReal R) h κ b η x ^ 2 ∂M.etaLaw (.ofReal R) h ≤
        C * (R / M.s₀) ^ 5 * Real.exp (-(c₁ / 8 * (2 : ℝ) ^ j / 4)) * starNormSq (c₁ / 8) R x₀ b

/-- **Lemma 16.11, First moments** (`l.obs.first`, line 6619). Paper: "Let `(R,h)` be a base with `4s₀ ≤ R ≤ R_max`, let `4s₀ ≤ s ≤ R`, `0 < κ ≤ θ` and `b ≥ 0`. Let `F` be one of the functions `X_b` and
`U_b`. Then `K_s^{1/2} ∂E_{s,h_s}[F]` is nonnegative, and its expectation under `E_{R,h}` is pointwise at most `k * b`, with a kernel `k ≥ 0` of range `R` and mass `O(R^α)`. If `b = K_R^{1/2}δ_z`, the
expectation is at most `C R^{α-3} e_R(x-z)` at the site `x`."

Form: the kernel `k` depends on the model, `R` and `s` only, not on `h`, `κ`, `b` or `F`, as in the proof (line 6636). The random vector is nonnegative for almost every `h_s`, and integrable; that the mean is
differentiable in the observation is `MeanDerivative.Stmt`. -/
def GradientFirstMoment.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    ∀ R s : ℝ, 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → ∃ k : M.Fld, HasRange c₁ R (C * R ^ M.α) k ∧
      ∀ (h : M.Fld) (κ : ℝ), 0 < κ → κ ≤ M.θ → ∀ b : M.Fld, 0 ≤ b → ∀ F : M.Fld → ℝ, F = M.obs b ∨ F = M.slow (.ofReal R) h κ b →
        let f : M.Fld → M.Fld := fun k' => M.smooth s *ᵥ M.meanGrad (.ofReal s) F k'
        (∀ᵐ k' ∂M.obsLaw s (.ofReal R) h, 0 ≤ f k') ∧
        (∀ x, Integrable (fun k' => f k' x) (M.obsLaw s (.ofReal R) h)) ∧
        (∀ x, ∫ k', f k' x ∂M.obsLaw s (.ofReal R) h ≤ (Matrix.circulant k *ᵥ b) x) ∧
        ∀ z : TorusSite M.N, b = M.smooth R *ᵥ Pi.single z 1 → ∀ x, ∫ k', f k' x ∂M.obsLaw s (.ofReal R) h ≤ C * R ^ (M.α - 3) * decayWeight c₁ R (x - z)

end Phi44Eps
