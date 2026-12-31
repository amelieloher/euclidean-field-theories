module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Defs.S17.Definitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Section 17.2: the lower junction (paper, lines 6854–7078)
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-- **Proposition 17.1, Lower junction** (`p.junc.lower`, line 6897). Paper: "Let `4s₀ ≤ R ≤ T ≤ R_max`, let `h` be a function on `𝕋_n`, and let `κ` be a rate with `ℓ ≥ 4s₀` and (e.junc.hyp). Let
`b ≥ 0`, let `x₀` be a site and `4s₀ ≤ s ≤ R`. With `s̄ = min(s,ℓ)` and `Λ_s = Λ² + log(R/s̄)`,
`E_{R,h}[ς_{s,x₀}(h_s)^{-1/2} |K_s^{1/2} E_{R,h}[∇U_b | h_s]|²] ≤ Λ_s^{12} |b|_κ² / (a a̲_T(s̄))`." Here `ℓ = ℓ_T(κ)` and `a = a_T(κ)`.

Form: the constant `C₀` of (e.junc.hyp) is chosen after `K` and `c₁` and before `k`, `Λ`: "`Λ` is large depending on the constant in (e.junc.hyp)" (line 7546). The left side is a lower integral over
the law of `h_s`, so it is asserted to be finite. The slope of `a̲_T` is `δ = Λ^{-k}`. -/
def LowerJunction.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∀ C₀ : ℝ, ForJunctionSettings K fun J M Rmax =>
    ∀ T R κ : ℝ, 4 * M.s₀ ≤ R → R ≤ T → T ≤ Rmax → M.LowerJunctionHyp J C₀ T R κ →
      ∀ (h b : M.Fld) (x₀ : TorusSite M.N) (s : ℝ), 0 ≤ b → 4 * M.s₀ ≤ s → s ≤ R →
        let s' := min s (M.length (.ofReal T) κ)
        ∫⁻ k, .ofReal (M.size s x₀ k ^ (-(1 / 2) : ℝ) * sqNorm (M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k)) ∂M.obsLaw s (.ofReal R) h ≤
          .ofReal ((J.Λ ^ 2 + Real.log (R / s')) ^ 12 * M.rateNormSq c₁ T R h κ x₀ b / (M.invMob (.ofReal T) κ * M.slopeEnv J.slope T s'))

/-- **Lemma 17.2, Test vectors** (`l.junc.test`, line 6908). Paper: "Let `4s₀ ≤ ρ ≤ r ≤ s ≤ R` with `ρ < R`, and let `κ'` be a rate with `4s₀ ≤ ℓ' = ℓ_T(κ') ≤ ρ`. Let `t = ρ/ℓ'`. For a function
`u = u(h_s)` on `𝕋_n` let `v(h_ρ) = E_{R,h}[K_r^{1/2} u(h_s) | h_ρ]` and `ℳ(u)² = […]` (e.junc.M). Then `E_{R,h}[Γ_{κ'}^{ρ,h_ρ}[v]] ≤ C ℓ'^α ℳ(u)²` (e.junc.response). If `N_{s'} ≤ e^Λ a_T(κ')` for
`4s₀ ≤ s' ≤ ℓ'`, then there is `i₁ ≤ C(Λ + log t)` such that the numbers in Lemma 16.6, for the rate `κ'` and the weights `w_i = ς_{ρ_i,x₀}(h_{ρ_i})^{1/2}`, satisfy
`d_ρ^{1/2} σ_i ≤ C ℳ(u) t^{-α/8} e^{-α(i-i₁)_+/16}` (e.junc.sigma) and `d_ρ E_{R,h}[ϑ_i] ≤ C ℳ(u)² min{t^{-α}, e^{Λ/2} t^C (ρ_i/ℓ')^{α/4}}` (e.junc.theta)."

Form: `R ≤ T ≤ R_max`, as in the whole section. All bounds are in `[0,∞]`; `u` is measurable, and `ℳ(u)` may be infinite. The first conclusion, that `v` is a test vector of Section 16.4 if `ℳ(u) < ∞`, is
used without comment in the paper. The indices are `1 ≤ i ≤ i₀` for `σ_i` and `0 ≤ i ≤ i₀` for `ϑ_i`, with `ρ_{i₀} ≥ 4s₀` (line 6389). `i₁` depends on `t` and `Λ` and not on `u`. One constant `C` for the
factor, the exponent and the bound of `i₁`; it depends neither on `k` nor on `Λ`. -/
def TestVectors.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ (ρ r s R T κ' : ℝ) (h : M.Fld) (x₀ : TorusSite M.N), 4 * M.s₀ ≤ ρ → ρ ≤ r → r ≤ s → s ≤ R → R ≤ T → T ≤ Rmax → ρ < R → 0 < κ' →
      4 * M.s₀ ≤ M.length (.ofReal T) κ' → M.length (.ofReal T) κ' ≤ ρ →
      let ℓ' := M.length (.ofReal T) κ'
      let t := ρ / ℓ'
      let v : (M.Fld → M.Fld) → M.Fld → M.Fld := M.testVector r s ρ R h
      let Msq : (M.Fld → M.Fld) → ℝ≥0∞ := M.testSq R h x₀ ℓ' ρ s
      (∀ u : M.Fld → M.Fld, Measurable u →
        (Msq u < ⊤ → M.IsTestVector ρ (.ofReal R) h (v u)) ∧
        ∫⁻ k, .ofReal (M.response (.ofReal ρ) k κ' (v u k) (v u k)) ∂M.obsLaw ρ (.ofReal R) h ≤ .ofReal (C * ℓ' ^ M.α) * Msq u) ∧
      ((∀ s' ∈ Set.Icc (4 * M.s₀) ℓ', M.cost s' ≤ .ofReal (Real.exp J.Λ * M.invMob (.ofReal T) κ')) →
        ∃ i₁ : ℕ, i₁ ≤ C * (J.Λ + Real.log t) ∧ ∀ u : M.Fld → M.Fld, Measurable u → ∀ i : ℕ, 4 * M.s₀ ≤ layerLength ρ i →
          (1 ≤ i → (.ofReal (M.d ρ) * M.layerSigmaSq ρ (.ofReal R) h κ' (v u) (fun k => M.size (layerLength ρ i) x₀ k ^ (1 / 2 : ℝ)) i) ^ (1 / 2 : ℝ) ≤
            .ofReal (C * t ^ (-(M.α / 8)) * Real.exp (-(M.α * max ((i : ℝ) - i₁) 0 / 16))) * Msq u ^ (1 / 2 : ℝ)) ∧
          .ofReal (M.d ρ) * M.layerVarMean ρ (.ofReal R) h κ' (v u) (fun _ => 1) i ≤
            .ofReal (C * min (t ^ (-M.α)) (Real.exp (J.Λ / 2) * t ^ C * (layerLength ρ i / ℓ') ^ (M.α / 4))) * Msq u)

/-- **Interpolation far from `x₀`** (e.junc.far, line 6963; an auxiliary statement, used by 17.1 and by `FarSites`). Paper: "Let `f ≥ 0` be a random function on `𝕋_n` with `E_{R,h}[f] ≤ 𝒦 * b` and
`‖f(x)‖_{L⁴(R,h)} ≤ C r^{-(3-α)/2} R^{α/2} |b|` for all `x`, where `r ≤ R` and the kernel `𝒦 ≥ 0` has range `R` and mass `O(R^α)`. […]
`∑_{x ∈ S_m} ‖f(x)‖²_{L^{8/3}(R,h)} ≤ C 2^{3m} e^{-c₂ 2^m/6} (R/r)² R^{2α} |b|_*²`." Here `c₂ = c₁/8` and `b ≥ 0`.

Form: only the first and fourth moments are used, so the random function lives on any probability space. `1 ≤ r` is automatic, since all lengths are at least `R_* ≥ 1`, and `0 ≤ ε ≤ 1/5` is the range
of Section 5. The constant depends on `c₁` and on the constants of the two hypotheses, which are one number `C₀`. -/
def ShellInterpolation.Stmt : Prop :=
  ∀ c₁ C₀ : ℝ, 0 < c₁ → ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (N : ℕ) [NeZero N] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r R : ℝ)
    (f : Ω → TorusField N) (𝒦 b : TorusField N), 1 ≤ r → r ≤ R → Measurable f → (∀ ω, 0 ≤ f ω) → 0 ≤ b → HasRange c₁ R (C₀ * R ^ alphaExp ε) 𝒦 →
      (∀ x, ∫⁻ ω, .ofReal (f ω x) ∂P ≤ .ofReal ((Matrix.circulant 𝒦 *ᵥ b) x)) →
      (∀ x, eLpNorm (fun ω => f ω x) 4 P ≤ .ofReal (C₀ * r ^ (-((3 - alphaExp ε) / 2)) * R ^ (alphaExp ε / 2) * √(sqNorm b))) →
      ∀ (x₀ : TorusSite N) (m : ℕ), ∑ x ∈ shell R x₀ m, eLpNorm (fun ω => f ω x) (8 / 3) P ^ 2 ≤
        .ofReal (C * 2 ^ (3 * m) * Real.exp (-(c₁ / 8 * 2 ^ m / 6)) * (R / r) ^ 2 * R ^ (2 * alphaExp ε) * starNormSq (c₁ / 8) R x₀ b)

end Phi44Eps
