module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Defs.S17.Definitions

/-!
# Section 17.3: good rates and saturation (paper, lines 7080–7168)
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-- **Bounds at a good rate** (lines 7090–7097; an auxiliary statement, used by 17.4 and 17.6). Paper: "Let `κ` or `κ/2` be good for `T`. Then `ℓ_T(κ) ≥ e^{2Λ}s₀`, and `κ` satisfies (e.junc.hyp) for
every base `(R,h)` with `ℓ_T(κ) ≤ R ≤ T`. […] (e.junc.flat) `a_T(κ) ≤ 8 a̲_T(ℓ_T(κ))`."

Form: `C₀` is the constant of (e.junc.hyp); it is absolute, and does not depend on `k`, `Λ`. The bound `ℓ_T(κ) ≤ Λ^{-k} T` holds because `ℓ_T(κ) ≤ ℓ_T(κ/2)`; it gives `Λ^k ℓ_T(κ) ≤ T`
(e.junc.setting). -/
def GoodRateBounds.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∃ C₀ : ℝ, 0 < C₀ ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) →
      Real.exp (2 * J.Λ) * M.s₀ ≤ M.length (.ofReal T) κ ∧ M.length (.ofReal T) κ ≤ J.Λ ^ (-J.k) * T ∧
      (∀ R ∈ Set.Icc (M.length (.ofReal T) κ) T, M.LowerJunctionHyp J C₀ T R κ) ∧
      M.invMob (.ofReal T) κ ≤ 8 * M.slopeEnv J.slope T (M.length (.ofReal T) κ)

/-- **Lemma 17.4, Error terms at the length of the rate** (`l.junc.terms`, line 7099). Paper: "Let `κ` or `κ/2` be good for `T`, with `ℓ = ℓ_T(κ)` and `a = a_T(κ)`. Let `ℓ ≤ ρ ≤ r ≤ s ≤ R ≤ T` with
`ρ < R`. For a base `(R,h)` and `b ≥ 0` let `u`, `v` and `ℳ(u)` be as in Lemma 17.2 with `κ' = κ`. Then the error terms in (e.obs.identity) satisfy
`|I_mob| + |I_noise| ≤ C (Λ² + log(R/ℓ))⁷ (ℓ/ρ)^{α/10} ℳ(u) |b|_κ / a`."

Form: `C` depends neither on `k` nor on `Λ`. The bound is in `[0,∞]`, with `ℳ(u) = (ℳ(u)²)^{1/2}`; if `ℳ(u) < ∞`, then `v` is a test vector (`TestVectors.Stmt`), and the integrals in `I_mob` and
`I_noise` converge (`TwoScaleIdentity.Stmt`). The site `x₀` of `ℳ(u)` and of `|b|_κ` is the same. -/
def ErrorTerms.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) →
      let ℓ := M.length (.ofReal T) κ
      ∀ ρ r s R : ℝ, ℓ ≤ ρ → ρ ≤ r → r ≤ s → s ≤ R → R ≤ T → ρ < R → ∀ (h b : M.Fld) (x₀ : TorusSite M.N), 0 ≤ b → ∀ u : M.Fld → M.Fld, Measurable u →
        let v : M.Fld → M.Fld := M.testVector r s ρ R h u
        .ofReal (|M.mobTerm ρ (.ofReal R) h κ κ v b| + |M.noiseTerm ρ (.ofReal R) h κ v (M.slowGrad (.ofReal R) h κ b)|) ≤
          .ofReal (C * (J.Λ ^ 2 + Real.log (R / ℓ)) ^ 7 * (ℓ / ρ) ^ (M.α / 10) * √(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ) * M.testSq R h x₀ ℓ ρ s u ^ (1 / 2 : ℝ)

/-- **Proposition 17.5, Saturation** (`p.junc.sat`, line 7130). Paper: "Let `κ` or `κ/2` be good for `T` and let `ℓ = ℓ_T(κ)`. For `ℓ ≤ ρ ≤ ℓ(T/ℓ)^{1/14}`
`0 ≤ ℓ^α - E_T[Γ_κ^{ρ,h_ρ}[v₀]] ≤ Λ^C (ℓ/ρ)^{α/20} ℓ^α`."

Form: the exponent `C` depends neither on `k` nor on `Λ`. The mean is over the law of `h_ρ` under `E_T`; the integrand is asserted to be integrable. -/
def ResponseSaturation.Stmt : Prop :=
  ∀ K : GoodTorusConstants, ∃ C : ℝ, ForJunctionSettings K fun J M Rmax =>
    ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) →
      let ℓ := M.length (.ofReal T) κ
      ∀ ρ ∈ Set.Icc ℓ (ℓ * (T / ℓ) ^ (1 / 14 : ℝ)),
        let Γ : M.Fld → ℝ := fun k => M.response (.ofReal ρ) k κ (zeroWave M.N) (zeroWave M.N)
        Integrable Γ (M.obsLaw ρ (.ofReal T) 0) ∧
        0 ≤ ℓ ^ M.α - ∫ k, Γ k ∂M.obsLaw ρ (.ofReal T) 0 ∧
        ℓ ^ M.α - ∫ k, Γ k ∂M.obsLaw ρ (.ofReal T) 0 ≤ J.Λ ^ C * (ℓ / ρ) ^ (M.α / 20) * ℓ ^ M.α

end Phi44Eps
