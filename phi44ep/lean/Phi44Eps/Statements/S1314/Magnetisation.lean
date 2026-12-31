module

public import Phi44Eps.Statements.S1314.UniformField
public import Phi44Eps.Defs.S7.WeakRegion

/-!
# The weak law in a uniform field: Lemma 13.1 (second part), Lemma 13.2 and Proposition 13.3(ii)

Paper `paper/phi44eps.tex`, lines 4652–4664, 4700–4718, 4790–4804. The order of the constants (line 4786): "The constants `c₁` and `c₂` are determined by the constant `C_w` of
Definition 7.6, which does not depend on `δ` and `g_w`." So in Lemmas 13.1 and 13.2 the constants stand after `C_w` and before `δ`, `g_w` (`ForStaticConstants`); then
`δ ≤ min(c₂²/4, 1/400)` and `g_w ≤ c₁δ²` (e.magn.delta) can be required: `forStaticConstants_bounds` and `magnetisationWidth` below. Proposition 13.3(ii) comes after this choice,
and its constants may depend on `δ`, `g_w`.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **Lemma 13.1** (`l.magn.field`, line 4652; a uniform field), second part, e.magn.cubic. Paper: "If the law is weak at the length `R`, then with `k = R^{(3+α)/2} h`
`1 - χ̄_R³ g_R k² ≤ M_R(λ,h)/(χ_R h) ≤ 1 - χ̄_R³ g_R k² + C g_R² k⁴`", for `λ ∈ ℝ`, `0 < R < ∞`, `h > 0`.

Form. The field is given by `k > 0`: `h = R^{-(3+α)/2} k` (`fieldAtLength`), which is every `h > 0`. The range of `ε` is that of Section 7. -/
def UniformFieldMagnetisation.partCubic.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K =>
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → ∀ (g : ℝ≥0∞) (lam R k : ℝ), IsFerroParam g (-lam) → 0 < R → IsWeak K ε g lam R → 0 < k →
      LatticeLawExists ε g lam (cutKernel ε R) (fun _ => fieldAtLength ε R k) ∧
      1 - scaledChi ε g lam R ^ 3 * runningCoupling ε g lam R * k ^ 2 ≤
        magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k) / (cutChi ε g lam R * fieldAtLength ε R k) ∧
      magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k) / (cutChi ε g lam R * fieldAtLength ε R k) ≤
        1 - scaledChi ε g lam R ^ 3 * runningCoupling ε g lam R * k ^ 2 + C * runningCoupling ε g lam R ^ 2 * k ^ 4

/-- **Lemma 13.2** (`l.magn.jensen`, line 4701; comparison of the pressures). Paper: "There are absolute `c₂ > 0` and `C` such that the following holds if the law is weak at the length `R`.
Let `η = d₁(1 - 1/y_R)`. Then `ψ(w) ≤ ½ηw²` for all `w ≥ 0`, and
`|ψ(w) - (η/2)w² + (g_R/4)w⁴| ≤ min(C g_R² w⁶, (g_R/8)w⁴)` if `g_R w² ≤ c₂²`,
`ψ(w) ≤ ½(η - c₂²/4)w²` if `g_R w² ≥ c₂²`.
For all `k ≥ 0` and all `w ≥ 0` with `g_R w² ≤ c₂²`, `kw + ψ(w) ≤ kw_k + ψ(w_k) + C`."

Form. `ψ` has values in `[-∞,∞)`: for the Ising model `f*(w) = +∞` for large `w`. The second bound contains that `ψ(w)` is a real number there, and the last one that `ψ(w_k) > -∞`. -/
def PressureComparison.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ c₂ C : ℝ, 0 < c₂ ∧ ForStaticConstants Cw fun K =>
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → IsWeak K ε g lam R →
      (∀ w : ℝ, 0 ≤ w → meanFieldFunction ε g lam R w ≤ ((massExcess ε g lam R / 2 * w ^ 2 : ℝ) : EReal)) ∧
      (∀ w : ℝ, 0 ≤ w → runningCoupling ε g lam R * w ^ 2 ≤ c₂ ^ 2 →
        ∃ p : ℝ, meanFieldFunction ε g lam R w = p ∧
          |p - massExcess ε g lam R / 2 * w ^ 2 + runningCoupling ε g lam R / 4 * w ^ 4| ≤
            min (C * runningCoupling ε g lam R ^ 2 * w ^ 6) (runningCoupling ε g lam R / 8 * w ^ 4)) ∧
      (∀ w : ℝ, 0 ≤ w → c₂ ^ 2 ≤ runningCoupling ε g lam R * w ^ 2 →
        meanFieldFunction ε g lam R w ≤ ((1 / 2 * (massExcess ε g lam R - c₂ ^ 2 / 4) * w ^ 2 : ℝ) : EReal)) ∧
      ∀ k w : ℝ, 0 ≤ k → 0 ≤ w → runningCoupling ε g lam R * w ^ 2 ≤ c₂ ^ 2 →
        ((k * w : ℝ) : EReal) + meanFieldFunction ε g lam R w ≤
          ((k * scaledMagnetisation ε g lam R k + C : ℝ) : EReal) + meanFieldFunction ε g lam R (scaledMagnetisation ε g lam R k)

/-- **Proposition 13.3(ii)** (`p.magn.bounds`, line 4790), e.magn.spont. Paper: "If the law with the mass `λ` is weak at the length `R` and `y_R = 1 + δ`, then
`c R^{-(3-α)/2} g_R^{-1/2} ≤ M(λ) ≤ C R^{-(3-α)/2} g_R^{-1/2}`."

Form. The constants may depend on `δ` and `g_w` (line 4788); the proof does not use `ε_*` or `R ≥ R_*`. The limit that defines `M(λ)` exists by `SpontaneousMagnetisationExists.Stmt`; it is
asserted here again. -/
def SpontaneousMagnetisation.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ c C : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → IsWeak K ε g lam R → runningMass ε g lam R = 1 + K.δ →
      Tendsto (magnetisation ε g lam 0) (𝓝[>] 0) (𝓝 (spontMagnetisation ε g lam)) ∧
      0 < runningCoupling ε g lam R ∧
      c * R ^ (-((3 - alphaExp ε) / 2)) * runningCoupling ε g lam R ^ (-(1 / 2 : ℝ)) ≤ spontMagnetisation ε g lam ∧
      spontMagnetisation ε g lam ≤ C * R ^ (-((3 - alphaExp ε) / 2)) * runningCoupling ε g lam R ^ (-(1 / 2 : ℝ))

/-! ### Checks -/

/-- The choice e.magn.delta (line 4783): `δ ≤ min(c₂²/4, 1/400)` and `g_w ≤ c₁δ²`, for given `c₁, c₂ > 0`. -/
theorem magnetisationWidth (Cw : ℝ) {c₁ c₂ : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) :
    ForStaticConstants Cw fun K => 0 < K.δ ∧ K.δ ≤ min (c₂ ^ 2 / 4) (1 / 400) ∧ 0 < K.gw ∧ K.gw ≤ c₁ * K.δ ^ 2 := by
  have h3 : 0 < min (c₂ ^ 2 / 4) (1 / 400 : ℝ) := lt_min (by positivity) (by norm_num)
  refine (forStaticConstants_bounds Cw h3 (G := fun δ => c₁ * δ ^ 2) (fun δ hδ => by positivity) fun _ _ => 0).mono ?_
  exact fun K _ h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2⟩

end Phi44Eps
