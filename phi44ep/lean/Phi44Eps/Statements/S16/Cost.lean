module

public import Phi44Eps.Defs.S16.Response

/-!
# The worst-case cost (paper, Proposition 16.8 and Lemma 16.9, lines 6484–6564)

`T_{R,h}(u) = M.costOf R h u` and `N_r = M.cost r` are numbers in `[0,∞]`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-- **Proposition 16.8(i), Absolute start** (`p.obs.start`, line 6485). Paper: "Let `ḡ` be smaller than an absolute constant. (i) For every `h` and every `F` in the form domain,
`Var_{4s₀,h}(F) ≤ 10 θ⁻¹ 𝒟_{4s₀,h}(F)`, and `N_{4s₀} ≤ C`." -/
def CostStart.Stmt : Prop :=
  ForObsSettings fun _ C M _ _ =>
    (∀ (h : M.Fld) (F : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient (.ofReal (4 * M.s₀)) h F V →
      Var[F; M.etaLaw (.ofReal (4 * M.s₀)) h] ≤ 10 * M.θ⁻¹ * M.energy (.ofReal (4 * M.s₀)) h V V) ∧
    M.cost (4 * M.s₀) ≤ .ofReal C

/-- **Proposition 16.8(ii), Static growth** (`p.obs.start`, line 6485). Paper: "(ii) For `4s₀ ≤ r ≤ R ≤ R_max`, every `h` and every `u`,
`T_{R,h}(K_R^{1/2}u) ≤ C (R/r)^{Cḡ} N_r R^{2α} ∑ₓ (1 + (r/R)^{(3-α)/2} ς_{R,x}(h)) u(x)²`. Consequently `N_R ≤ C(R/r)^{Cḡ} N_r < ∞`."

Form: inequalities in `[0,∞]`, with one constant `C` for the factor and the exponent. "`< ∞`" is stated for the right side, that is for `N_r`; it holds for every `r ∈ [4s₀, R_max]`. -/
def CostGrowth.Stmt : Prop :=
  ForObsSettings fun _ C M gbar Rmax =>
    ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax →
      (∀ h u : M.Fld, M.costOf (.ofReal R) h (M.smooth R *ᵥ u) ≤
        .ofReal (C * (R / r) ^ (C * gbar)) * M.cost r * .ofReal (R ^ (2 * M.α) * ∑ x, (1 + (r / R) ^ ((3 - M.α) / 2) * M.size R x h) * u x ^ 2)) ∧
      M.cost R ≤ .ofReal (C * (R / r) ^ (C * gbar)) * M.cost r ∧ M.cost r < ⊤

/-- **Lemma 16.9, The cost bounds the inverse mobility** (`l.obs.static`, line 6546). Paper: "There is an absolute constant `C` such that `ā_R(ℓ) ≤ C N_r` whenever `4s₀ ≤ r ≤ R ≤ R_max` and `0 < Cℓ ≤ r`."

Form: the first two conclusions say that the rate `κ` with `ℓ_R(κ) = ℓ` exists ("which exists by (e.obs.chi) if `C` is large", line 6551); so `ā_R(ℓ)` is the number of line 6278. -/
def InvMobilityLeCost.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ r R ℓ : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax → 0 < ℓ → C * ℓ ≤ r →
      0 < M.rateAt (.ofReal R) ℓ ∧ M.length (.ofReal R) (M.rateAt (.ofReal R) ℓ) = ℓ ∧ .ofReal (M.invMobAt (.ofReal R) ℓ) ≤ .ofReal C * M.cost r

end Phi44Eps
