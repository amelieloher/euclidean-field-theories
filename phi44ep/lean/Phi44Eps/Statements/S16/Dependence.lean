module

public import Phi44Eps.Defs.S16.Response

/-!
# How the response depends on the observation; the fast part below its length (paper, Lemmas 16.12, 16.13, Proposition 16.14, lines 6639–6798)

`Γ̃_κ^{ρ,h} = M.smoothResponse ρ h κ`, `Γ̄_κ^{ρ,h}(x) = M.rowResponse ρ h κ x`, `Θ_x(h,h') = M.obsDist c₁ ρ x h h'`, `e_ρ = decayWeight c₁ ρ`. The constants do not depend on `κ`, so the bounds hold for all `κ > 0`
uniformly.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-- **Lemma 16.12, Dependence on the observation, the kernel** (`l.obs.cont`, e.obs.gammabound and e.obs.cont, line 6663). Paper: "Let `4s₀ ≤ ρ ≤ s ≤ R_max`. For all `κ > 0`, all functions `h,h'` on `𝕋_n` and
all `x,y`, `0 ≤ Γ̃_κ^{ρ,h}(x,y) ≤ C ρ^{α-3} e_ρ(x-y)` and `∑_z |Γ̃_κ^{ρ,h} - Γ̃_κ^{ρ,h'}|(x,z) e_ρ(x-z)^{-1/4} ≤ C ρ^α Θ_x(h,h')^{1/6}`." -/
def ResponseDependence.partKernel.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ Rmax → ∀ κ : ℝ, 0 < κ → ∀ h h' : M.Fld,
      (∀ x y, M.smoothResponse ρ h κ x y ∈ Set.Icc 0 (C * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y))) ∧
      ∀ x, ∑ z, |M.smoothResponse ρ h κ x z - M.smoothResponse ρ h' κ x z| * decayWeight c₁ ρ (x - z) ^ (-(1 / 4) : ℝ) ≤ C * ρ ^ M.α * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ)

/-- **Lemma 16.12, Dependence on the observation, a source is forgotten** (`l.obs.cont`, e.obs.forget, line 6666). Paper: "If a function `F` satisfies `|F(h) - F(h')| ≤ ρ^α Θ_x(h,h')^{1/6}` for all `h,h'`, then for
all `k,k'`, `|E_{s,k}[F(h_ρ)] - E_{s,k'}[F(h_ρ)]| ≤ C ρ^α [(ρ/s)^{(3-α)/2} ς_{s,x}(k-k')]^{1/6}`."

Form: the site `x` is the same in the hypothesis and in the bound. Such an `F` is continuous; the means are asserted to converge. -/
def ResponseDependence.partForget.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    ∀ ρ s : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ Rmax → ∀ (x : TorusSite M.N) (F : M.Fld → ℝ), (∀ h h', |F h - F h'| ≤ ρ ^ M.α * M.obsDist c₁ ρ x h h' ^ (1 / 6 : ℝ)) →
      (∀ k, Integrable F (M.obsLaw ρ (.ofReal s) k)) ∧
      ∀ k k', |∫ q, F q ∂M.obsLaw ρ (.ofReal s) k - ∫ q, F q ∂M.obsLaw ρ (.ofReal s) k'| ≤ C * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k')) ^ (1 / 6 : ℝ)

/-- **The mean kernel forgets a source** (line 6703, after the proof of Lemma 16.12). Paper: "By (e.obs.cont) and (e.obs.thetabound) the same bound holds for the kernel itself: the sum
`∑_y |E_{s,k}[Γ̃_κ^{ρ,h_ρ}(x,y)] - E_{s,k'}[Γ̃_κ^{ρ,h_ρ}(x,y)]| e_ρ(x-y)^{-1/4}` is at most the right side of (e.obs.forget)." It is used at line 7245. -/
def ResponseDependence.partForgetKernel.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    ∀ ρ s : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ Rmax → ∀ κ : ℝ, 0 < κ →
      (∀ k x y, Integrable (fun q => M.smoothResponse ρ q κ x y) (M.obsLaw ρ (.ofReal s) k)) ∧
      ∀ k k' x, ∑ y, |∫ q, M.smoothResponse ρ q κ x y ∂M.obsLaw ρ (.ofReal s) k - ∫ q, M.smoothResponse ρ q κ x y ∂M.obsLaw ρ (.ofReal s) k'| *
        decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ) ≤ C * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x (k - k')) ^ (1 / 6 : ℝ)

/-- **Lemma 16.13, Averages of the kernel** (`l.obs.avg`, line 6712). Paper: "Let `4s₀ ≤ ρ ≤ s ≤ R ≤ R_max`, let `κ > 0` and `ℓ = ℓ_R(κ)`. For every function `k` and every `x`,
`E_{s,k}[Γ̄_κ^{ρ,h_ρ}(x)] ≤ ℓ^α + C ρ^α [(ρ/s)^{(3-α)/2} ς_{s,x}(k)]^{1/6}`." -/
def ResponseRowAverage.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ ρ s R : ℝ, 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ R → R ≤ Rmax → ∀ κ : ℝ, 0 < κ → ∀ (k : M.Fld) (x : TorusSite M.N),
      Integrable (fun q => M.rowResponse ρ q κ x) (M.obsLaw ρ (.ofReal s) k) ∧
      ∫ q, M.rowResponse ρ q κ x ∂M.obsLaw ρ (.ofReal s) k ≤
        M.length (.ofReal R) κ ^ M.α + C * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2) * M.size s x k) ^ (1 / 6 : ℝ)

/-- **Proposition 16.14, The fast part below its length** (`p.obs.slow`, line 6734). Paper: "Let `4s₀ ≤ ℓ ≤ ρ ≤ R_max`, `a ≥ 1`, `𝒩 ≥ 1` and `κ = 1/(aℓ^α)`, and suppose that `N_r ≤ 𝒩a` for `4s₀ ≤ r ≤ ℓ`. Let `h` and `u`
be functions on `𝕋_n`, let `v = K_ρ^{1/2}u`, and let `Y_v` be the function (e.obs.resolvent) for the base `(ρ,h)` and the rate `κ`. For `4s₀ ≤ s ≤ ℓ`,
`E_{ρ,h}[Var_{s,h_s}(Y_v)] ≤ C 𝒩^{1/2} (ρ/ℓ)^C (s/ℓ)^{α/4} ρ^α ∑_z ς_{ρ,z}(h)^{1/2} u(z)²`."

Form: one constant for the factor and the exponent. The conditional variance is asserted to be integrable. -/
def FastPartShort.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ ℓ ρ a 𝒩 : ℝ, 4 * M.s₀ ≤ ℓ → ℓ ≤ ρ → ρ ≤ Rmax → 1 ≤ a → 1 ≤ 𝒩 → (∀ r : ℝ, 4 * M.s₀ ≤ r → r ≤ ℓ → M.cost r ≤ .ofReal (𝒩 * a)) →
      ∀ (h u : M.Fld) (s : ℝ), 4 * M.s₀ ≤ s → s ≤ ℓ →
        let Y : M.Fld → ℝ := M.fast (.ofReal ρ) h (1 / (a * ℓ ^ M.α)) (M.smooth ρ *ᵥ u)
        Integrable (fun k => Var[Y; M.etaLaw (.ofReal s) k]) (M.obsLaw s (.ofReal ρ) h) ∧
        ∫ k, Var[Y; M.etaLaw (.ofReal s) k] ∂M.obsLaw s (.ofReal ρ) h ≤
          C * √𝒩 * (ρ / ℓ) ^ C * (s / ℓ) ^ (M.α / 4) * ρ ^ M.α * ∑ z, √(M.size ρ z h) * u z ^ 2

end Phi44Eps
