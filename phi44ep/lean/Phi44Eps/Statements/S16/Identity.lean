module

public import Phi44Eps.Defs.S16.Response

/-!
# Order, the two-scale identity, freezing (paper, Lemma 16.3, Proposition 16.4, Corollary 16.5, lines 6199–6374)

These statements contain no constants, and hold for all `M.IsAdmissible`. The base `(R,h)` has `4s₀ ≤ R ≤ ∞`.

The functions `U_b`, `∇U_b` of the base `(R,h)` are given up to null sets of `M.etaLaw R h`. For almost every `h_ρ = k` the law `M.etaLaw (.ofReal ρ) k` is absolutely continuous with respect to
`M.etaLaw R h` (both have positive densities), so the integrals of these functions under the conditional laws do not depend on the choice.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-! ### Lemma 16.3 -/

/-- **Lemma 16.3(i), Order and freezing: signs** (`l.obs.response`, line 6203). Paper: "Let `(R,h)` be a base with `R ≥ 4s₀`. (i) If `b ≥ 0`, then `∇U_b ≥ 0` and `J_b ≥ 0`, and for every increasing
`F ∈ L²` the covariances of `U_b` and of `Y_b` with `F` lie between `0` and `cov_{R,h}(X_b,F)`. Hence `0 ≤ Γ_κ^{R,h}(x,y) ≤ cov_{R,h}(X_x,X_y)`."

Form: `F` is a function of `η`, increasing up to a null set. That `U_b` is itself increasing up to a null set is the first step of the proof (line 6212), and is used later (lines 6622, 6791, 7032); it is
stated here. It is equivalent to `∇U_b ≥ 0`. -/
def ObsOrder.partSigns.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ κ : ℝ, 0 < κ →
    (∀ b : M.Fld, 0 ≤ b →
      AEMonotone (M.etaLaw R h) (M.slow R h κ b) ∧ (∀ᵐ η ∂M.etaLaw R h, 0 ≤ M.slowGrad R h κ b η ∧ 0 ≤ M.flux R h κ b η) ∧
      ∀ F : M.Fld → ℝ, MemLp F 2 (M.etaLaw R h) → AEMonotone (M.etaLaw R h) F →
        cov[M.slow R h κ b, F; M.etaLaw R h] ∈ Set.Icc 0 (cov[M.obs b, F; M.etaLaw R h]) ∧
        cov[M.fast R h κ b, F; M.etaLaw R h] ∈ Set.Icc 0 (cov[M.obs b, F; M.etaLaw R h])) ∧
    ∀ x y, M.responseMat R h κ x y ∈ Set.Icc 0 (cov[M.obs (Pi.single x 1), M.obs (Pi.single y 1); M.etaLaw R h])

/-- **Lemma 16.3(ii), Order and freezing: conditional covariances** (`l.obs.response`, line 6204). Paper: "If `F, F' ∈ L²` are increasing and `s₀ < s ≤ R`, then
`0 ≤ E_{R,h}[cov_{s,h_s}(F,F')] ≤ cov_{R,h}(F,F')`."

Form: `F`, `F'` are functions of `η`, increasing up to a null set, and `s < ∞`. The conditional covariance is asserted to be integrable. -/
def ObsOrder.partConditional.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ s : ℝ, M.s₀ < s → .ofReal s ≤ R → ∀ F F' : M.Fld → ℝ,
    MemLp F 2 (M.etaLaw R h) → MemLp F' 2 (M.etaLaw R h) → AEMonotone (M.etaLaw R h) F → AEMonotone (M.etaLaw R h) F' →
      Integrable (fun k => cov[F, F'; M.etaLaw (.ofReal s) k]) (M.obsLaw s R h) ∧
      ∫ k, cov[F, F'; M.etaLaw (.ofReal s) k] ∂M.obsLaw s R h ∈ Set.Icc 0 (cov[F, F'; M.etaLaw R h])

/-- **Lemma 16.3(iii), Order and freezing: the response decreases if an observation is known** (`l.obs.response`, line 6205). Paper: "If `4s₀ ≤ ρ ≤ R` and `ρ < ∞`, then
`E_{R,h}[Γ_κ^{ρ,h_ρ}[b]] ≤ Γ_κ^{R,h}[b]` for every `b`, and `E_{R,h}[𝒟_{ρ,h_ρ}(F)] ≤ 𝒟_{R,h}(F)` for every `F` in the form domain."

Form: the second statement contains that `F` lies in the form domain of `(ρ,h_ρ)` for almost every `h_ρ`, with the same gradient; the paper uses this without comment. All means are finite. -/
def ObsOrder.partFreezing.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → .ofReal ρ ≤ R →
    (∀ κ : ℝ, 0 < κ → ∀ b : M.Fld,
      Integrable (fun k => M.response (.ofReal ρ) k κ b b) (M.obsLaw ρ R h) ∧
      ∫ k, M.response (.ofReal ρ) k κ b b ∂M.obsLaw ρ R h ≤ M.response R h κ b b) ∧
    ∀ (F : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient R h F V →
      (∀ᵐ k ∂M.obsLaw ρ R h, M.HasGradient (.ofReal ρ) k F V) ∧
      Integrable (fun k => M.energy (.ofReal ρ) k V V) (M.obsLaw ρ R h) ∧
      ∫ k, M.energy (.ofReal ρ) k V V ∂M.obsLaw ρ R h ≤ M.energy R h V V

/-! ### Proposition 16.4 -/

namespace ObsModel

variable (M : ObsModel)

/-- The integrand `Y'_v ⟨ζ̂, ∇ψ⟩` of the noise term, as a function of `h_ρ = k` and `η`, for a gradient `V = ∇ψ`. Here `Y'_v` belongs to the base `(ρ,k)`, the rate `κ'` and the vector `v k`. -/
def noiseIntegrand (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (κ' : ℝ) (v : M.Fld → M.Fld) (V : M.Fld → M.Fld) (k η : M.Fld) : ℝ :=
  M.fast (.ofReal ρ) k κ' (v k) η * (M.hatNoise ρ R h k η ⬝ᵥ V η)

/-- `I_noise = E_{R,h}[Y'_v ⟨ζ̂, ∇U_b⟩]` (e.obs.terms, line 6319) for `V = ∇U_b`, and the left side of e.obs.noise for `V = ∇ψ`. -/
def noiseTerm (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (κ' : ℝ) (v : M.Fld → M.Fld) (V : M.Fld → M.Fld) : ℝ := M.towerMean ρ R h (M.noiseIntegrand ρ R h κ' v V)

/-- The integrand `θ⁻¹ ⟨∇U'_v, D_{ρ,R} ∇U_b⟩` of the mobility term. -/
def mobIntegrand (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (κ κ' : ℝ) (v : M.Fld → M.Fld) (b k η : M.Fld) : ℝ :=
  M.θ⁻¹ * (M.slowGrad (.ofReal ρ) k κ' (v k) η ⬝ᵥ (M.window ρ R *ᵥ M.slowGrad R h κ b η))

/-- `I_mob = θ⁻¹ E_{R,h}[⟨∇U'_v, D_{ρ,R} ∇U_b⟩]` (e.obs.terms, line 6319). -/
def mobTerm (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (κ κ' : ℝ) (v : M.Fld → M.Fld) (b : M.Fld) : ℝ := M.towerMean ρ R h (M.mobIntegrand ρ R h κ κ' v b)

/-- The vector `v = v(h_ρ)` of Section 16.4 (line 6303): measurable, with `E_{R,h}[|v|²] < ∞`. -/
structure IsTestVector (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (v : M.Fld → M.Fld) : Prop where
  measurable : Measurable v
  integrable : Integrable (fun k => sqNorm (v k)) (M.obsLaw ρ R h)

/-- A constant vector is a test vector. -/
theorem isTestVector_const {ρ : ℝ} {R : ℝ≥0∞} {h : M.Fld} [IsFiniteMeasure (M.obsLaw ρ R h)] (v : M.Fld) : M.IsTestVector ρ R h fun _ => v :=
  ⟨measurable_const, integrable_const _⟩

end ObsModel

/-- **Proposition 16.4, Two-scale identity** (`p.obs.identity`, line 6311). Paper: "In this subsection `(R,h)` is a base with `4s₀ ≤ R ≤ ∞`, and `4s₀ ≤ ρ < R`. Let `κ,κ' > 0` be two rates and let
`b : 𝕋_n → ℝ`. The functions `U_b` and `J_b` belong to the base `(R,h)` and the rate `κ`. We test the flux with a measurable vector `v = v(h_ρ)` such that `E_{R,h}[|v|²] < ∞`. Let `U'_v` and `Y'_v` be the
functions of the base `(ρ,h_ρ)`, for the rate `κ'` and the vector `v(h_ρ)`. […] In this setting
`E_{R,h}[⟨v,J_b⟩] = κ E_{R,h}[Γ_{κ'}^{ρ,h_ρ}(v,b)] + (1 - κ/κ') E_{R,h}[𝒟_{ρ,h_ρ}(U'_v,U_b)] + I_mob - I_noise`, where `I_noise = E_{R,h}[Y'_v ⟨ζ̂,∇U_b⟩]`,
`I_mob = θ⁻¹ E_{R,h}[⟨∇U'_v, D_{ρ,R}∇U_b⟩]`, `|I_mob| ≤ 2(s₀/ρ)^α E_{R,h}[𝒟_{ρ,h_ρ}(U'_v)]^{1/2} 𝒟_{R,h}(U_b)^{1/2}`."

Form: every mean over `(h_ρ, η)` is `towerMean`, and all integrals are asserted to converge ("The terms in (e.obs.terms) are finite", line 6355). `𝒟_{ρ,h_ρ}(U'_v,U_b)` is formed with the gradient `∇U_b` of the
base `(R,h)`; by `ObsOrder.partFreezing` it is the gradient for `(ρ,h_ρ)` too. -/
def TwoScaleIdentity.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → .ofReal ρ < R →
    ∀ κ κ' : ℝ, 0 < κ → 0 < κ' → ∀ (b : M.Fld) (v : M.Fld → M.Fld), M.IsTestVector ρ R h v →
      let fluxTerm : M.Fld → M.Fld → ℝ := fun k η => v k ⬝ᵥ M.flux R h κ b η
      let respTerm : M.Fld → ℝ := fun k => M.response (.ofReal ρ) k κ' (v k) b
      let crossTerm : M.Fld → ℝ := fun k => M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad R h κ b)
      let energyTerm : M.Fld → ℝ := fun k => M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad (.ofReal ρ) k κ' (v k))
      M.TowerIntegrable ρ R h fluxTerm ∧ Integrable respTerm (M.obsLaw ρ R h) ∧ Integrable crossTerm (M.obsLaw ρ R h) ∧ Integrable energyTerm (M.obsLaw ρ R h) ∧
      M.TowerIntegrable ρ R h (M.noiseIntegrand ρ R h κ' v (M.slowGrad R h κ b)) ∧ M.TowerIntegrable ρ R h (M.mobIntegrand ρ R h κ κ' v b) ∧
      M.towerMean ρ R h fluxTerm = κ * (∫ k, respTerm k ∂M.obsLaw ρ R h) + (1 - κ / κ') * (∫ k, crossTerm k ∂M.obsLaw ρ R h) +
        M.mobTerm ρ R h κ κ' v b - M.noiseTerm ρ R h κ' v (M.slowGrad R h κ b) ∧
      |M.mobTerm ρ R h κ κ' v b| ≤ 2 * (M.s₀ / ρ) ^ M.α * √(∫ k, energyTerm k ∂M.obsLaw ρ R h) * √(M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b))

/-! ### Corollary 16.5 -/

/-- **Corollary 16.5, Freezing the observation** (`c.obs.freeze`, line 6361). Paper: "For every vector `v` that does not depend on `h_ρ`, and with `κ' = κ`,
`0 ≤ Γ_κ^{R,h}[v] - E_{R,h}[Γ_κ^{ρ,h_ρ}[v]] ≤ [(2d_ρ/κ)^{1/2} + 2(s₀/ρ)^α] Γ_κ^{R,h}[v]`."

Form: the setting is that of Section 16.4: a base with `4s₀ ≤ R ≤ ∞`, and `4s₀ ≤ ρ < R`. -/
def FreezeObservation.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → .ofReal ρ < R → ∀ κ : ℝ, 0 < κ → ∀ v : M.Fld,
    Integrable (fun k => M.response (.ofReal ρ) k κ v v) (M.obsLaw ρ R h) ∧
    0 ≤ M.response R h κ v v - ∫ k, M.response (.ofReal ρ) k κ v v ∂M.obsLaw ρ R h ∧
    M.response R h κ v v - ∫ k, M.response (.ofReal ρ) k κ v v ∂M.obsLaw ρ R h ≤ (√(2 * M.d ρ / κ) + 2 * (M.s₀ / ρ) ^ M.α) * M.response R h κ v v

end Phi44Eps
