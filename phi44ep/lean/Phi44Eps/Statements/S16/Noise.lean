module

public import Phi44Eps.Statements.S16.Identity

/-!
# The noise term and the variance along the observations (paper, Lemmas 16.6 and 16.7, lines 6385–6480)

**The layers.** `ρ_i = ρ e^{-i}`. The functions `f_i` and `ϑ_i` of e.obs.layers depend on `h_{ρ_i}` and `h_ρ`, because `η` is independent of the coarser observations given `h_{ρ_i}` (line 6383). So
`f_i = ∫ Y'_v dE_{ρ_i,h_{ρ_i}}` (`layerMean`) and `ϑ_i` is the variance of `Y'_v` under `E_{ρ_i,h_{ρ_i}}` (`layerVar`), for the function `Y'_v` of the base `(ρ, h_ρ)`.

**The means** over `(h_ρ, h_{ρ_{i-1}}, h_{ρ_i})` are iterated integrals: given `h_ρ = k` the law of `h_{ρ_{i-1}}` is `M.obsLaw ρ_{i-1} ρ k`, and given `h_{ρ_{i-1}} = k'` that of `h_{ρ_i}` is
`M.obsLaw ρ_i ρ_{i-1} k'`. For `i = 1` the first law is the unit mass at `k`, so `h_{ρ_0} = h_ρ`, as at line 6419.

**Infinite right sides.** The weights `w_i` are arbitrary, so the right side of e.obs.noise can be infinite. It is a number in `[0,∞]`, with integrals in `ℝ≥0∞`. A product `0 · ∞` in it is `0`; the inequality is
true with this convention, since `σ_i = 0` implies that `f_i = f_{i-1}` and `ϑ_i = 0`, and then the layer `i` contributes nothing.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-- `ρ_i = ρ e^{-i}` (line 6378). -/
def layerLength (ρ : ℝ) (i : ℕ) : ℝ := ρ * Real.exp (-(i : ℝ))

@[simp] theorem layerLength_zero (ρ : ℝ) : layerLength ρ 0 = ρ := by simp [layerLength]

theorem layerLength_succ (ρ : ℝ) (i : ℕ) : Real.exp 1 * layerLength ρ (i + 1) = layerLength ρ i := by
  rw [layerLength, layerLength, mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

namespace ObsModel

variable (M : ObsModel)

/-- `f_i = E_{R,h}[Y'_v | h_{ρ_i}, h_ρ]` (e.obs.layers, line 6380), as a function of `h_ρ = k` and `h_{ρ_i} = k'`; `Y'_v` belongs to the base `(ρ,k)`, the rate `κ'` and the vector `v k`. -/
def layerMean (ρ κ' : ℝ) (v : M.Fld → M.Fld) (i : ℕ) (k k' : M.Fld) : ℝ := ∫ η, M.fast (.ofReal ρ) k κ' (v k) η ∂M.etaLaw (.ofReal (layerLength ρ i)) k'

/-- `ϑ_i = Var(Y'_v | h_{ρ_i}, h_ρ)` (e.obs.layers, line 6380), as a function of `h_ρ = k` and `h_{ρ_i} = k'`. -/
def layerVar (ρ κ' : ℝ) (v : M.Fld → M.Fld) (i : ℕ) (k k' : M.Fld) : ℝ := Var[M.fast (.ofReal ρ) k κ' (v k); M.etaLaw (.ofReal (layerLength ρ i)) k']

/-- `E_{R,h}[w(h_ρ) ϑ_i] ∈ [0,∞]` for a weight `w ≥ 0`; for `w = 1` it is `E_{R,h}[ϑ_i]`. -/
def layerVarMean (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (κ' : ℝ) (v : M.Fld → M.Fld) (w : M.Fld → ℝ) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ k, .ofReal (w k) * ∫⁻ k', .ofReal (M.layerVar ρ κ' v i k k') ∂M.obsLaw (layerLength ρ i) (.ofReal ρ) k ∂M.obsLaw ρ R h

/-- `σ_i² = E_{R,h}[w_i ((f_i - f_{i-1})² + (ρ_i/ρ)^α ϑ_i)] ∈ [0,∞]` (line 6395) for `i ≥ 1` and the weight `w_i = w`, a function of `h_{ρ_i}`. -/
def layerSigmaSq (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (κ' : ℝ) (v : M.Fld → M.Fld) (w : M.Fld → ℝ) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ k, ∫⁻ k', ∫⁻ k'', .ofReal (w k'' * ((M.layerMean ρ κ' v i k k'' - M.layerMean ρ κ' v (i - 1) k k') ^ 2 + (layerLength ρ i / ρ) ^ M.α * M.layerVar ρ κ' v i k k''))
    ∂M.obsLaw (layerLength ρ i) (.ofReal (layerLength ρ (i - 1))) k' ∂M.obsLaw (layerLength ρ (i - 1)) (.ofReal ρ) k ∂M.obsLaw ρ R h

/-- `E_{R,h}[∇ψ | h_s = k]` for the gradient `V = ∇ψ`. -/
def condGrad (s : ℝ) (V : M.Fld → M.Fld) (k : M.Fld) : M.Fld := fun x => ∫ η, V η x ∂M.etaLaw (.ofReal s) k

/-- `E_{R,h}[w(h_s)⁻¹ |K_s^{1/2} E_{R,h}[∇ψ | h_s]|²] ∈ [0,∞]` (e.obs.noise, line 6389) for the gradient `V = ∇ψ`. -/
def weightedGradSq (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) (w : M.Fld → ℝ) (V : M.Fld → M.Fld) : ℝ≥0∞ :=
  ∫⁻ k, .ofReal ((w k)⁻¹ * sqNorm (M.smooth s *ᵥ M.condGrad s V k)) ∂M.obsLaw s R h

end ObsModel

/-- **Lemma 16.6, The noise term** (`l.obs.noise`, e.obs.noise, line 6389). Paper: "Let `ρ ≤ R_max`, let `ψ` be in the form domain of `𝒟_{R,h}`, and let `w_i = w_i(h_{ρ_i}) > 0` for `1 ≤ i ≤ i₀`. Then
`|E_{R,h}[Y'_v⟨ζ̂,∇ψ⟩]| ≤ C d_ρ^{1/2} ∑_{i=1}^{i₀} σ_i E_{R,h}[w_i⁻¹ |K_{ρ_i}^{1/2} E_{R,h}[∇ψ|h_{ρ_i}]|²]^{1/2} + (2 d_ρ E_{R,h}[ϑ_{i₀}] 𝒟_{R,h}(ψ))^{1/2}`,
where `σ_i² = E_{R,h}[w_i((f_i-f_{i-1})² + (ρ_i/ρ)^α ϑ_i)]`." The setting is that of Section 16.4, with `ρ_i = ρe^{-i}` for `0 ≤ i ≤ i₀` and `ρ_{i₀} ≥ 4s₀` (line 6378).

Form: the right side is in `[0,∞]` (module docstring); the weights are measurable. The left side is asserted to converge. -/
def NoiseTermBound.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → .ofReal ρ < R → ρ ≤ Rmax → ∀ κ' : ℝ, 0 < κ' → ∀ v : M.Fld → M.Fld, M.IsTestVector ρ R h v →
      ∀ (ψ : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient R h ψ V →
      ∀ i₀ : ℕ, 4 * M.s₀ ≤ layerLength ρ i₀ → ∀ w : ℕ → M.Fld → ℝ, (∀ i ∈ Finset.Icc 1 i₀, Measurable (w i) ∧ ∀ k, 0 < w i k) →
        M.TowerIntegrable ρ R h (M.noiseIntegrand ρ R h κ' v V) ∧
        ENNReal.ofReal |M.noiseTerm ρ R h κ' v V| ≤
          .ofReal (C * √(M.d ρ)) * ∑ i ∈ Finset.Icc 1 i₀, M.layerSigmaSq ρ R h κ' v (w i) i ^ (1 / 2 : ℝ) * M.weightedGradSq (layerLength ρ i) R h (w i) V ^ (1 / 2 : ℝ) +
          (.ofReal (2 * M.d ρ) * M.layerVarMean ρ R h κ' v (fun _ => 1) i₀ * .ofReal (M.energy R h V V)) ^ (1 / 2 : ℝ)

/-- **Lemma 16.6, The noise term, the numbers `σ_i`** (`l.obs.noise`, e.obs.sigma, line 6397). Paper: "If `w_i = ς_{ρ_i,x₀}(h_{ρ_i})^m` for `0 ≤ i ≤ i₀`, with a site `x₀` and `0 ≤ m ≤ 1`, then
`σ_i² ≤ C E_{R,h}[w₀ϑ_{i-1}]^{1/2} E_{R,h}[w₀ρ^α|v|²]^{1/2}`, `1 ≤ i ≤ i₀`."

Form: `m` is real and `C` does not depend on it. The right side is in `[0,∞]`; the last mean may be infinite. If one of the two means is zero, then `ϑ_{i-1} = 0` or `v = 0` almost surely, and `σ_i = 0`. -/
def NoiseTermWeights.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsLongBase R h → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → .ofReal ρ < R → ρ ≤ Rmax → ∀ κ' : ℝ, 0 < κ' → ∀ v : M.Fld → M.Fld, M.IsTestVector ρ R h v →
      ∀ i₀ : ℕ, 4 * M.s₀ ≤ layerLength ρ i₀ → ∀ (x₀ : TorusSite M.N) (m : ℝ), 0 ≤ m → m ≤ 1 → ∀ i ∈ Finset.Icc 1 i₀,
        M.layerSigmaSq ρ R h κ' v (fun k => M.size (layerLength ρ i) x₀ k ^ m) i ≤
          .ofReal C * M.layerVarMean ρ R h κ' v (fun k => M.size ρ x₀ k ^ m) (i - 1) ^ (1 / 2 : ℝ) *
            (∫⁻ k, .ofReal (M.size ρ x₀ k ^ m * (ρ ^ M.α * sqNorm (v k))) ∂M.obsLaw ρ R h) ^ (1 / 2 : ℝ)

/-- **The numbers `ϑ_i` decrease** (lines 6383, before Lemma 16.6). Paper: "The numbers `E_{R,h}[ϑ_i | h_ρ]` decrease in `i`, and by (e.obs.var) they are at most `Γ_{κ'}^{ρ,h_ρ}[v]`."

Form: for every base `(ρ,k)`; this is the statement at fixed `h_ρ = k`. The first statement is for two neighbouring layers. -/
def LayerVarianceMono.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (ρ κ' : ℝ) (v : M.Fld → M.Fld) (k : M.Fld), 0 < κ' → ∀ i : ℕ, 4 * M.s₀ ≤ layerLength ρ i →
    Integrable (M.layerVar ρ κ' v i k) (M.obsLaw (layerLength ρ i) (.ofReal ρ) k) ∧
    (∫ k', M.layerVar ρ κ' v i k k' ∂M.obsLaw (layerLength ρ i) (.ofReal ρ) k ≤ M.response (.ofReal ρ) k κ' (v k) (v k)) ∧
    (1 ≤ i → ∫ k', M.layerVar ρ κ' v i k k' ∂M.obsLaw (layerLength ρ i) (.ofReal ρ) k ≤ ∫ k', M.layerVar ρ κ' v (i - 1) k k' ∂M.obsLaw (layerLength ρ (i - 1)) (.ofReal ρ) k)

/-! ### Lemma 16.7 -/

/-- **Lemma 16.7, Variance along the observations** (`l.obs.variance`, line 6464). Paper: "Let `(R,h)` be a base, let `s₀ < r ≤ R` with `r < ∞`, and let `F ∈ L²(R,h)` be a function of `φ` and `η`. Then
`Var_{R,h}(F) = E_{R,h}[Var_{r,h_r}(F)] + ∫_r^R α d_t E_{R,h}[|K_t^{1/2} ∂E_{t,h_t}[F]|²] dt/t`."

Form: no constants, for all admissible data. `coarseLengths r R` is `[r,R]`, and `[r,∞)` for `R = ∞`. Integrability is asserted: of the conditional variance, of the squared gradient at every length, and of the function
of `t`. -/
def VarianceAlongObservations.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ r : ℝ, M.s₀ < r → .ofReal r ≤ R →
    ∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw R h) →
      let G : ℝ → M.Fld → ℝ := fun t k => sqNorm (M.smooth t *ᵥ M.meanGradPair (.ofReal t) F k)
      Integrable (fun k => Var[F; M.fieldEtaLaw (.ofReal r) k]) (M.obsLaw r R h) ∧
      (∀ t ∈ coarseLengths r R, Integrable (G t) (M.obsLaw t R h)) ∧
      IntegrableOn (fun t => M.α * M.d t * (∫ k, G t k ∂M.obsLaw t R h) / t) (coarseLengths r R) ∧
      Var[F; M.fieldEtaLaw R h] = ∫ k, Var[F; M.fieldEtaLaw (.ofReal r) k] ∂M.obsLaw r R h + ∫ t in coarseLengths r R, M.α * M.d t * (∫ k, G t k ∂M.obsLaw t R h) / t

/-- **Covariance along the observations** (line 6480, after Lemma 16.7). Paper: "By polarisation the same formula holds for the covariance of two functions." It is used at lines 7347 and 7404. -/
def CovarianceAlongObservations.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ r : ℝ, M.s₀ < r → .ofReal r ≤ R →
    ∀ F F' : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw R h) → MemLp F' 2 (M.fieldEtaLaw R h) →
      let G : ℝ → M.Fld → ℝ := fun t k => (M.smooth t *ᵥ M.meanGradPair (.ofReal t) F k) ⬝ᵥ (M.smooth t *ᵥ M.meanGradPair (.ofReal t) F' k)
      Integrable (fun k => cov[F, F'; M.fieldEtaLaw (.ofReal r) k]) (M.obsLaw r R h) ∧
      (∀ t ∈ coarseLengths r R, Integrable (G t) (M.obsLaw t R h)) ∧
      IntegrableOn (fun t => M.α * M.d t * (∫ k, G t k ∂M.obsLaw t R h) / t) (coarseLengths r R) ∧
      cov[F, F'; M.fieldEtaLaw R h] = ∫ k, cov[F, F'; M.fieldEtaLaw (.ofReal r) k] ∂M.obsLaw r R h +
        ∫ t in coarseLengths r R, M.α * M.d t * (∫ k, G t k ∂M.obsLaw t R h) / t

end Phi44Eps
