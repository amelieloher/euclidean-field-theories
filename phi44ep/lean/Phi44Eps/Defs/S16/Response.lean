module

public import Phi44Eps.Defs.S16.Setting
public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Moments.Variance

/-!
# The diffusion of the observation, its response, the cost, lengths and mobilities (paper, Sections 16.2, 16.3, 16.5, 16.7)

Used by Sections 16, 17, 18 and Appendix A. Everything is a literal definition for the law `M.etaLaw R h` of `η` under `E_{R,h}` (paper, lines 6126–6282, 6446–6460, 6639–6656).

**The diffusion.** `P1b/FiniteDiffusion` treats a reversible diffusion with the energy `∫ |B ∂F|² dμ`. Here `μ = M.etaLaw R h` and `B = M.energyRoot R = θ Σ_R^{1/2}`, so that
`|B ∂F|² = ⟨∇F, Σ_R ∇F⟩` with `∇ = θ ∂_η` (e.obs.form). The operator `𝓛_{R,h}` is the generator of this form.

**Functions and gradients.** An element of the form domain is a function `F` of `η` in `L²`, together with its gradient `∇F`. Both are given only almost everywhere.
* `M.HasGradient R h F V`: `F` lies in the form domain of `(R,h)` and `∇F = V` almost everywhere. For given `F` the gradient `V` is determined almost everywhere, since the form is closed
  (`GradientUnique.Stmt` in `S16/DiffusionFacts`). The paper's `𝒟_{R,h}(F, F')` is `M.energy R h V V'` with the gradients `V`, `V'`.
* `M.slow`, `M.slowGrad`, `M.fast`, `M.fastGrad`, `M.flux` are `U_b`, `∇U_b`, `Y_b`, `∇Y_b = b - ∇U_b`, `J_b`, for the rate `κ`. `U_b` is `κ(κ - 𝓛)⁻¹` applied to the centred `X_b`, and
  `∇U_b` is read off from the same orthogonal projection. These functions are fixed representatives of classes of functions; all statements are about integrals or hold almost everywhere.

**Increasing functions** of `η` are functions that agree almost everywhere with a monotone function (`AEMonotone`); for elements of `L²` nothing else makes sense.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44Eps

/-- `F` is an increasing function up to a null set of `μ`. -/
def AEMonotone {X : Type*} (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℝ) : Prop := ∃ G : (X → ℝ) → ℝ, Monotone G ∧ F =ᵐ[μ] G

/-- The class of `F` in `L²(μ)`. It is `0` if `F` is not in `L²(μ)`; it is used for `X_b`, which has all moments. -/
def toL2 {E : Type*} [MeasurableSpace E] (μ : Measure E) (F : E → ℝ) : Lp ℝ 2 μ :=
  open Classical in if h : MemLp F 2 μ then h.toLp F else 0

namespace ObsModel

variable (M : ObsModel)

/-! ### The form -/

/-- `Σ_R^{1/2}`, the positive root of the mobility. -/
def mobilityRoot (R : ℝ≥0∞) : M.Mat := CFC.sqrt (M.mobility R)

/-- The matrix `B = θ Σ_R^{1/2}` for which `|B ∂_η F|² = ⟨∇F, Σ_R ∇F⟩` (e.obs.form, line 6131). -/
def energyRoot (R : ℝ≥0∞) : M.Mat := M.θ • M.mobilityRoot R

/-- `F` is in the form domain of `𝒟_{R,h}` (line 6144) and `∇F = V`, where `∇ = θ ∂_η`. The form domain is the closure of the smooth functions with compact support in the norm
`(E_{R,h}[f²] + 𝒟_{R,h}(f))^{1/2}`. Since `Σ_R` is positive definite, this is the closure for `E[f²] + E[|∂f|²]`, which is `InFormDomain`. -/
def HasGradient (R : ℝ≥0∞) (h : M.Fld) (F : M.Fld → ℝ) (V : M.Fld → M.Fld) : Prop :=
  ∃ (f : Lp ℝ 2 (M.etaLaw R h)) (W : Lp (EuclideanSpace ℝ (TorusSite M.N)) 2 (M.etaLaw R h)),
    f =ᵐ[M.etaLaw R h] F ∧ (W =ᵐ[M.etaLaw R h] fun η => WithLp.toLp 2 (M.θ⁻¹ • V η)) ∧ InFormDomain (M.etaLaw R h) f W

/-- `𝒟_{R,h}(F, F') = E_{R,h}[⟨∇F, Σ_R ∇F'⟩]` (e.obs.form, line 6131) for the gradients `V = ∇F`, `W = ∇F'`. -/
def energy (R : ℝ≥0∞) (h : M.Fld) (V W : M.Fld → M.Fld) : ℝ := ∫ η, V η ⬝ᵥ (M.mobility R *ᵥ W η) ∂M.etaLaw R h

/-! ### Slow part, fast part, flux, response -/

/-- The pair `(U_b, κ^{-1/2} Σ_R^{1/2} ∇U_b)`: the orthogonal projection of `(X_b - E[X_b], 0)` on the closed graph of `κ^{-1/2} Σ_R^{1/2} ∇`. Its first component is
`κ(κ - 𝓛)⁻¹(X_b - E[X_b])` (`slow_eq_resolvent`). -/
def slowPair (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : GraphSpace (M.etaLaw R h) :=
  (formGraph (M.energyRoot R) (M.etaLaw R h) κ).starProjection (WithLp.toLp 2 (toL2 (M.etaLaw R h) (M.centred R h b), 0))

/-- The slow part `U_b = κ(κ - 𝓛_{R,h})⁻¹(X_b - E_{R,h}[X_b])` (e.obs.resolvent, line 6152). -/
def slow (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) : ℝ := (M.slowPair R h κ b).fst η

/-- The gradient `∇U_b`. -/
def slowGrad (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) : M.Fld := √κ • ((M.mobilityRoot R)⁻¹ *ᵥ ((M.slowPair R h κ b).snd η).ofLp)

/-- The fast part `Y_b = X_b - E_{R,h}[X_b] - U_b` (e.obs.resolvent, line 6152). -/
def fast (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) : ℝ := M.centred R h b η - M.slow R h κ b η

/-- The gradient `∇Y_b = b - ∇U_b`. -/
def fastGrad (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) : M.Fld := b - M.slowGrad R h κ b η

/-- The flux `J_b = Σ_R ∇U_b` (e.obs.resolvent, line 6152). -/
def flux (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) : M.Fld := M.mobility R *ᵥ M.slowGrad R h κ b η

/-- The response `Γ_κ^{R,h}(b, b') = E_{R,h}[(X_b - E_{R,h}[X_b]) Y_{b'}]` (e.obs.kernel, line 6160). The paper's `Γ_κ^{R,h}[b]` is `M.response R h κ b b`. -/
def response (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b b' : M.Fld) : ℝ := ∫ η, M.centred R h b η * M.fast R h κ b' η ∂M.etaLaw R h

/-- The response kernel `Γ_κ^{R,h}(x, y) = Γ_κ^{R,h}(δ_x, δ_y)` as a matrix (line 6163). -/
def responseMat (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) : M.Mat := fun x y => M.response R h κ (Pi.single x 1) (Pi.single y 1)

/-! ### The derivative in the observation, the cost -/

/-- `∂ E_{R,h}[F]`, the gradient in `h` of the mean of a function `F` of `η` (e.obs.deriv, line 6225): the vector of the partial derivatives. That the mean is differentiable is asserted where it is
used (`MeanDerivative.Stmt`). -/
def meanGrad (R : ℝ≥0∞) (F : M.Fld → ℝ) (h : M.Fld) : M.Fld := spinGradient (fun k => ∫ η, F η ∂M.etaLaw R k) h

/-- `∂ E_{R,h}[F]` for a function `F` of the pair `(φ, η)` (lines 6228, 6465). -/
def meanGradPair (R : ℝ≥0∞) (F : M.Fld × M.Fld → ℝ) (h : M.Fld) : M.Fld := spinGradient (fun k => ∫ p, F p ∂M.fieldEtaLaw R k) h

/-- The cost `T_{R,h}(u) = sup_F ⟨u, ∂E_{R,h}[F]⟩² / 𝒟_{R,h}(F) ∈ [0,∞]` (e.obs.cost, line 6246), over all `F` in the form domain with `𝒟_{R,h}(F) > 0`. -/
def costOf (R : ℝ≥0∞) (h u : M.Fld) : ℝ≥0∞ :=
  ⨆ (F : M.Fld → ℝ) (V : M.Fld → M.Fld) (_ : M.HasGradient R h F V) (_ : 0 < M.energy R h V V),
    ENNReal.ofReal ((u ⬝ᵥ M.meanGrad R F h) ^ 2 / M.energy R h V V)

/-- The weighted square `∑ₓ ς_{r,x}(h) u(x)²` in e.obs.N. It is positive for `u ≠ 0`. -/
def sizeNormSq (r : ℝ) (h u : M.Fld) : ℝ := ∑ x, M.size r x h * u x ^ 2

/-- The worst-case cost `N_r = sup_{h, u ≠ 0} T_{r,h}(K_r^{1/2} u) / (r^{2α} ∑ₓ ς_{r,x}(h) u(x)²) ∈ [0,∞]` (e.obs.N, line 6451). -/
def cost (r : ℝ) : ℝ≥0∞ :=
  ⨆ (h : M.Fld) (u : M.Fld) (_ : u ≠ 0), M.costOf (.ofReal r) h (M.smooth r *ᵥ u) / ENNReal.ofReal (r ^ (2 * M.α) * M.sizeNormSq r h u)

/-! ### Lengths and inverse mobilities -/

/-- The response `κ ↦ Γ_κ^{R,0}[v₀]` of the zero wave `v₀ = |𝕋_n|^{-1/2}`. -/
def zeroResponse (R : ℝ≥0∞) (κ : ℝ) : ℝ := M.response R 0 κ (zeroWave M.N) (zeroWave M.N)

/-- The length `ℓ_R(κ) = Γ_κ^{R,0}[v₀]^{1/α}` of the rate `κ` (e.obs.wave, line 6260). -/
def length (R : ℝ≥0∞) (κ : ℝ) : ℝ := responseLength M.ε (M.zeroResponse R) κ

/-- The annealed inverse mobility `a_R(κ) = 1/(κ ℓ_R(κ)^α)` (e.obs.wave, line 6260). -/
def invMob (R : ℝ≥0∞) (κ : ℝ) : ℝ := responseInvMobility (M.zeroResponse R) κ

/-- The slope `δ_R(κ) = E_R[Y_{v₀}²]/Γ_κ^{R,0}[v₀]` (e.obs.wave, line 6260). -/
def slope (R : ℝ≥0∞) (κ : ℝ) : ℝ := (∫ η, M.fast R 0 κ (zeroWave M.N) η ^ 2 ∂M.etaLaw R 0) / M.zeroResponse R κ

/-- The rate `κ` with `ℓ_R(κ) = ℓ` (line 6278), for `0 < ℓ < Var_R(X_{v₀})^{1/α}`. As `ℓ_R` is continuous and strictly decreasing on `(0,∞)` with these values, it is the infimum of the rates
with `ℓ_R(κ) ≤ ℓ`: `LengthBijection.Stmt`. -/
def rateAt (R : ℝ≥0∞) (ℓ : ℝ) : ℝ := sInf {κ : ℝ | 0 < κ ∧ M.length R κ ≤ ℓ}

/-- `ā_R(ℓ) = a_R(κ)` for the rate with `ℓ_R(κ) = ℓ` (line 6278). -/
def invMobAt (R : ℝ≥0∞) (ℓ : ℝ) : ℝ := M.invMob R (M.rateAt R ℓ)

/-! ### The smoothed response kernel -/

/-- The smoothed response kernel `Γ̃_κ^{ρ,h} = K_ρ^{1/2} Γ_κ^{ρ,h} K_ρ^{1/2}` (e.obs.tilde, line 6644). -/
def smoothResponse (ρ : ℝ) (h : M.Fld) (κ : ℝ) : M.Mat := M.smooth ρ * M.responseMat (.ofReal ρ) h κ * M.smooth ρ

/-- The row sum `Γ̄_κ^{ρ,h}(x) = ∑_y Γ̃_κ^{ρ,h}(x,y)` (e.obs.tilde, line 6644). -/
def rowResponse (ρ : ℝ) (h : M.Fld) (κ : ℝ) (x : TorusSite M.N) : ℝ := ∑ y, M.smoothResponse ρ h κ x y

/-- `Θ_x(h,h') = ρ^{-(3-α)/2} ∑_z e_ρ(x-z) |h(z) - h'(z)|` with `e_ρ(x) = e^{-c₁|x|/ρ}` (e.obs.tilde, line 6644). -/
def obsDist (c₁ ρ : ℝ) (x : TorusSite M.N) (h h' : M.Fld) : ℝ :=
  ρ ^ (-((3 - M.α) / 2)) * ∑ z, decayWeight c₁ ρ (x - z) * |h z - h' z|

/-! ### Checks -/

/-- `U_b` is the resolvent of the diffusion of `P1b/FiniteDiffusion` applied to the centred observable. -/
theorem slow_eq_resolvent (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) :
    M.slow R h κ b η = diffusionResolvent (M.energyRoot R) (M.etaLaw R h) κ (toL2 (M.etaLaw R h) (M.centred R h b)) η := rfl

theorem slow_add_fast (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) : M.slow R h κ b η + M.fast R h κ b η = M.centred R h b η := by
  simp [fast]

theorem slowGrad_add_fastGrad (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b η : M.Fld) : M.slowGrad R h κ b η + M.fastGrad R h κ b η = b := by
  simp [fastGrad]

/-- The definition of `ā_R(ℓ)`, written out: `1/(κ Γ_κ[v₀])` at the rate `κ` of the length `ℓ`. -/
theorem invMobAt_eq (R : ℝ≥0∞) (ℓ : ℝ) : M.invMobAt R ℓ = (M.rateAt R ℓ * M.zeroResponse R (M.rateAt R ℓ))⁻¹ := rfl

theorem sizeNormSq_pos {r : ℝ} (hr : 0 ≤ r) (h : M.Fld) {u : M.Fld} (hu : u ≠ 0) : 0 < M.sizeNormSq r h u := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
  refine Finset.sum_pos' (fun y _ => mul_nonneg (zero_le_one.trans (one_le_obsSize hr y h)) (sq_nonneg _)) ⟨x, Finset.mem_univ x, ?_⟩
  exact mul_pos (zero_lt_one.trans_le (one_le_obsSize hr x h)) (sq_pos_of_ne_zero hx)

/-- The cost of a functional bounds the cost of every function of the form domain: the definition of `T` in the form in which it is used. -/
theorem le_costOf {R : ℝ≥0∞} {h u : M.Fld} {F : M.Fld → ℝ} {V : M.Fld → M.Fld} (hF : M.HasGradient R h F V) (hV : 0 < M.energy R h V V) :
    ENNReal.ofReal ((u ⬝ᵥ M.meanGrad R F h) ^ 2 / M.energy R h V V) ≤ M.costOf R h u :=
  le_iSup₂_of_le F V (le_iSup₂_of_le hF hV le_rfl)

end ObsModel

end Phi44Eps
