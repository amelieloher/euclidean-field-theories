module

public import Phi44Eps.Defs.S16.Response

/-!
# Facts about the diffusion, the lengths and the cost (paper, Sections 16.2, 16.3, 16.5, 16.7)

The displayed formulas of the text, with the names of the paper: e.obs.pair, e.obs.var, e.obs.energy, e.obs.rate, e.obs.half, e.obs.moments, e.obs.deriv, e.obs.smoothx, e.obs.lower, e.obs.slopes, e.obs.chi,
e.obs.smallrate, e.obs.dual, e.obs.schur, and the order of the semigroup (line 6146). They are not numbered in the paper, but proofs of Sections 16 to 18 and of Appendix A use them. The last section has two intermediate
statements for the proofs of Lemmas 16.10 and 16.12.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps

/-! ### The form domain, slow and fast parts -/

/-- **The gradient of a function of the form domain is unique** (line 6144, "the form domain is the closure"). The form is closable, because the law of `η` has a smooth positive density. Also: a function of the form
domain is in `L²`, its energy is finite, and sums and multiples have the expected gradients. -/
def GradientUnique.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ (F F' : M.Fld → ℝ) (V V' : M.Fld → M.Fld), M.HasGradient R h F V → M.HasGradient R h F' V' →
    (F =ᵐ[M.etaLaw R h] F' → V =ᵐ[M.etaLaw R h] V') ∧ MemLp F 2 (M.etaLaw R h) ∧ Integrable (fun η => V η ⬝ᵥ (M.mobility R *ᵥ V' η)) (M.etaLaw R h) ∧
    ∀ c c' : ℝ, M.HasGradient R h (fun η => c * F η + c' * F' η) fun η => c • V η + c' • V' η

/-- **Smooth functions in the form domain** (line 6144; used without a remark at lines 6212, 6521, 7323, 7699 for functions that are not compactly supported). A function of class `C¹` that is in `L²` together with its derivatives lies in
the form domain, and `∇F = θ ∂_ηF`. Proof by truncation and mollification, since the density of `η` is smooth and positive. -/
def SmoothInFormDomain.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ F : M.Fld → ℝ, ContDiff ℝ 1 F → MemLp F 2 (M.etaLaw R h) →
    (∀ x, MemLp (fun η => spinGradient F η x) 2 (M.etaLaw R h)) → M.HasGradient R h F fun η => M.θ • spinGradient F η

/-- **Slow part, response and energy** (e.obs.pair, e.obs.var, e.obs.energy, lines 6163–6178). Paper: "for `ψ` in the form domain and `v : 𝕋_n → ℝ`, `𝒟_{R,h}(U_b,ψ) = κE_{R,h}[Y_bψ]` and
`κΓ_κ^{R,h}(v,b) = 𝒟_{R,h}(X_v,U_b) = E_{R,h}[⟨v,J_b⟩]`. […] `Γ_κ^{R,h}[b] = E_{R,h}[Y_b²] + κ⁻¹𝒟_{R,h}(U_b) = min_f(E_{R,h}[(X_b-E_{R,h}[X_b]-f)²] + κ⁻¹𝒟_{R,h}(f))`, and since `0 ≤ Σ_R ≤ 1`,
`E_{R,h}[|J_b|²] ≤ 𝒟_{R,h}(U_b) ≤ κΓ_κ^{R,h}[b]`."

Form: the first clause says that `U_b` is in the form domain with the gradient `M.slowGrad`, and that `∇X_b = b`. The minimum is attained at `U_b`, which is the equality and the lower bound. -/
def SlowPartForm.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ κ : ℝ, 0 < κ → ∀ b : M.Fld,
    M.HasGradient R h (M.slow R h κ b) (M.slowGrad R h κ b) ∧ M.HasGradient R h (M.centred R h b) (fun _ => b) ∧
    (∀ (ψ : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient R h ψ V → M.energy R h (M.slowGrad R h κ b) V = κ * ∫ η, M.fast R h κ b η * ψ η ∂M.etaLaw R h) ∧
    (∀ v : M.Fld, κ * M.response R h κ v b = M.energy R h (fun _ => v) (M.slowGrad R h κ b) ∧ κ * M.response R h κ v b = ∫ η, v ⬝ᵥ M.flux R h κ b η ∂M.etaLaw R h) ∧
    M.response R h κ b b = ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h + κ⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) ∧
    (∀ (ψ : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient R h ψ V →
      M.response R h κ b b ≤ ∫ η, (M.centred R h b η - ψ η) ^ 2 ∂M.etaLaw R h + κ⁻¹ * M.energy R h V V) ∧
    Integrable (fun η => sqNorm (M.flux R h κ b η)) (M.etaLaw R h) ∧
    ∫ η, sqNorm (M.flux R h κ b η) ∂M.etaLaw R h ≤ M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) ∧
    M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b) ≤ κ * M.response R h κ b b

/-- **The response is a symmetric bilinear form with the matrix `Γ_κ^{R,h}(x,y)`**, positive semidefinite (line 6163; used throughout). `U_b` and `∇U_b` are linear in `b`, almost everywhere. -/
def ResponseBilinear.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ κ : ℝ, 0 < κ →
    (∀ v b : M.Fld, M.response R h κ v b = v ⬝ᵥ (M.responseMat R h κ *ᵥ b)) ∧ (M.responseMat R h κ).PosSemidef ∧
    ∀ (b b' : M.Fld) (c c' : ℝ), ∀ᵐ η ∂M.etaLaw R h, M.slow R h κ (c • b + c' • b') η = c * M.slow R h κ b η + c' * M.slow R h κ b' η ∧
      M.slowGrad R h κ (c • b + c' • b') η = c • M.slowGrad R h κ b η + c' • M.slowGrad R h κ b' η

/-- **The response as a function of the rate** (e.obs.rate, e.obs.half, lines 6181–6192). Paper: "`∂_κΓ_κ^{R,h}[b] = -κ⁻²𝒟_{R,h}(U_b)`, `∂_κ(κΓ_κ^{R,h}[b]) = E_{R,h}[Y_b²]`" and
"`E_{R,h}[(Y_b^κ)²] ≤ 2Γ_κ^{R,h}[b] - Γ_{κ/2}^{R,h}[b] ≤ E_{R,h}[(Y_b^{κ/2})²]`". The last clause is the limit `κ ↓ 0` of line 6273: the response increases to the variance. -/
def ResponseRate.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ b : M.Fld,
    (∀ κ : ℝ, 0 < κ →
      HasDerivAt (fun κ => M.response R h κ b b) (-(κ ^ 2)⁻¹ * M.energy R h (M.slowGrad R h κ b) (M.slowGrad R h κ b)) κ ∧
      HasDerivAt (fun κ => κ * M.response R h κ b b) (∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h) κ ∧
      ∫ η, M.fast R h κ b η ^ 2 ∂M.etaLaw R h ≤ 2 * M.response R h κ b b - M.response R h (κ / 2) b b ∧
      2 * M.response R h κ b b - M.response R h (κ / 2) b b ≤ ∫ η, M.fast R h (κ / 2) b η ^ 2 ∂M.etaLaw R h ∧
      0 ≤ M.response R h κ b b ∧ M.response R h κ b b ≤ Var[M.obs b; M.etaLaw R h]) ∧
    Tendsto (fun κ => M.response R h κ b b) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Var[M.obs b; M.etaLaw R h]))

/-- **Moments of the slow and the fast part** (e.obs.moments, line 6195). Paper: "in `L^m(R,h)` with `1 ≤ m < ∞`, `‖U_b‖ ≤ ‖X_b - E_{R,h}[X_b]‖`, `‖Y_b‖ ≤ 2‖X_b - E_{R,h}[X_b]‖`." -/
def SlowPartMoments.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ κ : ℝ, 0 < κ → ∀ (b : M.Fld) (m : ℝ≥0∞), 1 ≤ m → m ≠ ⊤ →
    eLpNorm (M.slow R h κ b) m (M.etaLaw R h) ≤ eLpNorm (M.centred R h b) m (M.etaLaw R h) ∧
    eLpNorm (M.fast R h κ b) m (M.etaLaw R h) ≤ 2 * eLpNorm (M.centred R h b) m (M.etaLaw R h) ∧ eLpNorm (M.centred R h b) m (M.etaLaw R h) < ⊤

/-- **The semigroup preserves order** (line 6146). Paper: "In particular the semigroup `e^{t𝓛_{R,h}}` maps increasing functions to increasing functions." The semigroup is `diffusionSemigroup` of `P1b/FiniteDiffusion`. -/
def ObsSemigroupMono.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ (f : Lp ℝ 2 (M.etaLaw R h)) (t : ℝ), 0 ≤ t → AEMonotone (M.etaLaw R h) f →
    AEMonotone (M.etaLaw R h) (diffusionSemigroup (M.energyRoot R) (M.etaLaw R h) t f)

/-! ### The derivative in the observation -/

/-- **The derivative of a mean in the observation** (e.obs.deriv, line 6225). Paper: "For `s > s₀` this gives `∂E_{s,h}[F] = (θΣ_s)⁻¹ cov_{s,h}(η,F) = cov_{s,h}(φ,F) + θ⁻¹E_{s,h}[∇F]`, where `F ∈ L²` in the first formula, and `F` is
in the form domain in the second. For a function of the spins only the covariance with `φ` remains, and the first formula holds for functions of `η` and `φ`."

Form: the mean is asserted to be differentiable at `h`. The first clause is for `F` of `(φ,η)`, the second for functions of `η`, the third for functions of the spins. -/
def MeanDerivative.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (s : ℝ) (h : M.Fld), M.s₀ < s →
    (∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw (.ofReal s) h) →
      DifferentiableAt ℝ (fun k => ∫ p, F p ∂M.fieldEtaLaw (.ofReal s) k) h ∧
      M.meanGradPair (.ofReal s) F h = (M.θ • M.mobility (.ofReal s))⁻¹ *ᵥ fun x => cov[fun p => p.2 x, F; M.fieldEtaLaw (.ofReal s) h]) ∧
    (∀ F : M.Fld → ℝ, MemLp F 2 (M.etaLaw (.ofReal s) h) →
      DifferentiableAt ℝ (fun k => ∫ η, F η ∂M.etaLaw (.ofReal s) k) h ∧
      M.meanGrad (.ofReal s) F h = (M.θ • M.mobility (.ofReal s))⁻¹ *ᵥ (fun x => cov[fun η => η x, F; M.etaLaw (.ofReal s) h]) ∧
      M.meanGradPair (.ofReal s) (fun p => F p.2) h = M.meanGrad (.ofReal s) F h ∧
      ∀ V : M.Fld → M.Fld, M.HasGradient (.ofReal s) h F V → ∀ x,
        M.meanGrad (.ofReal s) F h x = cov[fun p => p.1 x, fun p => F p.2; M.fieldEtaLaw (.ofReal s) h] + M.θ⁻¹ * ∫ η, V η x ∂M.etaLaw (.ofReal s) h) ∧
    ∀ F : M.Fld → ℝ, MemLp F 2 (M.spinLaw (.ofReal s) h) → ∀ x, M.meanGradPair (.ofReal s) (fun p => F p.1) h x = cov[fun φ => φ x, F; M.spinLaw (.ofReal s) h]

/-- **A smoothed gradient is bounded by the variance** (e.obs.smoothx, line 6240). Paper: "for `2s₀ ≤ s ≤ R_max`, `|K_s^{1/2}∂E_{s,h}[F]|² ≤ C s^α Var_{s,h}(F)`, `(K_s^{1/2}∂E_{s,h}[F])(x)² ≤ C s^{α-3} Var_{s,h}(F)`", for every `h` and
every `F ∈ L²`; the last clause is the bound without constants of line 6230, for every `s ≥ 2s₀`. For functions of `(φ,η)`, as in the proof. -/
def SmoothGradientBound.Stmt : Prop :=
  (ForObsSettings fun _ C M _ Rmax =>
    ∀ (s : ℝ) (h : M.Fld), 2 * M.s₀ ≤ s → s ≤ Rmax → ∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw (.ofReal s) h) →
      sqNorm (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F h) ≤ C * s ^ M.α * Var[F; M.fieldEtaLaw (.ofReal s) h] ∧
      ∀ x, (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F h) x ^ 2 ≤ C * s ^ (M.α - 3) * Var[F; M.fieldEtaLaw (.ofReal s) h]) ∧
  ∀ M : ObsModel, M.IsAdmissible → ∀ (s : ℝ) (h : M.Fld), 2 * M.s₀ ≤ s → ∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw (.ofReal s) h) →
    sqNorm (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F h) ≤ (2 * M.θ⁻¹ + M.chi (.ofReal s)) * Var[F; M.fieldEtaLaw (.ofReal s) h]

/-! ### The cost -/

/-- **The cost bounds the slow part, and the response from below** (e.obs.lower, line 6251). Paper: "Let `R < ∞`. […] `E_{R,h}[U_v²] ≤ κT_{R,h}(Σ_Rv)`, `Γ_κ^{R,h}[v] ≥ Var_{R,h}(X_v)²/(Var_{R,h}(X_v) + κT_{R,h}(Σ_Rv))`."

Form: `T` is in `[0,∞]`, so the second bound is multiplied out: `Var² ≤ Γ (Var + κT)`. -/
def CostLowerBound.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ) (h : M.Fld), M.s₀ < R → ∀ κ : ℝ, 0 < κ → ∀ v : M.Fld,
    .ofReal (∫ η, M.slow (.ofReal R) h κ v η ^ 2 ∂M.etaLaw (.ofReal R) h) ≤ ENNReal.ofReal κ * M.costOf (.ofReal R) h (M.mobility (.ofReal R) *ᵥ v) ∧
    .ofReal (Var[M.obs v; M.etaLaw (.ofReal R) h] ^ 2) ≤
      ENNReal.ofReal (M.response (.ofReal R) h κ v v) * (.ofReal (Var[M.obs v; M.etaLaw (.ofReal R) h]) + .ofReal κ * M.costOf (.ofReal R) h (M.mobility (.ofReal R) *ᵥ v))

/-- **The dual form of the cost** (e.obs.dual, line 6456). Paper: "for every `h` and every `F` in the form domain, `∑ₓ (K_r^{1/2}∂E_{r,h}[F])(x)²/ς_{r,x}(h) ≤ N_r r^{2α} 𝒟_{r,h}(F)`." Also for `𝒟_{r,h}(F) = 0`: then `F` is constant and
both sides vanish ("only constants have the energy zero", line 6144). -/
def CostDual.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (r : ℝ) (h : M.Fld), 4 * M.s₀ ≤ r → ∀ (F : M.Fld → ℝ) (V : M.Fld → M.Fld), M.HasGradient (.ofReal r) h F V →
    .ofReal (∑ x, (M.smooth r *ᵥ M.meanGrad (.ofReal r) F h) x ^ 2 / M.size r x h) ≤ M.cost r * .ofReal (r ^ (2 * M.α) * M.energy (.ofReal r) h V V)

/-- **Schur's bound for the smoothed response** (e.obs.schur, line 6652). Paper: "The kernel `Γ̃_κ^{ρ,h}` is symmetric and nonnegative, so for every `u`, `Γ_κ^{ρ,h}[K_ρ^{1/2}u] ≤ ∑ₓ Γ̄_κ^{ρ,h}(x) u(x)²`." -/
def ResponseSchur.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (ρ : ℝ) (h : M.Fld), 4 * M.s₀ ≤ ρ → ∀ κ : ℝ, 0 < κ →
    (M.smoothResponse ρ h κ).IsSymm ∧ (∀ x y, 0 ≤ M.smoothResponse ρ h κ x y) ∧
    ∀ u : M.Fld, M.response (.ofReal ρ) h κ (M.smooth ρ *ᵥ u) (M.smooth ρ *ᵥ u) ≤ ∑ x, M.rowResponse ρ h κ x * u x ^ 2

/-! ### Lengths and inverse mobilities -/

/-- **Lengths, inverse mobilities and slopes** (e.obs.wave, e.obs.slopes, e.obs.smallrate, lines 6257–6282). Paper: "`ℓ_R(κ)^α = Γ_κ^{R,0}[v₀] = ∑_yΓ_κ^{R,0}(x,y)`"; "`δ_R(κ) ∈ [0,1]`"; "We have `a_R ≥ 1`";
"`d log a_R/d log(1/κ) = δ_R(κ)`, `α d log ℓ_R/d log(1/κ) = 1 - δ_R(κ) > 0`, `ℓ_R(κ/2)^α ≤ 2ℓ_R(κ)^α`"; "`κ ≤ ℓ_R(κ)^{-α} ≤ θ` if `ℓ_R(κ) ≥ 4s₀`".

Form: the logarithmic derivatives are derivatives at `t = log(1/κ)`, of `t ↦ log a_R(e^{-t})` and `t ↦ α log ℓ_R(e^{-t})`. -/
def LengthSlopes.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ R : ℝ≥0∞, .ofReal (4 * M.s₀) ≤ R → ∀ κ : ℝ, 0 < κ →
    0 < M.length R κ ∧ M.length R κ ^ M.α = M.zeroResponse R κ ∧ (∀ x, M.zeroResponse R κ = ∑ y, M.responseMat R 0 κ x y) ∧
    1 ≤ M.invMob R κ ∧ M.invMob R κ = (κ * M.length R κ ^ M.α)⁻¹ ∧ 0 ≤ M.slope R κ ∧ M.slope R κ < 1 ∧
    HasDerivAt (fun t => Real.log (M.invMob R (Real.exp (-t)))) (M.slope R κ) (Real.log (1 / κ)) ∧
    HasDerivAt (fun t => M.α * Real.log (M.length R (Real.exp (-t)))) (1 - M.slope R κ) (Real.log (1 / κ)) ∧
    M.length R (κ / 2) ^ M.α ≤ 2 * M.length R κ ^ M.α ∧
    (4 * M.s₀ ≤ M.length R κ → κ ≤ M.length R κ ^ (-M.α) ∧ M.length R κ ^ (-M.α) ≤ M.θ)

/-- **The rate of a length** (lines 6273–6278). Paper: "`ℓ_R` is a decreasing bijection of `(0,∞)` onto the lengths below `Var_R(X_{v₀})^{1/α}`. For such a length `ℓ = ℓ_R(κ)` let `ā_R(ℓ) = a_R(κ)`. This is a nondecreasing function with
values in `[1,∞)`."

Form: `rateAt` is the inverse function; the mobility is continuous in the length (used at line 7507). -/
def LengthBijection.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ R : ℝ≥0∞, .ofReal (4 * M.s₀) ≤ R →
    let L : Set ℝ := Set.Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw R 0] ^ (1 / M.α))
    Set.BijOn (M.length R) (Set.Ioi 0) L ∧ StrictAntiOn (M.length R) (Set.Ioi 0) ∧ (∀ κ : ℝ, 0 < κ → M.rateAt R (M.length R κ) = κ) ∧
    (∀ ℓ ∈ L, 0 < M.rateAt R ℓ ∧ M.length R (M.rateAt R ℓ) = ℓ) ∧ MonotoneOn (M.invMobAt R) L ∧ (∀ ℓ ∈ L, 1 ≤ M.invMobAt R ℓ) ∧ ContinuousOn (M.invMobAt R) L

/-- **The variance of the zero wave** (e.obs.chi, line 6275). Paper: "`Var_R(X_{v₀}) = θ⁻¹(1-(s₀/R)^α) + (1-(s₀/R)^α)²χ_R`, `cR^α ≤ Var_R(X_{v₀}) ≤ CR^α`", the bounds for `R ≤ R_max`. With `c = 1/C`. -/
def ZeroWaveVariance.Stmt : Prop :=
  (∀ M : ObsModel, M.IsAdmissible → ∀ R : ℝ≥0∞, .ofReal (4 * M.s₀) ≤ R →
    Var[M.obs (zeroWave M.N); M.etaLaw R 0] = M.θ⁻¹ * (1 - (M.s₀ / R.toReal) ^ M.α) + (1 - (M.s₀ / R.toReal) ^ M.α) ^ 2 * M.chi R) ∧
  ForObsSettings fun _ C M _ Rmax => ∀ R : ℝ, 4 * M.s₀ ≤ R → R ≤ Rmax →
    R ^ M.α / C ≤ Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal R) 0] ∧ Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal R) 0] ≤ C * R ^ M.α

/-! ### Intermediate statements for the proofs of Lemmas 16.10 and 16.12 -/

/-- **Fourth moment of the gradient of the slow part** (line 6605, in the proof of Lemma 16.10). Paper: "Since `κ ≤ θ`, Lemma 16.2(ii) gives `‖|∇U_b|_Σ‖_{L⁴} ≤ Cθ^{1/2}R^{α/2}|b|`", with `|∇f|_Σ = ⟨∇f,Σ_R∇f⟩^{1/2}`. This is the part of the proof
that uses the gradient bound of the semigroup; e.obs.flux4 follows with `J_b(x)² ≤ Σ_R(0)|∇U_b|_Σ²`. -/
def SlowGradientFourthMoment.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ κ : ℝ, 0 < κ → κ ≤ M.θ → ∀ b : M.Fld,
      eLpNorm (fun η => √(M.slowGrad (.ofReal R) h κ b η ⬝ᵥ (M.mobility (.ofReal R) *ᵥ M.slowGrad (.ofReal R) h κ b η))) 4 (M.etaLaw (.ofReal R) h) ≤
        .ofReal (C * √M.θ * R ^ (M.α / 2) * √(sqNorm b))

/-- **Coupled stationary diffusions** (lines 6679–6690, in the proof of Lemma 16.12). For two observations `h`, `h'` at the length `ρ` and a time `t ≥ 0` the stationary diffusions of `(ρ,h)` and `(ρ,h')` are coupled such that at both times
`0` and `t` the mean of `|η - η'|` is pointwise at most `(1 + θΣ_ρG_ρ)|h-h'|`. (In the paper this is written for `X̃_x = θ⁻¹⟨K_ρ^{1/2}δ_x,η⟩`.)

Form: `π` is a law of `((η(0),η(t)),(η'(0),η'(t)))`. That `(η(0),η(t))` belongs to the stationary diffusion of `(ρ,h)` is said by the semigroup: `E[f(η(0)) g(η(t))] = ⟨f, e^{t𝓛}g⟩` for `f,g ∈ L²`. No constants. -/
def StationaryCoupling.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ ρ : ℝ, 4 * M.s₀ ≤ ρ → ∀ (h h' : M.Fld) (t : ℝ), 0 ≤ t →
    ∃ π : Measure ((M.Fld × M.Fld) × (M.Fld × M.Fld)), IsProbabilityMeasure π ∧
      (∀ f g : Lp ℝ 2 (M.etaLaw (.ofReal ρ) h), Integrable (fun p => f p.1.1 * g p.1.2) π ∧
        ∫ p, f p.1.1 * g p.1.2 ∂π = ∫ η, f η * diffusionSemigroup (M.energyRoot (.ofReal ρ)) (M.etaLaw (.ofReal ρ) h) t g η ∂M.etaLaw (.ofReal ρ) h) ∧
      (∀ f g : Lp ℝ 2 (M.etaLaw (.ofReal ρ) h'), Integrable (fun p => f p.2.1 * g p.2.2) π ∧
        ∫ p, f p.2.1 * g p.2.2 ∂π = ∫ η, f η * diffusionSemigroup (M.energyRoot (.ofReal ρ)) (M.etaLaw (.ofReal ρ) h') t g η ∂M.etaLaw (.ofReal ρ) h') ∧
      ∀ x, Integrable (fun p => |p.1.1 x - p.2.1 x|) π ∧ Integrable (fun p => |p.1.2 x - p.2.2 x|) π ∧
        ∫ p, |p.1.1 x - p.2.1 x| ∂π ≤ ((1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) *ᵥ absField (h - h')) x ∧
        ∫ p, |p.1.2 x - p.2.2 x| ∂π ≤ ((1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) *ᵥ absField (h - h')) x

end Phi44Eps
