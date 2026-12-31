module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Defs.S16.Sizes

/-!
# Section 16: the setting (paper, Section 16.1, lines 5973–6039)

Used by Sections 16, 17, 18 and Appendix A.

**The model.** `ObsModel` bundles the data `ε, g, λ, N, s₀`. The torus has the side `N`, and `s₀` is the length of the observation `η = h_{s₀}` that moves.

**Bases.** As in `S9/Chain` a base is a pair `(R, h)` with `R : ℝ≥0∞`; `(∞, 0)` is the base with `R = ⊤`. `M.IsBase R h` is the condition of line 5987. A base at a real length `t` is
`(.ofReal t, k)`. The lengths of observations are real. The quotient `s/R` for a base is written `s / R.toReal`. For `R = ∞` it is `0`, because `⊤.toReal = 0` and `s / 0 = 0` in Lean; this
is the paper's convention "for `R = ∞` read `s/R = 0`" (line 6093).

**Laws.** All laws are literal measures from `S9/Chain`: `spinLaw` (`E_{R,h}` for the spins), `obsLaw s` (of `h_s`), `pairLaw s` (of `(φ, h_s)`), `etaLaw` (of `η`).

**Conditional expectations.** Section 16 has many means `E_{R,h}[f(η, h_ρ)]` and `E_{R,h}[F(η) | h_ρ]`. By Lemma 9.7(i) the law of `η` given `h_ρ = k` is `E_{ρ,k}`. So
`E_{R,h}[F(η) | h_ρ = k] = ∫ η, F η ∂(M.etaLaw (.ofReal ρ) k)` and `E_{R,h}[f(η, h_ρ)] = ∫ k, ∫ η, f η k ∂(M.etaLaw (.ofReal ρ) k) ∂(M.obsLaw ρ R h)`. All statements are written with these
iterated integrals. That they are the conditional expectations is `ObservationTower.Stmt` in `S16/Facts`. The reason for this form: the functions `U'_v`, `Y'_v` of line 6303 are
elements of an `L²` space that depends on `h_ρ`, and are not given as functions of the pair `(η, h_ρ)`.

**Constants.** `ForObsSettings` is the order in which the constants of Sections 16 to 18 are chosen, once for all statements.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-- The data of Sections 16 to 18 (lines 5975–5979): the parameters `ε`, `g`, `λ` of the model (`b = -λ` for the Ising model `g = ∞`), the side `N` of the torus and the length `s₀`.
The conditions on these data are in `ObsModel.IsAdmissible` and `ObsSetting`. -/
structure ObsModel where
  /-- The parameter `ε`; `α = (3 + ε)/2`. -/
  ε : ℝ
  /-- The coupling `0 < g ≤ ∞`. -/
  g : ℝ≥0∞
  /-- The mass `λ`; it is `-b` if `g = ∞`. -/
  lam : ℝ
  /-- The side of the torus. -/
  N : ℕ
  [neZero : NeZero N]
  /-- The length `s₀` of the observation `η`. -/
  s₀ : ℝ

attribute [instance] ObsModel.neZero

namespace ObsModel

variable (M : ObsModel)

/-- A function on the torus of the model. -/
abbrev Fld : Type := TorusField M.N

/-- A matrix indexed by the sites of the torus of the model. -/
abbrev Mat : Type := Matrix (TorusSite M.N) (TorusSite M.N) ℝ

/-- The exponent `α`. -/
def α : ℝ := alphaExp M.ε

/-- `d_R = R^{-α}/Γ(1 - α/2)` for `R > 0`. -/
def d (R : ℝ) : ℝ := cutMass M.ε R

/-- `θ = d_{s₀}` (e.obs.def, line 6025). -/
def θ : ℝ := M.d M.s₀

/-- The size `ς_{R,x}(h)` (e.obs.size, line 6008). -/
def size (R : ℝ) (x : TorusSite M.N) (h : M.Fld) : ℝ := obsSize M.ε R x h

/-- The matrix of `D_{s,R} = D_s - D_R`, with `D_∞ = 0` (line 5987). -/
def window (s : ℝ) (R : ℝ≥0∞) : M.Mat := torusWindowMatrix M.N M.ε s R

/-- `(R, h)` is a base (line 5987): `s₀ < R < ∞` and `h` is any function, or `(R, h) = (∞, 0)`. -/
structure IsBase (R : ℝ≥0∞) (h : M.Fld) : Prop where
  chain : IsChainBase R h
  lt : .ofReal M.s₀ < R

/-- `(R, h)` is a base with `4s₀ ≤ R`, as in Sections 16.2 to 16.5 (lines 6129, 6202, 6301). -/
structure IsLongBase (R : ℝ≥0∞) (h : M.Fld) : Prop where
  base : M.IsBase R h
  le : .ofReal (4 * M.s₀) ≤ R

/-- `(R, h)` is a base with `4s₀ ≤ R ≤ R_max`, or `(R, h) = (∞, 0)` (Lemma 16.2, line 6093). -/
structure IsSizedBase (Rmax : ℝ) (R : ℝ≥0∞) (h : M.Fld) : Prop where
  base : M.IsLongBase R h
  le_or_top : R ≤ .ofReal Rmax ∨ R = ⊤

/-! ### Laws -/

/-- The law of the spins under `E_{R,h}`, `0 < R ≤ ∞`. -/
def spinLaw (R : ℝ≥0∞) (h : M.Fld) : Measure M.Fld := torusCutLawTop M.N M.ε M.g M.lam R h

/-- The law of `(φ, h_s)` under `E_{R,h}` (e.obs.forward, line 5989), `0 < s ≤ R`. -/
def pairLaw (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) : Measure (M.Fld × M.Fld) := torusObsPairLaw M.N M.ε M.g M.lam s R h

/-- The law of the observation `h_s` under `E_{R,h}`, `0 < s ≤ R`. For `s = R` it is the unit mass at `h`. -/
def obsLaw (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) : Measure M.Fld := torusObsLaw M.N M.ε M.g M.lam s R h

/-- The law of `η = h_{s₀}` under `E_{R,h}` (e.obs.law, line 6030). It is the measure of all function spaces of Section 16. -/
def etaLaw (R : ℝ≥0∞) (h : M.Fld) : Measure M.Fld := M.obsLaw M.s₀ R h

/-- The law of `(φ, η)` under `E_{R,h}`. -/
def fieldEtaLaw (R : ℝ≥0∞) (h : M.Fld) : Measure (M.Fld × M.Fld) := M.pairLaw M.s₀ R h

/-! ### Means of functions of `h_ρ` and `η` -/

/-- `E_{R,h}[f(h_ρ, η)]` as the iterated integral over `h_ρ = k` and over `η` with the law `E_{ρ,k}` (module docstring), for `s₀ ≤ ρ ≤ R`, `ρ < ∞`. The inner function `f k` may be given only
almost everywhere for every `k`. -/
def towerMean (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (f : M.Fld → M.Fld → ℝ) : ℝ := ∫ k, ∫ η, f k η ∂M.etaLaw (.ofReal ρ) k ∂M.obsLaw ρ R h

/-- Both integrals in `towerMean` converge: `f k` is integrable for almost every `h_ρ = k`, and its mean is an integrable function of `k`. -/
def TowerIntegrable (ρ : ℝ) (R : ℝ≥0∞) (h : M.Fld) (f : M.Fld → M.Fld → ℝ) : Prop :=
  (∀ᵐ k ∂M.obsLaw ρ R h, Integrable (f k) (M.etaLaw (.ofReal ρ) k)) ∧ Integrable (fun k => ∫ η, f k η ∂M.etaLaw (.ofReal ρ) k) (M.obsLaw ρ R h)

/-! ### Means and covariances of the spins -/

/-- The mean `m_R(h)` of the spins under `E_{R,h}`. -/
def mean (R : ℝ≥0∞) (h : M.Fld) : M.Fld := fieldMean (M.spinLaw R h)

/-- The covariance matrix `G_R(h)` of the spins under `E_{R,h}`. -/
def covAt (R : ℝ≥0∞) (h : M.Fld) : M.Mat := fieldCov (M.spinLaw R h)

/-- The covariance matrix `G_R = G_R(0)`, that of the torus (line 5979). It is a convolution operator with the kernel `G_R(x) = M.cov R x 0`. -/
def cov (R : ℝ≥0∞) : M.Mat := M.covAt R 0

/-- `χ_R = ∑ₓ G_R(x)`, that of the torus (line 5979). -/
def chi (R : ℝ≥0∞) : ℝ := ∑ x, M.cov R x 0

/-! ### The field that moves -/

/-- The matrix `Σ_R = θ⁻¹ D_{s₀,R}` (e.obs.def, line 6025), the mobility of `η`. Its kernel is `Σ_R(x) = M.mobility R x 0`. -/
def mobility (R : ℝ≥0∞) : M.Mat := M.θ⁻¹ • M.window M.s₀ R

/-- `Ξ_R = θ⁻¹ Σ_R + Σ_R G_R Σ_R` (line 6033). -/
def xi (R : ℝ≥0∞) : M.Mat := M.θ⁻¹ • M.mobility R + M.mobility R * M.cov R * M.mobility R

/-- The observable `X_b = θ⁻¹ ⟨b, η⟩` (e.obs.def, line 6025), a function of `η`. It does not depend on the base. -/
def obs (b η : M.Fld) : ℝ := M.θ⁻¹ * (b ⬝ᵥ η)

/-- The centred observable `X_b - E_{R,h}[X_b]`. -/
def centred (R : ℝ≥0∞) (h b η : M.Fld) : ℝ := M.obs b η - ∫ η', M.obs b η' ∂M.etaLaw R h

/-- `K_s^{1/2} = e^{s²Δ/2}` on the torus of the model (line 6017). -/
def smooth (s : ℝ) : M.Mat := halfSmoothMatrix M.N s

/-! ### The noise of the observation -/

/-- The noise `ζ_{ρ|s₀} = h_ρ - h - D_{ρ,R} D_{s₀,R}⁻¹ (η - h)` of e.obs.backward (line 5994), as a function of `h_ρ = k` and `η`. -/
def noise (ρ : ℝ) (R : ℝ≥0∞) (h k η : M.Fld) : M.Fld := k - h - (M.window ρ R * (M.window M.s₀ R)⁻¹) *ᵥ (η - h)

/-- `ζ̂ = Σ_R Σ_ρ⁻¹ ζ_{ρ|s₀}` (e.obs.hatzeta, line 6305), as a function of `h_ρ = k` and `η`. -/
def hatNoise (ρ : ℝ) (R : ℝ≥0∞) (h k η : M.Fld) : M.Fld := (M.mobility R * (M.mobility (.ofReal ρ))⁻¹) *ᵥ M.noise ρ R h k η

/-! ### The conditions -/

/-- The conditions for the exact formulas of Section 16. They contain no constant: `0 ≤ ε ≤ 1/5` is the range of Section 5 (line 737), as in the statements of Lemma 9.7. The statements
16.3, 16.4, 16.5 and 16.7 of the paper have no constants and are stated for all these data. They follow from `ObsSetting` for small `ε_*`. -/
structure IsAdmissible : Prop where
  ε_nonneg : 0 ≤ M.ε
  ε_le : M.ε ≤ 1 / 5
  param : IsFerroParam M.g (-M.lam)
  s₀_pos : 0 < M.s₀

end ObsModel

/-- **The setting of Sections 16 to 18** (lines 5975–5979). `K` are the constants of Definition 15.2, `R_*` is the first length and `ε_*` the largest `ε` of the paper.
* The torus is good up to `R_max > 4 s₀`, for some `0 < g ≤ ∞`. This contains `λ > λ_c`, `b = -λ > 0` for the Ising model, and `R_* ≤ R_max ≤ N`.
* `s₀ ≥ R_*`, and the critical field has `g_R ≤ ḡ` for all `R ≥ s₀`.

The paper takes `s₀ = R_* e^{C/ḡ}` and `ε ≤ c ḡ` with absolute constants, and uses this choice only through the last property. The structure has the property and not the formula, so the
statements hold for every such `s₀`. That the paper's choice has the property is `ObsStartLength.Stmt` in `S16/Facts`. -/
structure ObsSetting (K : GoodTorusConstants) (Rstar εstar gbar Rmax : ℝ) (M : ObsModel) : Prop where
  ε_pos : 0 < M.ε
  ε_le : M.ε ≤ εstar
  good : IsGoodUpTo K Rstar M.ε M.g M.lam M.N Rmax
  Rstar_le : Rstar ≤ M.s₀
  gbar_pos : 0 < gbar
  coupling_le : ∀ R, M.s₀ ≤ R → runningCoupling M.ε M.g (criticalMass M.ε M.g) R ≤ gbar
  lt_Rmax : 4 * M.s₀ < Rmax

/-- **The order of the constants of Sections 16 to 18** (lines 5975–5985, 6013), for a statement `P c₁ C M ḡ R_max` with the constant `C`.
1. `K`: the constants of Definition 15.2 (absolute numbers, by Theorem 15.3).
2. `c₁`: the paper fixes one absolute constant `c₁`, small depending on `K` (line 6013). Here the statement holds for all sufficiently small `c₁ > 0`, so finitely many statements can be used with
   the same `c₁`.
3. `C`: may depend on `K` and `c₁`, and on nothing else. In particular not on `ḡ`, `s₀`, `R_*`, `ε`, `g`, `λ`, `N`, `R_max` (lines 5985). A small constant `c` is written `C⁻¹`.
4. `ḡ ≤ ḡ₀`: "Let `ḡ > 0` be a small absolute number" (line 5975), "smaller than an absolute constant" (line 6486).
5. `R_*` is large, then `ε_*` is small, as everywhere in the paper.
6. The model, `ḡ` and `R_max` with `ObsSetting`. -/
def ForObsSettings (P : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop) : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∃ gbar₀ : ℝ, 0 < gbar₀ ∧ ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (M : ObsModel) (gbar Rmax : ℝ), gbar ≤ gbar₀ → ObsSetting K Rstar εstar gbar Rmax M → P c₁ C M gbar Rmax

/-- The order of `ForObsSettings` for a statement with constants `C_m` that depend on a real number `m`, the exponent of a moment. `ḡ₀`, `R_*` and `ε_*` do not depend on `m`. -/
def ForObsSettingsMoments (P : (c₁ : ℝ) → (C : ℝ → ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop) : Prop :=
  ∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), ∃ C : ℝ → ℝ, (∀ m, 0 < C m) ∧ ∃ gbar₀ : ℝ, 0 < gbar₀ ∧ ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (M : ObsModel) (gbar Rmax : ℝ), gbar ≤ gbar₀ → ObsSetting K Rstar εstar gbar Rmax M → P c₁ C M gbar Rmax

/-! ### Checks -/

/-- The setting contains the conditions of the exact formulas, once `ε_* ≤ 1/5` and `R_* > 0`. -/
theorem ObsSetting.isAdmissible {K : GoodTorusConstants} {Rstar εstar gbar Rmax : ℝ} {M : ObsModel} (h : ObsSetting K Rstar εstar gbar Rmax M) (hε : εstar ≤ 1 / 5)
    (hR : 0 < Rstar) : M.IsAdmissible :=
  ⟨h.ε_pos.le, h.ε_le.trans hε, h.good.ferroParam, hR.trans_le h.Rstar_le⟩

/-- A weaker statement holds with the same constants. -/
theorem ForObsSettings.mono {P Q : ℝ → ℝ → ObsModel → ℝ → ℝ → Prop} (h : ForObsSettings P)
    (hPQ : ∀ c₁ C M gbar Rmax, P c₁ C M gbar Rmax → Q c₁ C M gbar Rmax) : ForObsSettings Q := fun K => by
  filter_upwards [h K] with c₁ ⟨C, hC, g₀, hg₀, H⟩
  refine ⟨C, hC, g₀, hg₀, ?_⟩
  filter_upwards [H] with Rs ⟨ε₀, hε₀, H⟩
  exact ⟨ε₀, hε₀, fun M gb Rm h1 h2 => hPQ _ _ _ _ _ (H M gb Rm h1 h2)⟩

/-- Two statements hold with the same constants, if both are monotone in `C`: the constants `c₁`, `C`, `ḡ₀`, `R_*`, `ε_*` can be shared. -/
theorem ForObsSettings.and {P Q : ℝ → ℝ → ObsModel → ℝ → ℝ → Prop} (hP : ForObsSettings P) (hQ : ForObsSettings Q)
    (mP : ∀ c₁ C C' M gbar Rmax, C ≤ C' → P c₁ C M gbar Rmax → P c₁ C' M gbar Rmax)
    (mQ : ∀ c₁ C C' M gbar Rmax, C ≤ C' → Q c₁ C M gbar Rmax → Q c₁ C' M gbar Rmax) :
    ForObsSettings fun c₁ C M gbar Rmax => P c₁ C M gbar Rmax ∧ Q c₁ C M gbar Rmax := fun K => by
  filter_upwards [hP K, hQ K] with c₁ ⟨C, hC, g₀, hg₀, H⟩ ⟨C', _, g₀', hg₀', H'⟩
  refine ⟨max C C', lt_max_of_lt_left hC, min g₀ g₀', lt_min hg₀ hg₀', ?_⟩
  filter_upwards [H, H'] with Rs ⟨ε₀, hε₀, H⟩ ⟨ε₀', hε₀', H'⟩
  refine ⟨min ε₀ ε₀', lt_min hε₀ hε₀', fun M gb Rm h1 h2 => ⟨mP _ _ _ _ _ _ (le_max_left _ _) (H M gb Rm (h1.trans (min_le_left _ _)) ?_),
    mQ _ _ _ _ _ _ (le_max_right _ _) (H' M gb Rm (h1.trans (min_le_right _ _)) ?_)⟩⟩
  · exact ⟨h2.ε_pos, h2.ε_le.trans (min_le_left _ _), h2.good, h2.Rstar_le, h2.gbar_pos, h2.coupling_le, h2.lt_Rmax⟩
  · exact ⟨h2.ε_pos, h2.ε_le.trans (min_le_right _ _), h2.good, h2.Rstar_le, h2.gbar_pos, h2.coupling_le, h2.lt_Rmax⟩

namespace ObsModel

variable (M : ObsModel)

/-- `∑_y b(y) X_y = X_b`, in the form `X_{b+b'} = X_b + X_{b'}`. -/
theorem obs_add (b b' η : M.Fld) : M.obs (b + b') η = M.obs b η + M.obs b' η := by
  simp [obs, add_dotProduct, mul_add]

theorem mobility_top_apply (x y : TorusSite M.N) : M.mobility ⊤ x y = M.θ⁻¹ * torusCutKernel M.N M.ε M.s₀ (x - y) := by
  simp [mobility, window, torusWindowMatrix, torusWindowKernel, torusCutKernelTop]

/-- `θ Σ_R = D_{s₀,R}`. -/
theorem θ_smul_mobility (hθ : M.θ ≠ 0) (R : ℝ≥0∞) : M.θ • M.mobility R = M.window M.s₀ R := by
  simp [mobility, smul_smul, hθ]

end ObsModel

end Phi44Eps
