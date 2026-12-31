module

public import Phi44Eps.Defs.S16.Response
public import Phi44Eps.Defs.S17.Constants

/-!
# Section 17: the definitions (paper, lines 6854–7320)

* `ForJunctionSettings K P`: the order of the constants of a statement of Section 17, for the setting `ObsSetting` of Section 16 with `ḡ = Λ^{-k²}`.
* From Section 16: `M.condGrad s V k = E_{R,h}[V | h_s = k]`, the gradient that is visible at the length `s`, and `starNormSq (c₁/8) R x₀ b = |b|_*²`.
* `M.slopeEnv δ T s = a̲_T(s)` (line 6879), `M.rateNormSq` `= |b|_κ²` (line 6889), `M.LowerJunctionHyp` (e.junc.hyp), `M.IsGoodRate` (Definition 17.3).
* `M.weightedSq R h x₀ s f = 𝒲_s[f]` (line 7186), `kernelNorm c₁ R 𝒦 = ‖𝒦‖` (line 7188), `shell R x₀ m = S_m` (line 6957), `cutRadius C Λ R s = l_s` (line 7278).
* `M.coarseLaw s ρ R h k`: the law of `h_s` given `h_ρ = k`, `ρ ≤ s ≤ R` (e.obs.backward); `M.testVector` `= v` and `M.testSq` `= ℳ(u)²` of Lemma 17.2.
* `M.fastMinusNoise` `= f_s` (line 7296).

Means of nonnegative functions of an observation are lower integrals in `ℝ≥0∞`, so a bound on them says that they are finite, and a bound by them needs no condition.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-! ### The order of the constants -/

/-- **The order of the constants of Section 17** (table of line 6825), after the constants `K` of good tori, `c₁`, and all absolute constants and exponents `C` of the statement, which are bound
before it:
1. a threshold `r₀` for `R_*`, which does not depend on `k`, `Λ`;
2. `k` large, then `Λ` large depending on `k` (e.junc.cond);
3. `R_* ≥ r₀`, then `ε_*` small depending on all of these;
4. the model with `ObsSetting`, where `ḡ = Λ^{-k²}`. The length `s₀` is that of the model; the setting says that `s₀ ≥ R_*` and `g_R ≤ ḡ` for `R ≥ s₀`, and no constant depends on it.
Since `r₀` does not depend on `k` and `Λ`, and their thresholds do not depend on `R_*`, a statement can be used both if `R_*` is chosen first and if `k`, `Λ` are chosen first. -/
def ForJunctionSettings (K : GoodTorusConstants) (P : JunctionConstants → ObsModel → (Rmax : ℝ) → Prop) : Prop :=
  ∃ r₀ : ℝ, ∀ᶠ k in atTop, ∀ᶠ Λ in atTop, ∀ Rstar : ℝ, r₀ ≤ Rstar → ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (M : ObsModel) (Rmax : ℝ), ObsSetting K Rstar εstar (JunctionConstants.gbar ⟨k, Λ, M.s₀⟩) Rmax M → P ⟨k, Λ, M.s₀⟩ M Rmax

theorem ForJunctionSettings.mono {K : GoodTorusConstants} {P Q : JunctionConstants → ObsModel → ℝ → Prop} (h : ForJunctionSettings K P)
    (hPQ : ∀ J M Rmax, P J M Rmax → Q J M Rmax) : ForJunctionSettings K Q := by
  obtain ⟨r₀, h⟩ := h
  refine ⟨r₀, h.mono fun k h => h.mono fun Λ h Rs hR => ?_⟩
  obtain ⟨ε₀, hε, H⟩ := h Rs hR
  exact ⟨ε₀, hε, fun M Rm h => hPQ _ _ _ (H M Rm h)⟩

/-- Two statements hold together for one choice of the constants. -/
theorem ForJunctionSettings.and {K : GoodTorusConstants} {P Q : JunctionConstants → ObsModel → ℝ → Prop} (hP : ForJunctionSettings K P)
    (hQ : ForJunctionSettings K Q) : ForJunctionSettings K fun J M Rmax => P J M Rmax ∧ Q J M Rmax := by
  obtain ⟨r₀, hP⟩ := hP
  obtain ⟨r₁, hQ⟩ := hQ
  refine ⟨max r₀ r₁, ?_⟩
  filter_upwards [hP, hQ] with k h1 h2
  filter_upwards [h1, h2] with Λ h3 h4 Rs hR
  obtain ⟨ε₀, hε₀, H⟩ := h3 Rs ((le_max_left _ _).trans hR)
  obtain ⟨ε₁, hε₁, H'⟩ := h4 Rs ((le_max_right _ _).trans hR)
  exact ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun M Rm h => ⟨H M Rm { h with ε_le := h.ε_le.trans (min_le_left _ _) }, H' M Rm { h with ε_le := h.ε_le.trans (min_le_right _ _) }⟩⟩

/-- The conditions e.junc.cond (line 6846) can be assumed in every statement: `c₄ k ≥ k₀ + 6` for a given exponent `k₀`, `Λ ≥ C(k)`, `Λ^{10k} ≤ e^{Λ/2} = C_⋆`. -/
theorem ForJunctionSettings.with_conditions {K : GoodTorusConstants} {P : JunctionConstants → ObsModel → ℝ → Prop} (h : ForJunctionSettings K P) (k₀ : ℝ) (C : ℝ → ℝ) :
    ForJunctionSettings K fun J M Rmax =>
      (1 ≤ J.k ∧ k₀ + 6 ≤ junctionC₄ * J.k ∧ 1 ≤ J.Λ ∧ C J.k ≤ J.Λ ∧ J.Λ ^ (10 * J.k) ≤ J.Cstar) ∧ P J M Rmax := by
  refine ForJunctionSettings.and ⟨0, ?_⟩ h
  filter_upwards [forJunctionConstants_conditions k₀ C fun _ _ => 0] with k h1
  filter_upwards [h1] with Λ h2 Rs _
  obtain ⟨s, h3, h4, h5, h6, h7, -⟩ := h2.exists
  exact ⟨1, one_pos, fun M Rm _ => ⟨h3, h4, h5, h6, h7⟩⟩

/-- **The order of the constants after Section 17** (line 7565: "The numbers `Λ`, `ḡ`, `s₀`, `C_⋆` were fixed in Section 17, so the constants `C`, `c` may depend on them"). As `ForJunctionSettings`,
with a constant `C` that is chosen after `k` and `Λ`, and before `R_*`, `ε_*` and the model. In particular `C` may depend on `C_⋆` and not on `s₀`. For the statements of Sections 18 to 20. -/
def ForJunctionSettingsWith (K : GoodTorusConstants) (P : (C : ℝ) → JunctionConstants → ObsModel → (Rmax : ℝ) → Prop) : Prop :=
  ∀ᶠ k in atTop, ∀ᶠ Λ in atTop, ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ, ∀ Rstar : ℝ, r₀ ≤ Rstar → ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (M : ObsModel) (Rmax : ℝ), ObsSetting K Rstar εstar (JunctionConstants.gbar ⟨k, Λ, M.s₀⟩) Rmax M → P C ⟨k, Λ, M.s₀⟩ M Rmax

theorem ForJunctionSettingsWith.mono {K : GoodTorusConstants} {P Q : ℝ → JunctionConstants → ObsModel → ℝ → Prop} (h : ForJunctionSettingsWith K P)
    (hPQ : ∀ C J M Rmax, P C J M Rmax → Q C J M Rmax) : ForJunctionSettingsWith K Q := by
  filter_upwards [h] with k h
  filter_upwards [h] with Λ h
  obtain ⟨C, hC, r₀, h⟩ := h
  refine ⟨C, hC, r₀, fun Rs hR => ?_⟩
  obtain ⟨ε₀, hε, H⟩ := h Rs hR
  exact ⟨ε₀, hε, fun M Rm h => hPQ _ _ _ _ (H M Rm h)⟩

/-- Two statements with constants hold together with one constant, if they are monotone in it. -/
theorem ForJunctionSettingsWith.and {K : GoodTorusConstants} {P Q : ℝ → JunctionConstants → ObsModel → ℝ → Prop} (hP : ForJunctionSettingsWith K P)
    (hQ : ForJunctionSettingsWith K Q) (mP : ∀ C C' J M Rmax, C ≤ C' → P C J M Rmax → P C' J M Rmax)
    (mQ : ∀ C C' J M Rmax, C ≤ C' → Q C J M Rmax → Q C' J M Rmax) : ForJunctionSettingsWith K fun C J M Rmax => P C J M Rmax ∧ Q C J M Rmax := by
  filter_upwards [hP, hQ] with k h1 h2
  filter_upwards [h1, h2] with Λ h3 h4
  obtain ⟨C₁, hC₁, r₁, h3⟩ := h3
  obtain ⟨C₂, hC₂, r₂, h4⟩ := h4
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, max r₁ r₂, fun Rs hR => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := h3 Rs ((le_max_left _ _).trans hR)
  obtain ⟨ε₁, hε₁, H'⟩ := h4 Rs ((le_max_right _ _).trans hR)
  exact ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun M Rm h => ⟨mP _ _ _ _ _ (le_max_left _ _) (H M Rm { h with ε_le := h.ε_le.trans (min_le_left _ _) }),
    mQ _ _ _ _ _ (le_max_right _ _) (H' M Rm { h with ε_le := h.ε_le.trans (min_le_right _ _) })⟩⟩

/-- A statement of Section 17 can be used after `k` and `Λ` are fixed, with any constant `C = f(k,Λ) > 0`. -/
theorem ForJunctionSettings.with_const {K : GoodTorusConstants} {P : JunctionConstants → ObsModel → ℝ → Prop} (h : ForJunctionSettings K P) (f : ℝ → ℝ → ℝ)
    (hf : ∀ k Λ, 0 < f k Λ) : ForJunctionSettingsWith K fun C J M Rmax => C = f J.k J.Λ ∧ P J M Rmax := by
  obtain ⟨r₀, h⟩ := h
  refine h.mono fun k h => h.mono fun Λ h => ⟨f k Λ, hf k Λ, r₀, fun Rs hR => ?_⟩
  obtain ⟨ε₀, hε, H⟩ := h Rs hR
  exact ⟨ε₀, hε, fun M Rm h => ⟨rfl, H M Rm h⟩⟩

/-! ### Kernels and shells -/

section Torus

variable {N : ℕ} [NeZero N]

/-- `‖𝒦‖ = ∑ₓ 𝒦(x) e^{c₁|x|/(2R)}` for a kernel `𝒦 ≥ 0` (line 7188). -/
def kernelNorm (c₁ R : ℝ) (k : TorusField N) : ℝ := ∑ x, k x * Real.exp (c₁ * torusNorm x / (2 * R))

/-- `S₀` is the set of sites with `|x - x₀| ≤ R`, and `S_m`, `m ≥ 1`, the shell `2^{m-1}R < |x - x₀| ≤ 2^m R` (line 6957). -/
def shell (R : ℝ) (x₀ : TorusSite N) (m : ℕ) : Finset (TorusSite N) :=
  open Classical in
  Finset.univ.filter fun x => torusNorm (x - x₀) ≤ 2 ^ m * R ∧ (m ≠ 0 → 2 ^ m * R < 2 * torusNorm (x - x₀))

/-- The indicator function of the shell `S_m`, as a field. -/
def shellIndicator (R : ℝ) (x₀ : TorusSite N) (m : ℕ) : TorusField N := fun x => open Classical in if x ∈ shell R x₀ m then 1 else 0

end Torus

/-- `l_s = C(Λ + log(R/s))` (line 7278), for the large absolute constant `C` that is a parameter. -/
def cutRadius (C Λ R s : ℝ) : ℝ := C * (Λ + Real.log (R / s))

namespace ObsModel

variable (M : ObsModel)

/-! ### Rates and lengths -/

/-- `ℓ` is a length of the law `E_R`: `ℓ > 0` and `ℓ = ℓ_R(κ)` for a rate `κ > 0`. These are the lengths in `(0, Var_R(X_{v₀})^{1/α})` (line 6276), and there `ā_R(ℓ)` is defined. -/
def IsLength (R : ℝ≥0∞) (ℓ : ℝ) : Prop := 0 < ℓ ∧ ∃ κ : ℝ, 0 < κ ∧ M.length R κ = ℓ

/-- `a̲_T(s) = inf_{4s₀ ≤ s' ≤ s} (s/s')^δ ā_T(s')` for `4s₀ ≤ s` (line 6879), the largest function below `ā_T` whose logarithm has at most the slope `δ` in `log s`. -/
def slopeEnv (δ T s : ℝ) : ℝ := ⨅ s' : Set.Icc (4 * M.s₀) s, (s / s') ^ δ * M.invMobAt (.ofReal T) s'

/-- **Definition 17.3, Good rate** (`d.junc.good`, line 7083). Paper: "A rate `κ` with the length `ℓ = ℓ_T(κ)` is *good for `T`* if `8e^{2Λ}s₀ ≤ ℓ ≤ Λ^{-k}T` and `δ_T(κ) ≤ δ`, and if for
`4s₀ ≤ s ≤ ℓ`: `N_s ≤ e^Λ ā_T(s)` and `ā_T(ℓ) ≤ 4 (ℓ/s)^δ ā_T(s)`." Here `δ = Λ^{-k}` (line 6837), and a rate is a positive number. The lengths `s ≤ ℓ` are lengths of the law `E_T`, so `ā_T(s)` is
defined. That `T ≤ R_max` is a hypothesis of the statements. -/
structure IsGoodRate (J : JunctionConstants) (T κ : ℝ) : Prop where
  rate_pos : 0 < κ
  length_ge : 8 * Real.exp (2 * J.Λ) * M.s₀ ≤ M.length (.ofReal T) κ
  length_le : M.length (.ofReal T) κ ≤ J.Λ ^ (-J.k) * T
  slope_le : M.slope (.ofReal T) κ ≤ J.slope
  cost_le : ∀ s ∈ Set.Icc (4 * M.s₀) (M.length (.ofReal T) κ), M.cost s ≤ .ofReal (Real.exp J.Λ * M.invMobAt (.ofReal T) s)
  growth : ∀ s ∈ Set.Icc (4 * M.s₀) (M.length (.ofReal T) κ),
    M.invMob (.ofReal T) κ ≤ 4 * (M.length (.ofReal T) κ / s) ^ J.slope * M.invMobAt (.ofReal T) s

/-- **The hypotheses of the lower junction** (line 6859 and e.junc.hyp, line 6863) for the cutoff `T`, the length `R` of the base and the rate `κ` with `ℓ = ℓ_T(κ)`: `ℓ ≥ 4s₀`,
`ℓ ≤ C R`, `ā_T(s) ≤ C N_{min(s,R)}` for `4s₀ ≤ s ≤ ℓ`, and `N_s ≤ e^Λ ā_T(s)` for `4s₀ ≤ s ≤ min(ℓ,R)`. The constant `C` of the first line is a parameter `C₀`: it is an absolute constant which
is chosen before `Λ` (lines 6847, 7546). -/
structure LowerJunctionHyp (J : JunctionConstants) (C₀ T R κ : ℝ) : Prop where
  rate_pos : 0 < κ
  le_length : 4 * M.s₀ ≤ M.length (.ofReal T) κ
  length_le : M.length (.ofReal T) κ ≤ C₀ * R
  invMob_le : ∀ s ∈ Set.Icc (4 * M.s₀) (M.length (.ofReal T) κ), ENNReal.ofReal (M.invMobAt (.ofReal T) s) ≤ .ofReal C₀ * M.cost (min s R)
  cost_le : ∀ s ∈ Set.Icc (4 * M.s₀) (min (M.length (.ofReal T) κ) R), M.cost s ≤ .ofReal (Real.exp J.Λ * M.invMobAt (.ofReal T) s)

/-! ### Conditional means, test vectors -/

/-- The law of the coarser observation `h_s` given `h_ρ = k` under `E_{R,h}`, for `ρ ≤ s ≤ R`, `ρ < R` (e.obs.backward, line 5994, `BackwardObservation.Stmt`): the Gaussian law with the mean
`h + D_{s,R} D_{ρ,R}⁻¹ (k - h)` and the covariance `D_{s,R}(1 - D_{s,R} D_{ρ,R}⁻¹)`. For `s = ρ` it is the unit mass at `k`, and for `s = R` that at `h`. -/
def coarseLaw (s ρ R : ℝ) (h k : M.Fld) : Measure M.Fld :=
  (centredGaussian (M.window s (.ofReal R) * (1 - M.window s (.ofReal R) * (M.window ρ (.ofReal R))⁻¹))).map
    fun z => h + (M.window s (.ofReal R) * (M.window ρ (.ofReal R))⁻¹) *ᵥ (k - h) + z

/-- `v(h_ρ) = E_{R,h}[K_r^{1/2} u(h_s) | h_ρ]` (line 6910), as a function of `h_ρ = k`. -/
def testVector (r s ρ R : ℝ) (h : M.Fld) (u : M.Fld → M.Fld) (k : M.Fld) : M.Fld := fun x => ∫ k', (M.smooth r *ᵥ u k') x ∂M.coarseLaw s ρ R h k

/-- `ℳ(u)² = E_{R,h}[∑_y u(y)² (1 + t^{6α} (ρ/s)^{(3-α)/2} (ς_{s,y}(h_s) + ς_{s,x₀}(h_s)))] ∈ [0,∞]` with `t = ρ/ℓ` and `u = u(h_s)` (e.junc.M, line 6912). -/
def testSq (R : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (ℓ ρ s : ℝ) (u : M.Fld → M.Fld) : ℝ≥0∞ :=
  ∫⁻ k, .ofReal (∑ y, u k y ^ 2 * (1 + (ρ / ℓ) ^ (6 * M.α) * (ρ / s) ^ ((3 - M.α) / 2) * (M.size s y k + M.size s x₀ k))) ∂M.obsLaw s (.ofReal R) h

/-- `|b|_κ² = max{|b|_*², ℓ^{-α} Γ_κ^{R,h}[b]}` with `ℓ = ℓ_T(κ)` (line 6889). -/
def rateNormSq (c₁ T R : ℝ) (h : M.Fld) (κ : ℝ) (x₀ : TorusSite M.N) (b : M.Fld) : ℝ :=
  max (starNormSq (c₁ / 8) R x₀ b) (M.response (.ofReal R) h κ b b / M.length (.ofReal T) κ ^ M.α)

/-! ### Weighted means of functions of an observation -/

/-- `𝒲_s[f] = E_{R,h}[∑ₓ (1 + |x-x₀|/R)⁸ ς_{s,x}(h_s) f(x)²] ∈ [0,∞]` for a random function `f = f(h_s)` (line 7186). -/
def weightedSq (R : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (s : ℝ) (f : M.Fld → M.Fld) : ℝ≥0∞ :=
  ∫⁻ k, .ofReal (∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x k * f k x ^ 2) ∂M.obsLaw s (.ofReal R) h

/-- `𝒲_s` with the sum restricted to the sites of a set `S`: the contribution of these sites (lines 7278–7292). -/
def weightedSqOn (S : Set (TorusSite M.N)) (R : ℝ) (h : M.Fld) (x₀ : TorusSite M.N) (s : ℝ) (f : M.Fld → M.Fld) : ℝ≥0∞ :=
  M.weightedSq R h x₀ s fun k x => open Classical in if x ∈ S then f k x else 0

/-! ### The fast part minus the noise -/

/-- `f_s(h') = E_{s,h'}[Y_b] - ℓ^α ⟨b, h' - h - D_{s,R} m_s(h')⟩` (line 7296), for the fast part `Y_b` of the base `(R,h)` and the rate `κ`, and `ℓ = ℓ_T(κ)`. -/
def fastMinusNoise (T R : ℝ) (h : M.Fld) (κ s : ℝ) (b h' : M.Fld) : ℝ :=
  (∫ η, M.fast (.ofReal R) h κ b η ∂M.etaLaw (.ofReal s) h') -
    M.length (.ofReal T) κ ^ M.α * (b ⬝ᵥ (h' - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) h'))

/-! ### The lengths and functions of Sections 17.4 to 17.6 -/

/-- `R = Λ^k ℓ` with `ℓ = ℓ_T(κ)` (e.junc.setting, line 7175), the length of the base in Sections 17.4 to 17.6. -/
def farLength (J : JunctionConstants) (T κ : ℝ) : ℝ := J.Λ ^ J.k * M.length (.ofReal T) κ

/-- `r' = (ℓ R)^{1/2}` (e.junc.setting, line 7175). -/
def midLength (J : JunctionConstants) (T κ : ℝ) : ℝ := √(M.length (.ofReal T) κ * M.farLength J T κ)

/-- `r_* = Λ^{c₃k/4} ℓ` (e.junc.setting, line 7175). -/
def slowLength (J : JunctionConstants) (T κ : ℝ) : ℝ := J.Λ ^ (junctionC₃ * J.k / 4) * M.length (.ofReal T) κ

/-- `F_u(η) = ⟨K_R^{1/2} u, m_{s₀}(η) - E_{R,h}[m_{s₀}(η)]⟩` (line 7385). -/
def linearPart (R : ℝ) (h u η : M.Fld) : ℝ :=
  (M.smooth R *ᵥ u) ⬝ᵥ M.mean (.ofReal M.s₀) η - ∫ η', (M.smooth R *ᵥ u) ⬝ᵥ M.mean (.ofReal M.s₀) η' ∂M.etaLaw (.ofReal R) h

/-- `b̂ = K_{r'}^{1/2} G_R K_R^{1/2} u` (line 7397), for one cell. -/
def cellWave (J : JunctionConstants) (T κ : ℝ) (u : M.Fld) : M.Fld :=
  M.smooth (M.midLength J T κ) *ᵥ (M.cov (.ofReal (M.farLength J T κ)) *ᵥ (M.smooth (M.farLength J T κ) *ᵥ u))

/-- `F' = F_u - ℓ^{-α} Y_b` with `b = K_{r'}^{1/2} b̂` (line 7397), for one cell and the base `(R,h)`, `R = Λ^k ℓ`. -/
def cellRemainder (J : JunctionConstants) (T κ : ℝ) (h u η : M.Fld) : ℝ :=
  M.linearPart (M.farLength J T κ) h u η -
    M.length (.ofReal T) κ ^ (-M.α) * M.fast (.ofReal (M.farLength J T κ)) h κ (M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u) η

/-! ### Checks -/

/-- `a̲_T ≤ ā_T` (e.junc.env, line 6883), if `ā_T ≥ 0`, as it is for the lengths of `E_T`. -/
theorem slopeEnv_le {δ T s : ℝ} (hs : 4 * M.s₀ ≤ s) (h₀ : 0 < M.s₀) (ha : ∀ s' ∈ Set.Icc (4 * M.s₀) s, 0 ≤ M.invMobAt (.ofReal T) s') :
    M.slopeEnv δ T s ≤ M.invMobAt (.ofReal T) s := by
  have hs' : 0 < s := by linarith
  have hb : BddBelow (Set.range fun s' : Set.Icc (4 * M.s₀) s => (s / s') ^ δ * M.invMobAt (.ofReal T) s') := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s', rfl⟩
    have h1 : (0 : ℝ) < s' := by linarith [s'.2.1]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg hs'.le h1.le) _) (ha s' s'.2)
  refine (ciInf_le hb ⟨s, hs, le_rfl⟩).trans_eq ?_
  simp [div_self hs'.ne']

/-- `D_{R,R} = 0`. -/
theorem window_same {R : ℝ} (hR : 0 ≤ R) : M.window R (.ofReal R) = 0 := by
  ext x y
  simp [window, torusWindowMatrix, torusWindowKernel, torusCutKernelTop, ENNReal.toReal_ofReal hR]

/-- At `s = R` the coarser observation is the source `h`, so `u(h_s)` is the fixed function `u(h)` and `v = K_r^{1/2} u(h)`; this is how Lemma 17.2 is used at lines 7151 (through Lemma 17.4) and 7219. -/
theorem testVector_self {R : ℝ} (hR : 0 ≤ R) (r ρ : ℝ) (h : M.Fld) (u : M.Fld → M.Fld) (k : M.Fld) : M.testVector r R ρ R h u k = M.smooth r *ᵥ u h := by
  have h0 : M.coarseLaw R ρ R h k = Measure.dirac h := by
    simp [coarseLaw, M.window_same hR, centredGaussian, ProbabilityTheory.multivariateGaussian, Measure.map_const]
  funext x
  simp [testVector, h0]

end ObsModel

end Phi44Eps
