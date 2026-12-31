module

public import Phi44Eps.Defs.S18A.Constants
public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Defs.S15.Response
public import Phi44Eps.Defs.P1b.WavePacket

/-!
# Sections 18.3 to 18.5: the critical cost, the law without cutoff, the spins (paper, lines 7817–8000)

* `CriticalCostComparison.Stmt`: e.exist.slow for the critical costs.
* `CriticalCostExponent.Stmt`: Proposition 18.3.
* `UncutRate.Stmt`: Lemma 18.4.
* `ObservationToSpins.partLength.Stmt`, `.partCovariance.Stmt`: Lemma 18.5.
* `PacketIsSmooth.Stmt`: a background fact on the wave packet.
* `SpinDynamicsCost.partMobility.Stmt`, `.partPacket.Stmt`: Proposition 18.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps

/-! ### The critical cost -/

/-- **The critical cost grows slowly** (e.exist.slow, line 7829, "and the same holds for the critical costs"). Paper: "`c N_r ≤ N_R ≤ C (R/r)^{Cḡ} N_r` and `c ≤ N_r < ∞`" for `4s₀ ≤ r ≤ R`.

Form. The exponent `Cḡ` is any `q > 0`: `ḡ` is chosen after `q`. The constants are read at `s₀` (see `ForCriticalSettings`). -/
def CriticalCostComparison.Stmt : Prop :=
  ∀ q : ℝ, 0 < q → ForCriticalSettings fun C ε S => ∀ (g : ℝ≥0∞) (s₀ : ℝ), 0 < g → S g s₀ → ∀ r R : ℝ, 4 * s₀ ≤ r → r ≤ R →
    criticalCost ε g s₀ r ≤ .ofReal (C s₀) * criticalCost ε g s₀ R ∧ criticalCost ε g s₀ R ≤ .ofReal (C s₀ * (R / r) ^ q) * criticalCost ε g s₀ r ∧
    .ofReal (C s₀)⁻¹ ≤ criticalCost ε g s₀ r ∧ criticalCost ε g s₀ r < ⊤

/-- **Proposition 18.3, Growth of the critical cost** (`p.exist.growth`, line 7834). Paper: "For `0 < ε < ε_*` there is a number `γ(ε) ≥ 0` such that, for every `0 < g ≤ ∞`, `lim_{R→∞} log N_R^c / log R = γ(ε)`."

Form. `γ` is chosen before `g` and `s₀`; it does not depend on `s₀` because the static correlation does not (line 7583). That `N_R^c` is positive and finite is asserted (rule J). The number is `mobilityExponent ε`, the `γ(ε)` of Theorem G, which is
defined by the dynamics of the spins at `g = 1`: this follows from Proposition 18.6 at `g = 1` and is proved in `S18A/Assembly`, inside the proofs of Theorems G and A.1. -/
def CriticalCostExponent.Stmt : Prop :=
  ForCriticalSettings fun _ ε S => ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (g : ℝ≥0∞) (s₀ : ℝ), 0 < g → S g s₀ →
    (∀ R : ℝ, 4 * s₀ ≤ R → criticalCost ε g s₀ R ∈ Set.Ioo 0 ⊤) ∧
    Tendsto (fun R : ℝ => Real.log (criticalCost ε g s₀ R).toReal / Real.log R) atTop (𝓝 γ)

/-! ### Lemma 18.4 -/

/-- **Lemma 18.4, A rate for the law without cutoff** (`l.exist.uncut`, line 7875). Paper: "Let `0 < g ≤ ∞`. For every `R ≥ C` there is `R' < ∞` such that on every torus that is good up to `R'` there is a rate `κ_R > 0` with `ℓ_∞(κ_R) ≤ R` and
`a_∞(κ_R) ≥ c N_R`."

Form. `c = C⁻¹`, and "`R ≥ C`" is `R ≥ C s₀`: the constant of the paper may depend on `s₀` (line 7565). `C` is chosen after `k`, `Λ`. The length `R'` is chosen after `ε`, `g`, `s₀`, `R` and before the mass and the side; the paper's proof gives one that depends on `R`
and `α` only. "Good up to `R'`" is: good up to some `R_max ≥ R'`. (For `R_max = R'` alone the statement would be trivial, with an `R'` for which the setting is impossible.) The rate `κ_R` depends on the torus. -/
def UncutRate.Stmt : Prop :=
  ∀ K₀ : GoodTorusConstants, ∀ᶠ k in atTop, ∀ᶠ Λ in atTop, ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ, ∀ Rstar : ℝ, r₀ ≤ Rstar → ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ε : ℝ) (g : ℝ≥0∞) (s₀ R : ℝ), C * s₀ ≤ R → ∃ R' : ℝ, ∀ (lam : ℝ) (N : ℕ) [NeZero N] (Rmax : ℝ), R' ≤ Rmax →
      let M : ObsModel := ObsModel.mk ε g lam N s₀
      ObsSetting K₀ Rstar εstar (JunctionConstants.gbar ⟨k, Λ, s₀⟩) Rmax M →
        ∃ κ : ℝ, 0 < κ ∧ M.length ⊤ κ ≤ R ∧ M.cost R ≤ .ofReal (C * M.invMob ⊤ κ)

/-! ### Lemma 18.5 -/

/-- **Lemma 18.5(i), From the observation to the spins** (`l.exist.transfer`, line 7912). Paper: "Let `0 < g < ∞`. […] (i) `L(κ) ≤ ℓ_∞(κ)` for every `κ > 0`."

Form. The proof uses no constant and no property of good tori, so the statement is for all admissible data with `g < ∞`. `L(κ)^α = Γ_κ[v₀]` on the torus (line 5806), with the minimum (e.vol.min) for `Γ_κ`. -/
def ObservationToSpins.partLength.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → M.g < ⊤ → ∀ κ : ℝ, 0 < κ →
    responseLength M.ε (fun κ' => torusSpinResponse M.ε M.g M.lam M.N κ' (zeroWave M.N)) κ ≤ M.length ⊤ κ

/-- **Lemma 18.5(ii), From the observation to the spins** (`l.exist.transfer`, line 7912). Paper: "Let `0 < g < ∞`. There is `C_g < ∞`, which depends on `g` and `ε` only, such that the following holds on every torus that is good up to `R` and has a mass
`λ ∈ (λ_c, λ_c+1)`. […] (ii) For `4s₀ ≤ r ≤ R`, all `h, p̂ : 𝕋_n → ℝ` and all smooth functions `F` of the spins with compact support, with `p = K_r^{1/2}p̂`,
`cov_{r,h}(⟨p,φ⟩, F)² ≤ C_g N_r r^{2α} ∑ₓ ς_{r,x}(h) p̂(x)² 𝔼_{r,h}[|∂F|²]`."

Form. In `[0,∞]`, since `N_r` is a number there. `C_g` depends on `ε`, `g` and `s₀` (line 7944: `C_g = 2θ exp(2(2+|λ_c|)/θ)`), and not on the torus, `λ`, `r`, `h`. `λ > λ_c` is a part of the setting. The numbers `k`, `Λ` do not enter. -/
def ObservationToSpins.partCovariance.Stmt : Prop :=
  ∀ K₀ : GoodTorusConstants, ∃ gbar₀ : ℝ, 0 < gbar₀ ∧ ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ε : ℝ) (g : ℝ≥0∞) (s₀ : ℝ), g < ⊤ → ∃ Cg : ℝ, 0 < Cg ∧ ∀ (lam : ℝ) (N : ℕ) [NeZero N] (gbar Rmax : ℝ),
      let M : ObsModel := ObsModel.mk ε g lam N s₀
      gbar ≤ gbar₀ → ObsSetting K₀ Rstar εstar gbar Rmax M → lam < criticalMass ε g + 1 →
        ∀ r : ℝ, 4 * s₀ ≤ r → r ≤ Rmax → ∀ (h p : TorusField N) (F : SpinTestFunction (TorusSite N)),
          let μ := torusCutLaw N ε g lam r h
          ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), F.1; μ] ^ 2) ≤
            .ofReal Cg * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h p * dirichletEnergy 1 μ F.1)

/-! ### Proposition 18.6 -/

/-- **The wave packet is a smoothed function** (background; line 7987, in the proof of Proposition 18.6, and again for Theorem A.1). Paper: "The Fourier transform of `v_L` vanishes at momenta larger than `1.1/L`. On its support the multiplier of `K_r^{1/2}` is at
least `e^{-C₉²}`, so `v_L = K_r^{1/2}p̂` with `|p̂| ≤ e^{C₉²} ≤ C`", where `r = C₉L`.

Form. On every torus, for the periodisation of `v_L`; `c` is `C₉`, and `C` depends on `c` only. The norm of the periodisation tends to `|v_L| = 1` as the side tends to infinity, because `v_L ∈ ℓ¹(ℤ³)`. -/
def PacketIsSmooth.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ (ψ : PacketProfile) (L : ℝ), 1 ≤ L →
    (∀ (N : ℕ) [NeZero N], ∃ p : TorusField N, halfSmoothMatrix N (c * L) *ᵥ p = periodize N (packetWave ψ L) ∧ sqNorm p ≤ C * sqNorm (periodize N (packetWave ψ L))) ∧
    Tendsto (fun N : ℕ+ => sqNorm (periodize N (packetWave ψ L))) atTop (𝓝 1)

/-- **Proposition 18.6, The dynamics of the spins** (`p.exist.spins`, line 7947), the inverse mobility. Paper: "Let `0 < g < ∞`, and let `a(κ)`, `L(κ)` and `τ_L` belong to the critical dynamics on `ℤ³`. There is `C_g < ∞`, which depends on `g` and `ε` only, such
that for all sufficiently small `κ > 0` […] `c N^c_{L(κ)} ≤ a(κ) ≤ C_g N^c_{L(κ)}`."

Form. For every solution of the critical dynamics; `C_g` is chosen before the solution. `c = C(s₀)⁻¹` depends on `s₀` only. Inequalities in `[0,∞]`; the first one contains `N^c_{L(κ)} < ∞`. -/
def SpinDynamicsCost.partMobility.Stmt : Prop :=
  ForCriticalSettings fun C ε S => ∀ (g : ℝ≥0∞) (s₀ : ℝ), 0 < g → g < ⊤ → S g s₀ → ∃ Cg : ℝ, 0 < Cg ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ᶠ κ in 𝓝[>] (0 : ℝ),
        criticalCost ε g s₀ (relaxLength ε φ P κ) ≤ .ofReal (C s₀ * invMobility φ P κ) ∧
        .ofReal (invMobility φ P κ) ≤ .ofReal Cg * criticalCost ε g s₀ (relaxLength ε φ P κ)

/-- **Proposition 18.6, The dynamics of the spins** (`p.exist.spins`, line 7947), the wave packet. Paper: "[…] and all sufficiently large `L` […] `c L^α N^c_L ≤ τ_L ≤ C_g L^α N^c_L`."

Form. As in the first part. The profile `ψ` is fixed in the paper, and constants may depend on it (line 5935): here `C_g` and the threshold for `L` do, and `C(s₀)` does not, since the lower bound for `V_L` in Lemma 15.11 does not. The half-time is quantified
over: the bounds hold for every `τ` that solves (e.packet) for `v_L`; Lemma 15.11 says that there is exactly one. -/
def SpinDynamicsCost.partPacket.Stmt : Prop :=
  ForCriticalSettings fun C ε S => ∀ (g : ℝ≥0∞) (s₀ : ℝ), 0 < g → g < ⊤ → S g s₀ → ∀ ψ : PacketProfile, ∃ Cg : ℝ, 0 < Cg ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ᶠ L : ℝ in atTop, ∀ τ : ℝ, IsHalfTime φ P (packetWave ψ L) τ →
        .ofReal (L ^ alphaExp ε) * criticalCost ε g s₀ L ≤ .ofReal (C s₀ * τ) ∧ .ofReal τ ≤ .ofReal (Cg * L ^ alphaExp ε) * criticalCost ε g s₀ L

end Phi44Eps
