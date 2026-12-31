module

public import Phi44Eps.Defs.S18A.Constants
public import Phi44Eps.Defs.P1b.WavePacket

/-!
# The appendix: the Ising model with heat-bath dynamics (paper, lines 9338–9453)

* `HeatBathResponse.partConditioning.Stmt`, `.partSchur.Stmt`, `.partCriticalLimit.Stmt`: Lemma A.2.
* `ObservationToIsing.Stmt`: Lemma A.3.
* `HeatBathCost.partMobility.Stmt`, `.partPacket.Stmt`: the bounds in the proof of Theorem A.1 (line 9470); `S18A/Assembly` derives Theorem A.1 from them.

Here `g = ∞` and `b = -λ > 0`. The law of the spins is carried by the finitely many configurations with values `±√b` (`IsingHeatBathMatrix.Stmt`). So "all functions `F` of the spins" are the measurable `F : (𝕋_n → ℝ) → ℝ`: every function on the
configurations is the restriction of one of them. The form `𝓗`, the response, the generator and the semigroup are `heatBathForm`, `heatBathResponse`, `heatBathGenerator`, `heatBathSemigroup` of `P1b/HeatBath`.

The steps of the proofs with statements of their own are background in `FndB/HeatBathIsing`: `IsingHeatBathFlip` (e.heatbath.flip), `IsingHeatBathKernel` (e.heatbath.kernel), `IsingHeatBathBox`, `IsingWeakBonds`, `HeatBathFormOfMixture`,
`HeatBathSpectrum`, `GaussianSegment`; and `StieltjesTransformLimit` in `FndB/SpectralMeasure` (Helly's theorem).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps

/-! ### Lemma A.2 -/

/-- **Lemma A.2(i), The response of the heat-bath dynamics** (`l.heatbath.facts`, line 9363). Paper: "(i) `𝔼[𝓗_{r,h_r}(F)] ≤ 𝓗(F)` and `𝔼_{R,h}[𝓗_{r,h_r}(F)] ≤ 𝓗_{R,h}(F)` for `0 < r < R`, all `h` and all `F`."

Form. One formula for the bases `(∞,0)` and `(R,h)`; the mean over `h_r` is the integral over its law. On every torus, for every `b > 0`; the paper has `b < b_c`. The integrand is asserted to be integrable. -/
def HeatBathResponse.partConditioning.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ (lam : ℝ) (N : ℕ) [NeZero N], lam < 0 → ∀ (r : ℝ) (R : ℝ≥0∞) (h : TorusField N), 0 < r → ENNReal.ofReal r < R → IsChainBase R h →
    ∀ F : TorusField N → ℝ, Measurable F →
      Integrable (fun k => heatBathForm (torusCutLaw N ε ⊤ lam r k) F) (torusObsLaw N ε ⊤ lam r R h) ∧
      ∫ k, heatBathForm (torusCutLaw N ε ⊤ lam r k) F ∂torusObsLaw N ε ⊤ lam r R h ≤ heatBathForm (torusCutLawTop N ε ⊤ lam R h) F

/-- **Lemma A.2(ii), The response of the heat-bath dynamics** (`l.heatbath.facts`, line 9363). Paper: "(ii) `0 ≤ Γ^H_κ[v] ≤ L^H(κ)^α |v|²` for all `κ > 0` and all `v`."

Form. `L^H(κ)^α` is `Γ^H_κ[v₀]` by definition (line 9351), and it is written so. On every torus, for every `b > 0`. -/
def HeatBathResponse.partSchur.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ (lam : ℝ) (N : ℕ) [NeZero N], lam < 0 → ∀ (κ : ℝ) (v : TorusField N), 0 < κ →
    0 ≤ torusHeatBathResponse ε lam N κ v ∧ torusHeatBathResponse ε lam N κ v ≤ torusHeatBathResponse ε lam N κ (zeroWave N) * sqNorm v

/-- **Lemma A.2(iii), The response of the heat-bath dynamics** (`l.heatbath.facts`, line 9363). Paper: "(iii) Let `v = v₀` or `v = v_L`. In the critical limit `Γ^H_κ[v]` converges for every `κ > 0`, to the response of the heat-bath process of the critical field on
`ℤ³`. There is a finite measure `ϱ` on `[0,∞)` such that the limit is `∫ (κ+x)⁻¹ ϱ(dx)` for every `κ`."

Form.
* The limits are `criticalHeatBathZero ε κ` and `criticalHeatBathPacket ε v κ`, the numbers of Theorem A.1. The paper defines the critical dynamics on `ℤ³` by these limits (line 9353), so the words "to the response of the heat-bath process" add no claim here: they are the name
  of the limit.
* `v_L` is replaced by any `v ∈ ℓ¹(ℤ³)`, `v_L ∈ ℓ¹` by `PacketWaveNorms.Stmt`. The proof (e.heatbath.kernel) is the same.
* `ϱ` is a measure on `ℝ` with `ϱ((-∞,0)) = 0`. The statement does not claim that the spectral measures of the tori converge to `ϱ` with their mass (line 9411, "Helly's theorem"). In fact no mass
  escapes, since their first moments are uniformly bounded, but this is not used. -/
def HeatBathResponse.partCriticalLimit.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5),
    ((∀ κ : ℝ, 0 < κ → Tendsto (fun p : ℝ × ℕ+ => torusHeatBathResponse ε p.1 p.2 κ (zeroWave p.2)) (criticalLimit ε ⊤) (𝓝 (criticalHeatBathZero ε κ))) ∧
      ∃ ϱ : Measure ℝ, IsFiniteMeasure ϱ ∧ ϱ (Set.Iio 0) = 0 ∧ ∀ κ : ℝ, 0 < κ → criticalHeatBathZero ε κ = ∫ x, (κ + x)⁻¹ ∂ϱ) ∧
    ∀ v : Field, Summable (fun x => |v x|) →
      (∀ κ : ℝ, 0 < κ → Tendsto (fun p : ℝ × ℕ+ => torusHeatBathResponse ε p.1 p.2 κ (periodize p.2 v)) (criticalLimit ε ⊤) (𝓝 (criticalHeatBathPacket ε v κ))) ∧
      ∃ ϱ : Measure ℝ, IsFiniteMeasure ϱ ∧ ϱ (Set.Iio 0) = 0 ∧ ∀ κ : ℝ, 0 < κ → criticalHeatBathPacket ε v κ = ∫ x, (κ + x)⁻¹ ∂ϱ

/-! ### Lemma A.3 -/

/-- **Lemma A.3, From the observation to the Ising spins** (`l.heatbath.transfer`, line 9414). Paper: "There is an absolute constant `C` such that the following holds on every torus that is good up to `R`. (i) `L^H(κ) ≤ C ℓ_∞(κ)` for every `κ > 0`. (ii) For
`4s₀ ≤ r ≤ R`, all `h, p̂ : 𝕋_n → ℝ` and all functions `F` of the spins, with `p = K_r^{1/2}p̂`, `cov_{r,h}(⟨p,φ⟩,F)² ≤ C N_r r^{2α} ∑ₓ ς_{r,x}(h) p̂(x)² 𝓗_{r,h}(F)`."

Form. The constant depends on `s₀` (it contains `b ≤ 2/θ`, `θ = d_{s₀}`, and a length `r₀ ≤ s₀`), which is fixed and absolute; it is a function `C` of `s₀`, chosen before `R_*`, `ε_*` and the model. The numbers `k`, `Λ` do not enter. (ii) is an inequality in `[0,∞]`. -/
def ObservationToIsing.Stmt : Prop :=
  ∀ K₀ : GoodTorusConstants, ∃ C : ℝ → ℝ, (∀ s, 0 < C s) ∧ ∃ gbar₀ : ℝ, 0 < gbar₀ ∧ ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (M : ObsModel) (gbar Rmax : ℝ), gbar ≤ gbar₀ → ObsSetting K₀ Rstar εstar gbar Rmax M → M.g = ⊤ →
      (∀ κ : ℝ, 0 < κ → responseLength M.ε (fun κ' => torusHeatBathResponse M.ε M.lam M.N κ' (zeroWave M.N)) κ ≤ C M.s₀ * M.length ⊤ κ) ∧
      ∀ r : ℝ, 4 * M.s₀ ≤ r → r ≤ Rmax → ∀ (h p : M.Fld) (F : M.Fld → ℝ), Measurable F →
        let μ := torusCutLaw M.N M.ε M.g M.lam r h
        ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), F; μ] ^ 2) ≤
          .ofReal (C M.s₀) * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h p * heatBathForm μ F)

/-! ### The bounds in the proof of Theorem A.1 -/

/-- **The inverse mobility of the heat-bath dynamics and the critical cost** (intermediate statement in the proof of Theorem A.1, last display). Paper: "Since `r` is arbitrary, `L^H(κ) → ∞`"; "For small `κ` […] `c N^c_{L^H(κ)} ≤ a^H(κ) ≤ C N^c_{L^H(κ)}`."

Form. As Proposition 18.6, at `g = ∞`, for the critical limits `criticalHeatBathZero`. Both constants depend on `s₀` only. -/
def HeatBathCost.partMobility.Stmt : Prop :=
  ForCriticalSettings fun C ε S => ∀ s₀ : ℝ, S ⊤ s₀ →
    let L : ℝ → ℝ := responseLength ε (criticalHeatBathZero ε)
    let a : ℝ → ℝ := responseInvMobility (criticalHeatBathZero ε)
    (∀ κ : ℝ, 0 < κ → 0 < criticalHeatBathZero ε κ) ∧ Tendsto L (𝓝[>] 0) atTop ∧
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), criticalCost ε ⊤ s₀ (L κ) ≤ .ofReal (C s₀ * a κ) ∧ .ofReal (a κ) ≤ .ofReal (C s₀) * criticalCost ε ⊤ s₀ (L κ)

/-- **The half-time of the heat-bath dynamics and the critical cost** (intermediate statement in the proof of Theorem A.1, last display). Paper: "Hence `τ_L^H` exists and is unique"; "For […] large `L`, […] `c L^α N_L^c ≤ τ_L^H ≤ C L^α N_L^c`."

Form. As Proposition 18.6: the constant `C'` of the upper bound and the threshold for `L` may depend on `ψ`. -/
def HeatBathCost.partPacket.Stmt : Prop :=
  ForCriticalSettings fun C ε S => ∀ s₀ : ℝ, S ⊤ s₀ → ∀ ψ : PacketProfile, ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ L : ℝ in atTop,
    (∃! τ : ℝ, IsHeatBathHalfTime ε (packetWave ψ L) τ) ∧ ∀ τ : ℝ, IsHeatBathHalfTime ε (packetWave ψ L) τ →
      .ofReal (L ^ alphaExp ε) * criticalCost ε ⊤ s₀ L ≤ .ofReal (C s₀ * τ) ∧ .ofReal τ ≤ .ofReal (C' * L ^ alphaExp ε) * criticalCost ε ⊤ s₀ L

end Phi44Eps
