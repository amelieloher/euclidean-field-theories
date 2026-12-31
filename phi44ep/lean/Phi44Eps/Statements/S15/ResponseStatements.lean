module

public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Defs.S15.Response
public import Phi44Eps.Defs.P1b.WavePacket

/-!
# The response: Lemmas 15.7, 15.10 and 15.11 (paper, lines 5719–5809 and 5894–5964)

* `ResponseKernel.partTorus.Stmt`, `.partCritical.Stmt`, `.partLimit.Stmt`: Lemma 15.7.
* `ResponseSpectrum.Stmt`: the unnumbered facts e.vol.spectral, e.vol.quadratic and e.vol.schur, on tori and for the critical dynamics.
* `ResponseLimits.Stmt`: line 5809, the numbers `L(κ)`, `a(κ)` and `Γ_κ[v]` on tori converge to those of the critical dynamics.
* `MobilityOfResponse.Stmt`: the last claim of Theorem F (lines 5797–5807) and e.vol.length.
* `ResponseRateDependence.partCritical.Stmt`, `.partTorus.Stmt`: Lemma 15.10. `WavePacketResponse.*`: Lemma 15.11.

**Which numbers.** For the critical dynamics `Γ_κ` is `responseKernel φ P κ`, `Γ_κ[v]` is `responseForm φ P κ v`, and `L(κ)`, `a(κ)` are `relaxLength ε φ P κ`, `invMobility φ P κ`. They are functions of a solution `φ` on a
probability space; all solutions give the same numbers (Proposition 15.6). On a torus the later sections use `torusSpinResponse ε g lam n κ v`, the minimum of the energy; by Lemma 15.8 it is `Γ_κ[v]` for every
stationary dynamics on the torus. Critical limits are stated for it, since no solution has to be chosen.

**Range of `ε`.** Lemma 15.7 uses Section 5 and Proposition 15.6 only, so it is stated for `0 < ε ≤ 1/5`; Lemmas 15.10 and 15.11 use good tori and have `0 < ε < ε_*`. The number `R_*` does not occur in them, so they
have the form `∃ εstar > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-! ### Lemma 15.7 -/

/-- **Lemma 15.7, The response kernel** (`l.vol.response`, line 5719), on a torus. Paper: "Let `0 < ε < ε_*`, `0 < g < ∞` and `κ > 0`. For the stationary dynamics on a torus, and for the critical dynamics on `ℤ³`, the numbers
`Γ_κ(x-y) ≔ ∫₀^∞ e^{-κt}(-∂ₜ 𝔼[φ(0,x)φ(t,y)]) dt` are nonnegative, `Γ_κ` is even, and `0 < ∑ₓ Γ_κ(x) ≤ 1/κ`."

Form. For every real mass `λ` (the first step of the proof does not use `λ > λ_c`). `HasResponse` says that the expectations, derivatives and integrals exist; `IsNonnegativeResponse` contains that `Γ_κ` is a function of `x - y`. -/
def ResponseKernel.partTorus.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n],
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n),
      IsTorusDynamics ε g lam n W φ P → ∀ κ : ℝ, 0 < κ → HasResponse φ P κ ∧ IsNonnegativeResponse κ (responseKernel φ P κ)

/-- **Lemma 15.7, The response kernel** (`l.vol.response`, line 5719), for the critical dynamics on `ℤ³`: the same claims. -/
def ResponseKernel.partCritical.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field),
      IsCriticalDynamics ε g W φ P → ∀ κ : ℝ, 0 < κ → HasResponse φ P κ ∧ IsNonnegativeResponse κ (responseKernel φ P κ)

/-- **Lemma 15.7, The response kernel** (`l.vol.response`, line 5719), the critical limit. Paper: "In the critical limit `∑_{x ∈ 𝕋_n} |Γ_κ(x) - Γ̄_κ(x)| → 0`, where `Γ_κ` belongs to `𝕋_n` and `Γ̄_κ` to the critical dynamics on
`ℤ³`."

Form. A function on the torus is a function on its cube, so `Γ̄_κ` is read at the representative `torusRep x`. The bound `η` holds close to criticality for every stationary dynamics on the torus, on every
probability space. -/
def ResponseKernel.partLimit.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ κ : ℝ, 0 < κ → ∀ η > (0 : ℝ), CloseToCriticality ε g fun lam n =>
        ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : TorusSite n → ℝ≥0 → Ω' → ℝ) (φ' : ℝ≥0 → Ω' → TorusField n),
          IsTorusDynamics ε g lam n W' φ' P' → ∑ x : TorusSite n, |responseKernel φ' P' κ 0 x - responseKernel φ P κ 0 (torusRep x)| ≤ η

/-! ### The spectral measure -/

/-- The formulas (e.vol.spectral), (e.vol.quadratic) and (e.vol.schur) for the function `X_v = ⟨v,φ⟩` of a process `φ` of fields on a group `X` of sites, with the spectral measure `σ = σ_v`. -/
structure IsResponseSpectrum {Ω X : Type*} [MeasurableSpace Ω] [AddGroup X] (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) (v : X → ℝ) (σ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure σ
  nonneg : σ (Set.Iio 0) = 0
  /-- `X_v(0) X_v(t)` is integrable, and `𝔼[X_v(0)X_v(t)] = ∫ e^{-ut} σ(du)` (line 5740). -/
  integrable : ∀ t : ℝ≥0, Integrable (fun ω => fieldPairing v (φ 0 ω) * fieldPairing v (φ t ω)) P
  corr : ∀ t : ℝ≥0, observableCorr φ P (fieldPairing v) (fieldPairing v) t = ∫ u, Real.exp (-u * t) ∂σ
  /-- `∫ u σ(du) = |v|²` (lines 5740, 5903). -/
  first_moment : Integrable (fun u : ℝ => u) σ ∧ Summable (fun x => v x ^ 2) ∧ ∫ u, u ∂σ = ∑' x, v x ^ 2
  /-- `Γ_κ[v]` is an absolutely convergent series, and the two formulas (e.vol.quadratic) hold (line 5780). -/
  summable : ∀ κ : ℝ, 0 < κ → Summable fun p : X × X => v p.1 * responseKernel φ P κ p.1 p.2 * v p.2
  quadratic : ∀ κ : ℝ, 0 < κ → responseForm φ P κ v = ∫ u, u / (u + κ) ∂σ
  parts : ∀ κ : ℝ, 0 < κ → responseForm φ P κ v = observableCorr φ P (fieldPairing v) (fieldPairing v) 0 -
    κ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * observableCorr φ P (fieldPairing v) (fieldPairing v) t
  /-- (e.vol.schur), line 5786. -/
  schur : ∀ κ : ℝ, 0 < κ → 0 ≤ responseForm φ P κ v ∧ responseForm φ P κ v ≤ (∑' x, v x ^ 2) * ∑' x, responseKernel φ P κ 0 x

/-- **The spectral measure of `X_v`** (unnumbered facts e.vol.spectral, e.vol.parts, e.vol.quadratic, e.vol.schur, lines 5740–5788). Paper: "`𝔼[X_v(0)X_v(t)] = ∫ e^{-ut} σ_v(du)` and `∫ u σ_v(du) = |v|²`"; "on a torus and for the
critical dynamics, `Γ_κ[v] = 𝔼[X_v(0)²] - κ∫₀^∞ e^{-κt} 𝔼[X_v(0)X_v(t)] dt = ∫ u/(u+κ) σ_v(du)`"; "`0 ≤ Γ_κ[v] ≤ |v|² ∑ₓ Γ_κ(x)`".

Form. The first moment for the critical dynamics is Step 1 of the proof of Lemma 15.10 (line 5897). It needs `v ∈ ℓ¹(ℤ³)`; on a torus `v` is arbitrary. The measure `σ_v` is determined by its Laplace transform. -/
def ResponseSpectrum.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    (∀ (lam : ℝ) (n : ℕ) [NeZero n] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n),
      IsTorusDynamics ε g lam n W φ P → ∀ v : TorusField n, ∃ σ : Measure ℝ, IsResponseSpectrum φ P v σ) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field),
      IsCriticalDynamics ε g W φ P → ∀ v : Field, Summable (fun x => |v x|) → ∃ σ : Measure ℝ, IsResponseSpectrum φ P v σ

/-- **The responses on tori converge** (unnumbered fact, line 5809). Paper: "By Lemma 15.7 the numbers `a(κ)` and `L(κ)` on `𝕋_n` converge in the critical limit to those of the critical dynamics, and so does `Γ_κ[v]` for every
`v ∈ ℓ¹(ℤ³)`."

Form. On the torus `L(κ)^α = Γ_κ[v₀]` (e.vol.length) and `a(κ) = 1/(κL(κ)^α)`, and the numbers are the minima `torusSpinResponse`. The limit `∑ₓ Γ̄_κ(x)` is positive by Lemma 15.7, so `L` and `a`, which are continuous
functions of it, converge too; this is asserted. By this statement `criticalZeroResponse` of P1b is a literal limit that exists. -/
def ResponseLimits.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ κ : ℝ, 0 < κ →
        Tendsto (fun q : ℝ × ℕ+ => torusSpinResponse ε g q.1 q.2 κ (zeroWave q.2)) (criticalLimit ε g) (𝓝 (∑' x, responseKernel φ P κ 0 x)) ∧
        Tendsto (fun q : ℝ × ℕ+ => responseLength ε (fun κ' => torusSpinResponse ε g q.1 q.2 κ' (zeroWave q.2)) κ) (criticalLimit ε g) (𝓝 (relaxLength ε φ P κ)) ∧
        Tendsto (fun q : ℝ × ℕ+ => responseInvMobility (fun κ' => torusSpinResponse ε g q.1 q.2 κ' (zeroWave q.2)) κ) (criticalLimit ε g) (𝓝 (invMobility φ P κ)) ∧
        ∀ v : Field, Summable (fun x => |v x|) →
          Tendsto (fun q : ℝ × ℕ+ => torusSpinResponse ε g q.1 q.2 κ (periodize q.2 v)) (criticalLimit ε g) (𝓝 (responseForm φ P κ v))

/-- **The mobility is the sum of the response kernel** (proof of Theorem F, lines 5797–5803, and e.vol.length, line 5806). Paper: "Since `Γ_κ` is summable, this converges to `κ∑_z Γ_κ(z)`, which lies in `(0,1]`"; "So
`1/a(κ) = κ∑ₓ Γ_κ(x)` for the critical dynamics"; "`L(κ)^α = ∑ₓ Γ_κ(x)`". `HasMobility` is the last claim of Theorem F. -/
def MobilityOfResponse.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ κ : ℝ, 0 < κ → HasMobility φ P κ ∧ dynMobility φ P κ = κ * ∑' x, responseKernel φ P κ 0 x ∧ relaxLength ε φ P κ ^ alphaExp ε = ∑' x, responseKernel φ P κ 0 x

/-! ### Lemma 15.10 -/

/-- **Lemma 15.10, Dependence on the rate** (`l.vol.rate`, line 5894), the critical dynamics. Paper: "For the critical dynamics and every `v ∈ ℓ¹(ℤ³)`, `v ≠ 0`, the function `κ ↦ Γ_κ[v]` is continuous and strictly decreasing on
`(0,∞)`. It tends to `𝔼[X_v²]` as `κ ↓ 0` and to zero as `κ → ∞`. The function `L(κ)` is continuous and strictly decreasing, `κL(κ)^α` is nondecreasing, and `L(κ) → ∞` as `κ ↓ 0`."

Form. `𝔼[X_v²]` is the variance for the critical field. The proof uses good tori of every length `r ≥ R_*` for one admissible choice of `R_*`, which does not occur in the statement. -/
def ResponseRateDependence.partCritical.Stmt : Prop :=
  ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      (∀ v : Field, Summable (fun x => |v x|) → v ≠ 0 →
        ContinuousOn (fun κ => responseForm φ P κ v) (Set.Ioi 0) ∧ StrictAntiOn (fun κ => responseForm φ P κ v) (Set.Ioi 0) ∧
        MemLp (fieldPairing v) 2 (criticalLaw ε g) ∧
        Tendsto (fun κ => responseForm φ P κ v) (𝓝[>] 0) (𝓝 (∫ ψ, fieldPairing v ψ ^ 2 ∂criticalLaw ε g)) ∧
        Tendsto (fun κ => responseForm φ P κ v) atTop (𝓝 0)) ∧
      ContinuousOn (relaxLength ε φ P) (Set.Ioi 0) ∧ StrictAntiOn (relaxLength ε φ P) (Set.Ioi 0) ∧
      MonotoneOn (fun κ => κ * relaxLength ε φ P κ ^ alphaExp ε) (Set.Ioi 0) ∧ Tendsto (relaxLength ε φ P) (𝓝[>] 0) atTop

/-- **Lemma 15.10, Dependence on the rate** (`l.vol.rate`, line 5894), on a torus. Paper: "On every torus `Γ_κ[v]` and `L(κ)` are nonincreasing in `κ`, and `κL(κ)^α` is nondecreasing."

Form. For every real mass and `0 < g < ∞`, with the minima `torusSpinResponse` and `L(κ)^α = Γ_κ[v₀]`. -/
def ResponseRateDependence.partTorus.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n],
    let L : ℝ → ℝ := responseLength ε fun κ => torusSpinResponse ε g lam n κ (zeroWave n)
    (∀ v : TorusField n, AntitoneOn (fun κ => torusSpinResponse ε g lam n κ v) (Set.Ioi 0)) ∧
    AntitoneOn L (Set.Ioi 0) ∧ MonotoneOn (fun κ => κ * L κ ^ alphaExp ε) (Set.Ioi 0)

/-! ### Lemma 15.11 -/

/-- **Lemma 15.11, The wave packet** (`l.vol.packet`, line 5937), the size of the variance. Paper: "Let `0 < ε < ε_*`. For `0 < g ≤ ∞` and `L ≥ C`, `c L^α ≤ V_L ≤ C L^α`."; line 5935: "Constants may depend on the profile `ψ`, which is
fixed."

Form. `ε_*`, `c` and the threshold `L₀` do not depend on `ψ`; only the upper constant does. This is what Theorem G needs, where `ε_*` is chosen before `ψ` (`DynamicExponentExists.Stmt`), and the proof gives it: `ψ` enters the lower
bound only by its support in `{|q| ≤ 1.1}` and by `|v_L| = 1`, and the upper bound by `‖v_L‖_{ℓ¹} ≤ C_ψ L^{3/2}`. `V_L` is the variance for the critical field (all `0 < g ≤ ∞`). -/
def WavePacketResponse.partVariance.Stmt : Prop :=
  ∃ c L₀ εstar : ℝ, 0 < c ∧ 1 ≤ L₀ ∧ 0 < εstar ∧ ∀ ψ : PacketProfile, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → ∀ L : ℝ, L₀ ≤ L →
    let v := packetWave ψ L
    MemLp (fieldPairing v) 2 (criticalLaw ε g) ∧
    c * L ^ alphaExp ε ≤ ∫ φ, fieldPairing v φ ^ 2 ∂criticalLaw ε g ∧ ∫ φ, fieldPairing v φ ^ 2 ∂criticalLaw ε g ≤ C * L ^ alphaExp ε

/-- **Lemma 15.11, The wave packet** (`l.vol.packet`, line 5937), the half-time. Paper: "For `0 < g < ∞` and every `L ≥ 1` equation (e.packet) has exactly one solution `τ_L ∈ (0,∞)`, and `τ_L ≥ V_L`."; line 5783: "equation (e.packet) for the
half-time of a wave packet is `Γ_{1/τ_L}[v_L] = ½V_L`".

Form. `HasPacketCorr` and `∃!` are the clauses of Theorem G. `0 < V_L` is asserted, and `V_L = 𝔼[X_L(0)²]` is the variance for the critical field. `ε_*` does not depend on `ψ`. -/
def WavePacketResponse.partHalfTime.Stmt : Prop :=
  ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ (ψ : PacketProfile) (L : ℝ), 1 ≤ L →
        let v := packetWave ψ L
        let V := ∫ χ, fieldPairing v χ ^ 2 ∂criticalLaw ε g
        HasPacketCorr φ P v ∧ packetCorr φ P v 0 = V ∧ 0 < V ∧ (∃! τ : ℝ, IsHalfTime φ P v τ) ∧
        ∀ τ : ℝ, 0 < τ → (IsHalfTime φ P v τ ↔ responseForm φ P (1 / τ) v = 1 / 2 * V) ∧ (IsHalfTime φ P v τ → V ≤ τ)

/-- **Lemma 15.11, The wave packet** (`l.vol.packet`, line 5937), the critical limits. Paper: "In the critical limit the variance of `X_{v_L}` and the numbers `Γ_κ[v_L]` on `𝕋_n` converge to `V_L` and `Γ_κ[v_L]` on `ℤ³`."

Form. `v_L` acts on the torus through its periodisation. The variance is for `0 < g ≤ ∞`, the response for `0 < g < ∞`. Both are the case `v = v_L` of `CriticalLimitOfMoments.Stmt` and `ResponseLimits.Stmt`, since
`v_L ∈ ℓ¹(ℤ³)` for `L ≥ 1` (`PacketWaveNorms.Stmt`), so the range is `0 < ε ≤ 1/5`. -/
def WavePacketResponse.partLimit.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → ∀ (ψ : PacketProfile) (L : ℝ), 1 ≤ L →
    Tendsto (fun q : ℝ × ℕ+ => ∫ φ, fieldPairing (periodize q.2 (packetWave ψ L)) φ ^ 2 ∂torusLaw q.2 ε g q.1 0 0) (criticalLimit ε g)
      (𝓝 (∫ φ, fieldPairing (packetWave ψ L) φ ^ 2 ∂criticalLaw ε g)) ∧
    (g < ⊤ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ κ : ℝ, 0 < κ → Tendsto (fun q : ℝ × ℕ+ => torusSpinResponse ε g q.1 q.2 κ (periodize q.2 (packetWave ψ L))) (criticalLimit ε g)
        (𝓝 (responseForm φ P κ (packetWave ψ L))))

end Phi44Eps
