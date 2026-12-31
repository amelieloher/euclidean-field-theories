module

public import KPZ.Defs.SHF.Stationary

/-!
# Statements: the stationary measure (SHF paper, Section 4 and Theorem A)

Source: `paper-shf/sections/01-introduction.tex:90-102` (Theorem A `t.A`),
`04-stationary.tex:31-53` (Proposition 4.1 `p.stationary`), `04-stationary.tex:57-63`
(Corollary 4.2 `c.two`), `04-stationary.tex:67-74` (Lemma 4.3 `l.unif`), `04-stationary.tex:86-92`
(Lemma 4.4 `l.trunc`), `04-stationary.tex:104-112` (Lemma 4.5 `l.J`).

The conclusions of Proposition 4.1 and Theorem A are bundled in `StationaryConclusions`:
the joint convergence (Th A(iii), P4.1(iii)), the evolution map (Th A(i), P4.1(ii)), the two
limits of P4.1(iv), the independence (Th A(i), P4.1(v)), the stationarity modulo scalars
(Th A(ii), P4.1(vi)) and the symmetries (P4.1(vii)); the regularity bounds (P4.1(i),(ii)) are
`Stationary.partRegularity.Stmt`, with the constants first.

Departures from print:
* The flow is a θ-limit point, not SHF(θ). "Along every subsequence along which `ν^{(k)}_0`
  converges there are …" becomes: every subsequence `φ` has a further subsequence `ψ` along
  which the conclusions hold (the kernels need not converge along `φ` without (T1)). The limit
  law of `ν_0` along `φ ∘ ψ` is the limit along `φ` when that exists.
* Tightness for the vague topology is stated as tightness of the masses of compact sets, which is
  equivalent (Kallenberg, Random Measures, Lemma 4.5).
* Convergence in law is of finite-dimensional laws of test pairings (`KPZ.Defs.SHF.Flows`); the
  flow tests are at times `0 ≤ s < t` (P4.1: "restricted to nonnegative times"); independence of
  `ν_0` and `Z` is for the whole flow.
* "Measurable map `Ψ_t`": `IsEvolutionMap`; `ν_t = Ψ_t(ν_0, Z)` almost surely.
* P4.1(iv), second limit: kept. The pinned proof (`04-stationary.tex:172-192`, Step 6) uses the
  junction estimate on a delayed noise and Lemma 4.5, no Clark–Mian; no later result uses it
  (`04-stationary.tex:55`).
* P4.1(iii) ((e.hypH)): the measures converge jointly with the torus kernels at finitely many
  times, as in Theorem A(iii); the convergence of the coupled plane kernels `𝒵^{pl}` of (O3) as a
  process is used only inside Step 1 of the proof (`02-setting.tex:76`) and is not stated.
* The isometries of (vii) are the linear isometries mapping `ℤ²` into itself.
* Lemma 4.5 is stated with the torus kernels; the coupled plane kernels `𝒵^{pl}` of (O3) and
  part (ii) are intermediate objects of its proof.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF

/-- The measures `ν_t` divided by `∫ p_{R²}(z - x) ν_0(dx)` and recentred at `z`, with the flow
translated by `z` (P4.1(vii)); and the shift by `s` with the normalisation at time `s`
(Th A(ii)). -/
def shiftedMeasures {Ω : Type*} (R : ℝ) (s : ℝ≥0) (z : Plane) (ν : ℝ≥0 → Ω → Measure Plane) :
    ℝ≥0 → Ω → Measure Plane := fun t ω =>
  (heatMass (R ^ 2) (ν s ω) z)⁻¹ • recenter z (ν (s + t) ω)

/-- The conclusions of Proposition 4.1 (iii)-(vii) and Theorem A (i)-(iii), for limit data
`(ν, Z, Ψ)` along the subsequence `φ` of `S`. -/
def StationaryConclusions (η : Mollifier) (θ : ℝ) (S : StationarySequence η (unitLength η θ))
    (φ : ℕ → ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) : Prop :=
  -- convergence (Th A(iii), P4.1(iii)); `Z` is a θ-limit point
  IsStationaryLimitAlong η θ S φ P ν Z ∧
  (∀ t, Measurable (ν t)) ∧
  -- independence of `ν_0` and `Z`
  Indep (measureSigma (ν 0)) (flowSigma Z Set.univ) P ∧
  -- the evolution (Th A(i), P4.1(ii))
  IsEvolutionMap Ψ ∧
  (∀ t, ν t =ᵐ[P] fun ω => Ψ t (ν 0 ω, fun q => flowPairings Z q ω)) ∧
  -- the flow (Th A(i), P4.1(iv))
  (∀ s t : ℝ≥0, s < t →
    VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z (s + ς) t ω)) (𝓝[>] 0)
      (ν t) ∧
    VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z s t ω)) (𝓝[>] 0) (ν t)) ∧
  -- independence of the past measures and the future flow (Th A(i), P4.1(v))
  (∀ s : ℝ≥0, Indep (⨆ u ≤ s, measureSigma (ν u)) (flowSigma Z {q | (s : ℝ) ≤ q.1.1}) P) ∧
  -- stationarity modulo scalars (Th A(ii), P4.1(vi))
  (∀ s : ℝ≥0, SameFddLaw P (stationaryObs (shiftedMeasures (unitLength η θ) s 0 ν)
      (translate s 0 Z)) P (stationaryObs ν Z)) ∧
  -- symmetries (P4.1(vii))
  (∀ z : Plane, SameFddLaw P (stationaryObs (shiftedMeasures (unitLength η θ) 0 z ν)
      (translate 0 z Z)) P (stationaryObs ν Z)) ∧
  (∀ A : Plane ≃ₗᵢ[ℝ] Plane, (∀ x ∈ lattice 1, A x ∈ lattice 1) →
    SameFddLaw P (stationaryObs (fun t ω => (ν t ω).map A) (rotate A Z)) P (stationaryObs ν Z))

/-- Tightness of the laws of `ν^{(k)}_0` for the vague topology, as tightness of the masses of
compact sets. -/
def StationarySequence.Tight {η : Mollifier} {R : ℝ} (S : StationarySequence η R) : Prop :=
  ∀ K : Set Plane, IsCompact K → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ k,
    S.P k {ω | ENNReal.ofReal M < S.measure k 0 ω K} ≤ ENNReal.ofReal δ

/-- **Theorem A (A stationary measure).** For every `θ`, and data `ε_k → 0`, `L_k → ∞`,
`ε_k e^{2π/v_k} = R_*(θ)`, stationary heights `H^{(k)}` on `𝕋_{L_k}` and
`ν^{(k)}_t = exp(H^{(k)}_t - F_{R_*²}(H^{(k)}_0, 0)) dx`: the laws of `ν^{(k)}_0` are tight, and
every subsequence has a further subsequence along which there are, on one probability space,
measures `ν_t` and a θ-limit point `Z` with (i)-(iii), the symmetries, and the evolution map `Ψ`.
The regularity is `Stationary.partRegularity.Stmt` (with `R = R_*(θ)` by Lemma 2.1). -/
def TheoremA.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ) (S : StationarySequence η (unitLength η θ)),
    S.Tight ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
        (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
        StationaryConclusions η θ S (φ ∘ ψ) P ν Z Ψ

/-- **Proposition 4.1 (The stationary measure)**, in units of `R_*` (`θ = θ_*`) with (e.seq):
`v_k ≤ 1`, `L_k ≥ 8`. Tightness and the conclusions (iii)-(vii) along a further subsequence of
every subsequence; (i)-(ii) regularity in `Stationary.partRegularity.Stmt`. -/
def Stationary.Stmt : Prop :=
  ∀ (η : Mollifier) (S : StationarySequence η (unitLength η (thetaStar η))),
    (∀ k, S.v k ≤ 1) → (∀ k, 8 ≤ S.side k) →
    S.Tight ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
        (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
        StationaryConclusions η (thetaStar η) S (φ ∘ ψ) P ν Z Ψ

/-- **Proposition 4.1(i)-(ii), regularity**, for all limit data of Theorem A at any `θ` with the
normalisation `∫ p_{R²} dν_0 = 1`, `R = R_*(θ)` (for `θ = θ_*`, `R = 1`): almost surely
`0 < ∫ p_b(y - x) ν_t(dx) < ∞` for all `b > 0`, `y`; `‖F_b(ν_t, y)‖_p ≤ C` uniformly for
`b ∈ [B⁻¹, B]`, `t ≤ B`, `|y| ≤ B`, each `B ≥ 1`, `p ≥ 1` (bounded on compact sets); and, at
`θ = θ_*`, `‖sup_{|x| ≤ q} |F_1(ν_0, x)|‖_p ≤ C(p) q^{3/4}` for `q ≥ 1`. The constants depend on
`ρ` and `θ` only (the paper's constants depend on `ρ` only,
so one constant serves every limit point). The subsequence `φ` is strictly increasing, as in
`TheoremA.Stmt` (for a `φ` that does not tend to infinity the limit flow would be a mollified
flow at a fixed smoothing length, for which the uniform bounds fail). -/
def Stationary.partRegularity.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ),
  (∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
    StationaryConclusions η θ S φ P ν Z Ψ →
    (∀ᵐ ω ∂P, heatMass (unitLength η θ ^ 2) (ν 0 ω) 0 = 1) ∧
    ∀ t, ∀ᵐ ω ∂P, ∀ b : ℝ, 0 < b → ∀ y : Plane,
      0 < heatMass b (ν t ω) y ∧ heatMass b (ν t ω) y < ⊤) ∧
  (∀ B p : ℝ, 1 ≤ B → 1 ≤ p → ∃ C : ℝ,
    ∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
      StationaryConclusions η θ S φ P ν Z Ψ →
      ∀ (b : ℝ) (t : ℝ≥0) (y : Plane), B⁻¹ ≤ b → b ≤ B → (t : ℝ) ≤ B → ‖y‖ ≤ B →
        eLpNorm (fun ω => measureHeight b (ν t ω) y) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C) ∧
  (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ,
    ∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) Ψ,
      StationaryConclusions η θ S φ P ν Z Ψ → θ = thetaStar η →
      ∀ q : ℝ, 1 ≤ q → ∃ M : Ω → ℝ,
        (∀ᵐ ω ∂P, ∀ x : Plane, ‖x‖ ≤ q → |measureHeight 1 (ν 0 ω) x| ≤ M ω) ∧
        eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * q ^ (3 / 4 : ℝ)))

/-- The conclusions of Corollary 4.2 for limit data `(ν1, ν2, Z1, Z2, Ψ)` along `φ`: the
conclusions of Proposition 4.1 for the first future, `IsTwoFutures` (`ν_0, Z^1, Z^2` independent,
`ν^i_t = Ψ_t(ν_0, Z^i)`), and the joint convergence in finite-dimensional law of the prelimit
futures with their torus kernels to `((ν^1, Z^1), (ν^2, Z^2))`. -/
def TwoFutureConclusions (η : Mollifier) (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ))
    (φ : ℕ → ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) : Prop :=
  StationaryConclusions η θ S.toStationarySequence φ P ν1 Z1 Ψ ∧
  IsTwoFutures P (ν1 0) Z1 Ψ P (ν1 0) Z1 Z2 ν1 ν2 ∧
  (∀ᵐ ω ∂P, ν2 0 ω = ν1 0 ω) ∧
  FddTendsto (fun k => S.P (φ k))
    (fun k => Sum.elim
      (stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k)))
      (stationaryObs (fun t => heightMeasure (S.H2 (φ k)) (unitLength η θ) t)
        (kernelFlow η (S.eps (φ k)) (S.v (φ k)) (S.ξ' (φ k)))))
    P (Sum.elim (stationaryObs ν1 Z1) (stationaryObs ν2 Z2))

/-- **Corollary 4.2 (Two futures).** For two-future data, every subsequence has a further
subsequence along which the conclusions `TwoFutureConclusions` hold on one probability space.
"Given `ν_0`, the futures are independent with the same law" follows from `IsTwoFutures`.
Stated at every `θ` (the paper: `θ = θ_*`, with (e.seq); the general case is Lemma 2.1). -/
def TwoFutures.Stmt : Prop :=
  ∀ (η : Mollifier) (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)),
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
        (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
        TwoFutureConclusions η θ S (φ ∘ ψ) P ν1 ν2 Z1 Z2 Ψ

/-- **Lemma 4.3 (Uniform bounds)**, for the equation in units of `R_*` with (e.seq)
(`v ≤ 1`, `L ≥ 8`) and `ν_t = exp(H_t - F_1(H_0, 0)) dx`, with constants depending on `ρ`:
(e.unif.M) `‖F_b(ν_t,y)‖_p ≤ C(b,t,|y|,p)`, bounded for `b ∈ [B⁻¹,B]`, `t, |y| ≤ B`;
(e.unif.T) `E[m^y_b(ν_t; {|x - y| > z})] ≤ C(b,p)(z/R)^{-p}` for `z ≥ R = min(√b, 1)`;
(e.unif.S) `‖sup_{|x| ≤ q} |F_1(ν_0, x)|‖_p ≤ C(p) q^{3/4}`, `q ≥ 1`. -/
def UniformBounds.Stmt : Prop :=
  ∀ (η : Mollifier) (B p : ℝ), 1 ≤ B → 1 ≤ p → ∃ C : ℝ, 0 < C ∧
  ∀ (v L : ℝ), 0 < v → v ≤ 1 → 8 ≤ L →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace (ENNReal.ofReal L) → Ω → ℝ) (H : ℝ → Ω → Height),
    IsRegularWhiteNoise (ENNReal.ofReal L) ξ P →
    IsStationarySolution η (refCutoff v) v ξ P H →
    let ν := heightMeasure H 1
    (∀ (b t : ℝ) (y : Plane), B⁻¹ ≤ b → b ≤ B → 0 ≤ t → t ≤ B → ‖y‖ ≤ B →
      eLpNorm (fun ω => measureHeight b (ν t ω) y) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal C) ∧
    (∀ (b t z : ℝ) (y : Plane), B⁻¹ ≤ b → b ≤ B → 0 ≤ t → min (Real.sqrt b) 1 ≤ z →
      ∫⁻ ω, measureMaximiser b (ν t ω) y {x | z < ‖x - y‖} ∂P ≤
        ENNReal.ofReal (C * (z / min (Real.sqrt b) 1) ^ (-p))) ∧
    (∀ q : ℝ, 1 ≤ q → ∃ M : Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ x : Plane, ‖x‖ ≤ q → |measureHeight 1 (ν 0 ω) x| ≤ M ω) ∧
      eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * q ^ (3 / 4 : ℝ)))

/-- **Lemma 4.4 (Truncation).** Let `ζ_k, ζ` be random locally finite measures on `ℝ^d` and
`Y_k, Y` random elements of a Polish space, with `(ζ_k, Y_k) → (ζ, Y)` in law (finite families of
pairings of `ζ` with `C_c` tests, jointly with `Y`). If `h ≥ 0` is continuous and
`lim_n sup_k P[ζ_k(h 1_{|x| ≥ n}) > λ] = 0` for every `λ > 0`, then `ζ(h) < ∞` almost surely and
`(ζ_k(h), ζ_k, Y_k) → (ζ(h), ζ, Y)` in law. -/
def Truncation.Stmt : Prop :=
  ∀ (d : ℕ) (E : Type) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (Ωk : ℕ → Type) [∀ k, MeasurableSpace (Ωk k)] (Pk : ∀ k, Measure (Ωk k))
    [∀ k, IsProbabilityMeasure (Pk k)] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (ζk : ∀ k, Ωk k → Measure (EuclideanSpace ℝ (Fin d)))
    (ζ : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (Yk : ∀ k, Ωk k → E) (Y : Ω → E),
    (∀ k, Measurable (ζk k)) → Measurable ζ → (∀ k, Measurable (Yk k)) → Measurable Y →
    (∀ k ω, IsLocallyFiniteMeasure (ζk k ω)) → (∀ ω, IsLocallyFiniteMeasure (ζ ω)) →
    (∀ (n : ℕ) (g : Fin n → C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      TendstoInDistribution (fun k ω => ((fun i => ∫ x, g i x ∂(ζk k ω)), Yk k ω)) atTop
        (fun ω => ((fun i => ∫ x, g i x ∂(ζ ω)), Y ω)) Pk P) →
    ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, Continuous h → (∀ x, 0 ≤ h x) →
    (∀ lam : ℝ, 0 < lam → Tendsto (fun n : ℕ => ⨆ k, Pk k {ω | ENNReal.ofReal lam <
        ∫⁻ x in {x | (n : ℝ) ≤ ‖x‖}, ENNReal.ofReal (h x) ∂(ζk k ω)}) atTop (𝓝 0)) →
    (∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (h x) ∂(ζ ω) < ⊤) ∧
    ∀ (n : ℕ) (g : Fin n → C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      TendstoInDistribution
        (fun k ω => ((∫⁻ x, ENNReal.ofReal (h x) ∂(ζk k ω)).toReal,
          (fun i => ∫ x, g i x ∂(ζk k ω)), Yk k ω)) atTop
        (fun ω => ((∫⁻ x, ENNReal.ofReal (h x) ∂(ζ ω)).toReal,
          (fun i => ∫ x, g i x ∂(ζ ω)), Y ω)) Pk P

/-- The expression `Γ` of (e.J) with one or two pieces: `∫ g d(ν •_{ς_1} ζ_1)` or
`∫ g d((ν •_{ς_1} ζ_1) •_{ς_2} ζ_2)`, for `g ≥ 0`. -/
def piecesIntegral (ν : Measure Plane) (pieces : List (ℝ × Measure (Plane × Plane)))
    (g : Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, g x ∂(pieces.foldl (fun μ p => heatJoin μ p.1 p.2) ν)

/-- The admissible pieces of (e.J) after the time `s₀`: a list of one or two triples
`(ς_j, s_j, t_j)` with `ς_j > 0`, `s₀ ≤ s_j < t_j`, and `t_1 ≤ s_2` if there are two. -/
def IsPieceList (s₀ : ℝ≥0) (pcs : List (ℝ × ℝ × ℝ)) : Prop :=
  (pcs.length = 1 ∨ pcs.length = 2) ∧
    (∀ p ∈ pcs, 0 < p.1 ∧ (s₀ : ℝ) ≤ p.2.1 ∧ p.2.1 < p.2.2) ∧
    List.Pairwise (fun p p' => p.2.2 ≤ p'.2.1) pcs

/-- The time `t_Γ = Σ_j (ς_j + t_j - s_j)` of the pieces. -/
def piecesTime (pcs : List (ℝ × ℝ × ℝ)) : ℝ :=
  (pcs.map fun p => p.1 + (p.2.2 - p.2.1)).sum

/-- The expression `Γ` of (e.J) for measures `ν` at the time `s₀` and a flow `Z`, in `[0, ∞]`:
`(ν_{s₀} •_{ς_1} Z_{s_1,t_1} (•_{ς_2} Z_{s_2,t_2}))(g)`. -/
def piecesENN {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) (s₀ : ℝ≥0)
    (pcs : List (ℝ × ℝ × ℝ)) (g : C_c(Plane, ℝ)) (ω : Ω) : ℝ≥0∞ :=
  piecesIntegral (ν s₀ ω) (pcs.map fun p => (p.1, Z p.2.1 p.2.2 ω)) (fun x => ENNReal.ofReal (g x))

/-- The expression `Γ` of (e.J) as a real number (`0` where it is infinite). -/
def piecesValue {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) (s₀ : ℝ≥0)
    (pcs : List (ℝ × ℝ × ℝ)) (g : C_c(Plane, ℝ)) (ω : Ω) : ℝ :=
  (piecesENN ν Z s₀ pcs g ω).toReal

/-- **Lemma 4.5 (One or two pieces)**, at `θ = θ_*` with (e.seq). Suppose that along a
subsequence `φ` (e.hypH) holds for a set `F ∋ s₀` of times: the measures at the times in `F` and
the torus kernels converge jointly in law to `(ν, Z)` (`BasicObsOn F`), jointly with an arbitrary
further family `Y_k → Y` (indexed by `J`). Let `0 ≤ s₀`, `g ≥ 0` continuous with compact support,
and pieces `0 ≤ s₀ ≤ s₁ < t₁ (≤ s₂ < t₂)`, `ς_j > 0` (`IsPieceList`), with
`t_Γ = Σ_j (ς_j + t_j - s_j)`. Then:
(i) `E[Γ_k | 𝓗_{s₀}] = ∫ (p_{t_Γ} * g) dν^{(k)}_{s₀}`, with `𝓗_{s₀}` generated by `H_0` and the
noise up to `s₀`; and `sup_k P[Γ_k > n'] → 0` as `n' → ∞`, uniformly over the pieces with `t_Γ`
in a compact interval `[a, b] ⊂ (0, ∞)` (for fixed `s₀`, `g`);
(iii) `Γ < ∞` almost surely and `Γ_k → Γ` in law, jointly with the hypothesis;
(iv) `∫ p_b(y - x) ν_{s₀}(dx) < ∞` almost surely, and it is the limit in law, jointly with the
hypothesis.

Departures from print (all documented consequences of the encoding):
* the kernels are the torus kernels (part (ii), the coupled plane kernels `𝒵^{pl}` of (O3), is
  internal to the proof);
* "jointly for finitely many expressions (e.J)" and (iv) "jointly with (iii)" are obtained by
  iteration: the conclusions (iii) and (iv) are again of the form of the hypothesis, with the
  family `Y` extended by the new variable (index `Unit ⊕ J`); so are the objects of the other
  future in Corollary 4.2;
* `F` is any set containing `s₀` (the print: finite; fdd convergence only sees finite subsets). -/
def Pieces.Stmt : Prop :=
  ∀ (η : Mollifier) (S : StationarySequence η (unitLength η (thetaStar η))),
    (∀ k, S.v k ≤ 1) → (∀ k, 8 ≤ S.side k) →
  ∀ (φ : ℕ → ℕ), StrictMono φ →
  ∀ (F : Set ℝ≥0) (s₀ : ℝ≥0), s₀ ∈ F →
  ∀ (J : Type) (Yk : ∀ k, J → S.Ω (φ k) → ℝ),
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) (Y : J → Ω → ℝ), IsRandomFlow Z →
    FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim Y (basicObsOn F ν Z)) →
  ∀ g : C_c(Plane, ℝ), (∀ x, 0 ≤ g x) →
    -- (i), the uniform tightness
    (∀ a b : ℝ, 0 < a → a ≤ b →
      Tendsto (fun n' : ℕ => ⨆ k, ⨆ (pcs : List (ℝ × ℝ × ℝ))
          (_ : IsPieceList s₀ pcs ∧ piecesTime pcs ∈ Set.Icc a b),
          S.P (φ k) {ω | (n' : ℝ≥0∞) <
            piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g ω})
        atTop (𝓝 0)) ∧
  ∀ pcs : List (ℝ × ℝ × ℝ), IsPieceList s₀ pcs →
    let Γk : ∀ k, S.Ω (φ k) → ℝ := fun k =>
      piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g
    let Γ : Ω → ℝ := piecesValue ν Z s₀ pcs g
    -- (i), the conditional mean
    (∀ k, (S.P (φ k))[Γk k | noiseSigma (S.ξ (φ k)) (Set.Iic (s₀ : ℝ) ×ˢ Set.univ) ⊔
        MeasurableSpace.comap (S.H (φ k) 0) inferInstance] =ᵐ[S.P (φ k)]
      fun ω => ∫ x, (∫ y, heatKernel (piecesTime pcs) (y - x) * g y)
        ∂(S.measure (φ k) s₀ ω)) ∧
    -- (iii)
    (∀ᵐ ω ∂P, piecesENN ν Z s₀ pcs g ω < ⊤) ∧
    FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Sum.elim (fun (_ : Unit) => Γk k) (Yk k))
        (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim (Sum.elim (fun (_ : Unit) => Γ) Y) (basicObsOn F ν Z)) ∧
    -- (iv)
    ∀ (b : ℝ) (y : Plane), 0 < b →
      (∀ᵐ ω ∂P, heatMass b (ν s₀ ω) y < ⊤) ∧
      FddTendsto (fun k => S.P (φ k))
        (fun k => Sum.elim
          (Sum.elim (fun (_ : Unit) => fun ω => (heatMass b (S.measure (φ k) s₀ ω) y).toReal)
            (Yk k))
          (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
        P (Sum.elim (Sum.elim (fun (_ : Unit) => fun ω => (heatMass b (ν s₀ ω) y).toReal) Y)
          (basicObsOn F ν Z))

end KPZ.SHF
