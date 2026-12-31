module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Defs.SHF.Measurements
public import KPZ.Defs.Observation.Weak

/-!
# Statements: the coupling on the stationary measure (SHF paper, Section 5 and Theorem B)

Source: `paper-shf/sections/05-coupling.tex:15-24` (Lemma 5.1 `l.u`), `05-coupling.tex:46-51`
(Lemma 5.2 `l.dom`), `05-coupling.tex:74-84` (Proposition 5.3 `p.meas`),
`01-introduction.tex:137-163` (Theorem B `t.B`), `01-introduction.tex:114-121` (Definition 1.1).

Conventions.
* The measurements of the mollified equation at the radius `R` are those of paper 1
  (`ALweak`, Definition 1.1) at the single observation time, in units of `R`:
  smoothing length `ε/R`, side `L/R`, the stationary law `μ` of `IsStationaryLaw`, and a torus
  noise of side `L/R`: `KPZ.spread μ`, `KPZ.Weak.pointVariance`, `KPZ.Weak.measuredNoise`,
  `KPZ.Weak.measuredCoupling`; the covariance is `prelimitCovariance … 1 (y/R)`. They depend
  only on the law of the noise, so the statements quantify over all realisations.
* The limit measurements are those of Definition 1.1 for two futures (`TwoFutureConclusions`):
  `𝒩_R = limitSpread P (ν^1_0) R`, `κ_T(y) = futureCovariance P ν^1_T ν^2_T T y`,
  `𝒱_R = limitVariance`, `𝒬_R = limitNoise`, `g_R = limitCoupling`, with `T = R²`.
* `cell l` is the open square `(-l/2, l/2)²`; the paper's `[-L/2, L/2)²` differs by a null set.

Departures from print: "along the subsequence" is along the subsequence of the limit
data, a strictly increasing `φ` (as produced by `TwoFutures.Stmt`; for a `φ` that does not tend to
infinity the uniform constants could fail);
the constants come first and serve every limit point.
Remark 5.4 (`05-coupling.tex:129-131`) is not stated: the paper proves nothing there ("We do not
prove this").
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF

/-- **Lemma 5.1(i).** `u_ε = v - (I_ρ/2π) v² + O(v³)` as `v → 0`, for the cutoff coupling
`u_ε = KPZ.cutoffCoupling η v` of (e.u.W). -/
def RunningCoupling.partExpansion.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C v₀ : ℝ, 0 < C ∧ 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v ≤ v₀ →
    |cutoffCoupling η v - (v - interactionLog η / (2 * Real.pi) * v ^ 2)| ≤ C * v ^ 3

/-- **Lemma 5.1(ii).** For strengths `v_k → 0`, `ε_k = e^{-2π/v_k}` and `0 < R < e^{I_ρ}`, the
running coupling `u^{(k)}_R` of (e.u.W) (`KPZ.Weak.runningCoupling`) is positive for large `k` and
tends to `2π/log(e^{I_ρ}/R)`. -/
def RunningCoupling.partLimit.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ R : ℝ, 0 < R → R < Real.exp (interactionLog η) →
    (∀ᶠ k in atTop, 0 < Weak.runningCoupling η (v k) (refCutoff (v k)) R) ∧
    Tendsto (fun k => Weak.runningCoupling η (v k) (refCutoff (v k)) R) atTop
      (𝓝 (2 * Real.pi / Real.log (Real.exp (interactionLog η) / R)))

/-- **Lemma 5.2 (The covariance at every radius).** In units of `R_*` (`ε = e^{-2π/v}`), for
`0 < v ≤ 1`, `R ≥ ε`, `L ≥ 8R`, `T = R²`, with `C(R)` depending only on `ρ` and `log₊ R`:
`1 ≤ 𝒩_R ≤ C(R)` and `0 ≤ κ_T(y) ≤ C(R)(1 + |y|/R)^{-3}` on the fundamental square. Written in
units of `R` (`05-coupling.tex:56`: the measurements and the covariance do not change). -/
def CovarianceBound.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C : ℝ → ℝ, (∀ r, 0 < C r) ∧
  ∀ (v R L : ℝ), 0 < v → v ≤ 1 → refCutoff v ≤ R → 8 * R ≤ L →
  ∀ (μ : Measure Height), IsStationaryLaw η (refCutoff v / R) v (ENNReal.ofReal (L / R)) μ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ),
    IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
    1 ≤ spread μ ∧ spread μ ≤ C (max (Real.log R) 0) ∧
    ∀ y ∈ cell (ENNReal.ofReal (L / R)),
      0 ≤ prelimitCovariance η (refCutoff v / R) v μ P ξ 1 y ∧
      prelimitCovariance η (refCutoff v / R) v μ P ξ 1 y ≤
        C (max (Real.log R) 0) * (1 + ‖y‖) ^ (-3 : ℝ)

/-- The prelimit measurements at the radius `R` converge to the limit ones along `φ`: for every
choice of the stationary laws `μ_k` of `(ε_k/R, v_k, L_k/R)` and of torus noises of side
`L_k/R`, `𝒩^{(k)}_R → 𝒩_R`, `κ^{(k)}_T(y) → κ_T(y)` (every `y`), `𝒱^{(k)}_R → 𝒱_R`,
`𝒬^{(k)}_R → 𝒬_R` and `g^{(k)}_R → g_R`. -/
def MeasurementsConverge {η : Mollifier} {R₀ : ℝ} (S : StationarySequence η R₀) (φ : ℕ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν1 ν2 : ℝ≥0 → Ω → Measure Plane)
    (R : ℝ) : Prop :=
  ∀ (μ : ℕ → Measure Height),
    (∀ k, IsStationaryLaw η (S.eps (φ k) / R) (S.v (φ k))
      (ENNReal.ofReal (S.side (φ k) / R)) (μ k)) →
  ∀ N : TorusNoiseSequence (fun k => ENNReal.ofReal (S.side (φ k) / R)),
    let T := (R ^ 2).toNNReal
    Tendsto (fun k => spread (μ k)) atTop (𝓝 (limitSpread P (ν1 0) R)) ∧
    (∀ y : Plane, Tendsto (fun k => prelimitCovariance η (S.eps (φ k) / R) (S.v (φ k)) (μ k)
        (N.P k) (N.ξ k) 1 (R⁻¹ • y)) atTop (𝓝 (futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y))) ∧
    Tendsto (fun k => Weak.pointVariance η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitVariance P (ν1 T) (ν2 T) R)) ∧
    Tendsto (fun k => Weak.measuredNoise η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitNoise P (ν1 T) (ν2 T) R)) ∧
    Tendsto (fun k => Weak.measuredCoupling η (S.eps (φ k) / R) (S.v (φ k)) (μ k) (N.P k)
      (N.ξ k)) atTop (𝓝 (limitCoupling P (ν1 0) (ν1 T) (ν2 T) R))

/-- **Proposition 5.3 (Convergence of the measurements)** (`05-coupling.tex:74-84`). For every
`R > 0`, `T = R²`: `𝒩_R < ∞`, `𝒩_R = 1 + E[F_{2T}(ν_0,0) - F_T(ν_0,0)]/log 2 ≥ 1`;
`κ_T(y) = E[Cov[F_T(ν_T,0), F_T(ν_T,y) | ν_0]]` (the variables `F_T(ν_T, y)` square integrable,
the products integrable) and `0 ≤ κ_T(y) ≤ C(R)(1 + |y|/R)^{-3}` with `C(R) = C(1)` for `R ≤ 1`;
and the measurements of the mollified equation converge along the subsequence
(`MeasurementsConverge`).

Departures from print:
* Stated at every `θ`, in the form Theorem B consumes (print: at `θ_*` with (e.seq)). The radius
  enters the constant in units of `R_*(θ)`: `C(R / R_*(θ))`, so `C(R/R_*) = C(1)` for `R ≤ R_*`;
  at `θ = θ_*` this is the printed bound. The general `θ` is the reduction of
  `04-stationary.tex:6-10` (Lemma 2.1 and (e.reduce)); covariances of `F_T` and the measurements
  do not change under the change of unit.
* The conditions `v_k ≤ 1`, `L_k ≥ 8` of (e.seq) are not assumed: they hold for all large `k`
  (`ε_k → 0`, `L_k → ∞`), and every conclusion is about the limit objects or a limit in `k`.
* `F_T(ν_T, y) ∈ L²` is stated (print: "square integrable", in Step 2 of the proof). -/
def MeasurementLimits.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C : ℝ → ℝ, (∀ r, 0 < C r) ∧ (∀ r, r ≤ 1 → C r = C 1) ∧
  ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω) Ψ,
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ →
  ∀ R : ℝ, 0 < R →
    let T := (R ^ 2).toNNReal
    let X : Plane → Ω → ℝ := fun y ω => measureHeight (R ^ 2) (ν1 T ω) y
    limitSpreadENN P (ν1 0) R < ⊤ ∧
    limitSpread P (ν1 0) R = 1 + (∫ ω, (measureHeight (2 * R ^ 2) (ν1 0 ω) 0 -
      measureHeight (R ^ 2) (ν1 0 ω) 0) ∂P) / Real.log 2 ∧
    1 ≤ limitSpread P (ν1 0) R ∧
    (∀ y : Plane, MemLp (X y) 2 P ∧ Integrable (fun ω => X 0 ω * X y ω) P ∧
      futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y =
        ∫ ω, (X 0 ω - (P[X 0 | measureSigma (ν1 0)]) ω) *
          (X y ω - (P[X y | measureSigma (ν1 0)]) ω) ∂P ∧
      0 ≤ futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y ∧
      futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y ≤
        C (R / unitLength η θ) * (1 + ‖y‖ / R) ^ (-3 : ℝ)) ∧
    MeasurementsConverge S.toStationarySequence φ P ν1 ν2 R

/-- **Theorem B (Weak and strong coupling).** There are `u⋆ > 0`, `𝔠₀, 𝔠₁` and `C`, depending only
on `ρ`, such that for every `θ` and every two-future limit of Theorem A / Corollary 4.2, with
`R̄ = 2e^{-γ_E}e^{-θ/2}`, `u_R = 2π/log(R̄/R)`, `R_e = R̄ e^{-2π/u⋆}` and `A = A_θ(R²)` read from
the flow `Z^1`:
(i) for every `R > 0` the measurements are finite (`𝒩_R < ∞`, the covariances integrable),
`𝒩_R ≥ 1`, `g_R > 0`, and they are the limits along the subsequence of the measurements of the
mollified equation;
(ii) for `0 < R ≤ R_e`: (e.B.meas), (e.B.second), and (e.B.flow) for `R₀ > 0`, integers `i < j`
with `2^j R₀ ≤ R_e`;
(iii) for `R ≥ R_e`: `C⁻¹ ≤ 𝒩_R/A, 𝒱_R/A², 𝒬_R/A³, g_R ≤ C`;
(iv) for every `R > 0`: `|1/g_R - ((2π)⁻¹ log(R̄/R))_+| ≤ C`. -/
def TheoremB.Stmt : Prop :=
  ∀ η : Mollifier, ∃ uStar c₀ c₁ C : ℝ, 0 < uStar ∧ 0 < C ∧
  ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω) Ψ,
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ →
    let Rbar := scatteringLength θ
    let u : ℝ → ℝ := runningCoupling θ
    let Re := Rbar * Real.exp (-(2 * Real.pi / uStar))
    let T : ℝ → ℝ≥0 := fun R => (R ^ 2).toNNReal
    let N : ℝ → ℝ := fun R => limitSpread P (ν1 0) R
    let V : ℝ → ℝ := fun R => limitVariance P (ν1 (T R)) (ν2 (T R)) R
    let Q : ℝ → ℝ := fun R => limitNoise P (ν1 (T R)) (ν2 (T R)) R
    let g : ℝ → ℝ := fun R => limitCoupling P (ν1 0) (ν1 (T R)) (ν2 (T R)) R
    -- (i)
    (∀ R : ℝ, 0 < R →
      limitSpreadENN P (ν1 0) R < ⊤ ∧
      (∀ y : Plane, Integrable (fun ω => (measureHeight (R ^ 2) (ν1 (T R) ω) 0 -
          measureHeight (R ^ 2) (ν2 (T R) ω) 0) * (measureHeight (R ^ 2) (ν1 (T R) ω) y -
          measureHeight (R ^ 2) (ν2 (T R) ω) y)) P) ∧
      Integrable (fun y => futureCovariance P (ν1 (T R)) (ν2 (T R)) (R ^ 2) y) ∧
      1 ≤ N R ∧ 0 < g R ∧
      MeasurementsConverge S.toStationarySequence φ P ν1 ν2 R) ∧
    -- (ii)
    (∀ R : ℝ, 0 < R → R ≤ Re →
      |N R - 1| ≤ C * u R ∧ |V R - u R| + |Q R - u R| ≤ C * u R ^ 2 ∧
      |1 / g R - 1 / u R - c₀ - c₁ * u R| ≤ C * u R ^ 2) ∧
    (∀ (R₀ : ℝ) (i j : ℤ), 0 < R₀ → i < j → (2 : ℝ) ^ j * R₀ ≤ Re →
      ∑ n ∈ Finset.Ico i j,
          |1 / g ((2 : ℝ) ^ (n + 1) * R₀) - 1 / g ((2 : ℝ) ^ n * R₀) + Real.log 2 / (2 * Real.pi)|
        ≤ C * g ((2 : ℝ) ^ j * R₀)) ∧
    -- (iii)
    (∀ R : ℝ, Re ≤ R →
      let A := flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2)
      C⁻¹ ≤ N R / A ∧ N R / A ≤ C ∧ C⁻¹ ≤ V R / A ^ 2 ∧ V R / A ^ 2 ≤ C ∧
      C⁻¹ ≤ Q R / A ^ 3 ∧ Q R / A ^ 3 ≤ C ∧ C⁻¹ ≤ g R ∧ g R ≤ C) ∧
    -- (iv)
    ∀ R : ℝ, 0 < R → |1 / g R - max ((2 * Real.pi)⁻¹ * Real.log (Rbar / R)) 0| ≤ C

end KPZ.SHF
