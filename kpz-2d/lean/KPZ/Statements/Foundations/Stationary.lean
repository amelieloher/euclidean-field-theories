module

public import KPZ.Defs.StationaryLaw

/-!
# The stationary law: pullback, existence and uniqueness, moments, invariances, units

Proposition 5.1: "Its stationary law `μ`
modulo constants exists, is unique, is invariant under translations and reflections, and satisfies
`E[e^{p osc H_0} + ‖∇^j H_0‖^p_∞] < ∞` ... uniformly in `0 < v ≤ 1` for fixed `d, l, p, j`".
See also Step 3 of the proof of Proposition 5.1, Sections 6.2 and 8.1 (change of units),
Section 7.1 and Step 1 of the proof of Theorem 11.1 (the stationary solution on `ℝ`), and Lemma 7.1.

The declarations are `StationaryPullback`, `StationaryLaw`, `StationarySolution`,
`StationaryMoments`, `StationaryInvariance`, `StationaryKernel`, `StationaryUnits` and
`StationarySmallStrength`. Frozen initial heights and the transfer between probability spaces are
`FutureLaw` and `FlowLaw` in `FlowLaw.lean`. The proof replaces tightness, Krylov–Bogoliubov, the
invariant coupling and the strong maximum principle of Step 3 of the proof of Proposition 5.1 by
the quantitative contraction of `FlowSmoothing` and a pullback from time `-n`.

There is no stationary law by choice: every statement about the stationary law is about every `μ`
with `IsStationaryLaw η d v l μ`, and `StationaryLaw` says that there is exactly one. The stationary
solution on `ℝ` solves (2.2), and is unique almost surely at all times at once.

Theorem A(i) needs `StationaryPullback`, `StationaryLaw`, `StationaryMoments`,
`StationaryInvariance`, `StationaryKernel` and (change of radius) `StationaryUnits`;
`StationarySolution` and `StationarySmallStrength` serve Theorems A(i), B and C.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **The pullback limit.** For `0 < d ≤ l < ∞`, `0 ≤ v` there is ONE
probability measure `μ` on heights such that on every probability space with a regular white noise
there is a process `(Z_t)_{t ∈ ℝ}` of heights, almost surely periodic with mean zero, with
1. `Z_t ~ μ` for every `t`;
2. `Z_t` is almost surely a function of the noise at times `≤ t`;
3. `Z_t = center (flow s t Z_s)` almost surely, for `s < t`.

Step 3 of the proof of Proposition 5.1 (existence of an invariant law); Section 7.1; Step 1 of the
proof of Theorem 11.1 ("the stationary solution ... a function of the noise before `t`"). Not a
statement of the paper; it is the common first half of `StationaryLaw` and `StationarySolution`.
The process is `Z_t = lim_n center (flow (-n) t 0)`. -/
def StationaryPullback.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∃ μ : Measure Height, IsProbabilityMeasure μ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∃ Z : ℝ → Ω → Height, (∀ t, Measurable (Z t)) ∧
      (∀ t, ∀ᵐ ω ∂P, IsPeriodic l (Z t ω) ∧ cellMean l (Z t ω) = 0) ∧
      (∀ t, P.map (Z t) = μ) ∧
      (∀ t, ∃ φ : Ω → Height,
        Measurable[noiseSigma ξ (Set.Iic t ×ˢ Set.univ)] φ ∧ Z t =ᵐ[P] φ) ∧
      ∀ s t, s < t → ∀ᵐ ω ∂P, Z t ω = center l (flow η d v ξ s t (Z s ω) ω)

/-- **Existence and uniqueness of the stationary law.** For `0 < d ≤ l < ∞`, `0 ≤ v`
there is exactly one stationary law (`IsStationaryLaw`). With it, every statement of the form
`∀ μ, IsStationaryLaw η d v l μ → …` is about the stationary law of the paper.

Proposition 5.1: "Its stationary law `μ` modulo constants exists, is unique". -/
def StationaryLaw.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∃! μ : Measure Height, IsStationaryLaw η d v l μ

/-- **The stationary solution on `ℝ`.** On every probability space with a
regular white noise there is a stationary solution on `ℝ` (`IsStationarySolution`: it solves
(2.2) from every time `-n`, its centred height has a stationary law at every time and is a
function of the past noise, it is carried by the flow, `⟨H_0⟩ = 0`), and two of them agree almost
surely at all times at once.

Section 7.1: "We use a solution `H` of (2.2) on `ℝ`, stationary modulo constants. Thus
`φ_t = H_t - ⟨H_t⟩` has law `μ` and is independent of the noise increments after `t`. ...
Kolmogorov's extension theorem gives their joint law on `ℝ`"; Step 1 of the proof of Theorem 11.1.
Differences: the solution on `ℝ` is built on the given noise (no extension theorem), and
"independent of the noise after `t`" is the stronger "a function of the noise before `t`". Not
needed for Theorem A(i); used in Theorems B and C. -/
def StationarySolution.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      (∃ H, IsStationarySolution η d v ξ P H) ∧
      ∀ H H', IsStationarySolution η d v ξ P H → IsStationarySolution η d v ξ P H' →
        ∀ᵐ ω ∂P, ∀ t, H t ω = H' t ω

/-- **Moments of the stationary law.** For `0 < d ≤ l < ∞`, `j ∈ ℕ`, `1 ≤ p`, `V ≥ 0`
there is `C` such that for `0 ≤ v ≤ V` and every stationary law `μ`: `μ`-almost every height is
`C^∞`, and `E_μ[e^{p osc h} + ∑_{1 ≤ i ≤ j} (sup_x ‖D^i h(x)‖)^p] ≤ C`.

Proposition 5.1: "`E[e^{p osc H_0} + ‖∇^j H_0‖^p_∞] < ∞` (`1 ≤ p < ∞`, `j ≥ 1`), uniformly
in `0 < v ≤ 1` for fixed `d, l, p, j`". Stronger: uniform in `0 ≤ v ≤ V` for every `V`, and the
smoothness of `μ`-almost every height. The suprema are in `[0, ∞]` (`‖·‖ₑ`), so no boundedness is
presupposed. The bound is on the sum of the terms, each of which is therefore finite. -/
def StationaryMoments.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ (j : ℕ) (p V : ℝ), 1 ≤ p → ∃ C : ℝ, ∀ v : ℝ, 0 ≤ v → v ≤ V →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    (∀ᵐ h : Height ∂μ, ContDiff ℝ (⊤ : ℕ∞) h) ∧
    ∫⁻ h : Height, ENNReal.ofReal (Real.exp (p * osc h)) +
      ∑ i ∈ Finset.Icc 1 j, (⨆ x, ‖iteratedFDeriv ℝ i h x‖ₑ) ^ p ∂μ ≤ ENNReal.ofReal C

/-- **Invariances of the stationary law.** Let `μ` be a stationary law.
1. *Time.* For every start `s`, a height of law `μ` at time `s`, independent of the noise after
   `s`, is carried by the flow to a height whose centring has law `μ` at every `t > s`.
2. *Space.* `μ` is invariant under every affine isometry `e` of the plane that preserves the
   lattice (`x - y ∈ lℤ² ⇔ e x - e y ∈ lℤ²`): translations, reflections, the rotation by `π/2`.

Proposition 5.1: "is invariant under translations and reflections"; Step 3 of its proof: "All time
transitions commute with the unit transition, and so do translations and reflections by symmetry
of the equation and noise". Used in the proofs of Lemmas 6.1 and 6.12, in Step 1 of the proof of
Proposition 5.10 and in Steps 1 and 4 of the proof of Theorem 11.1. -/
def StationaryInvariance.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P → ∀ s : ℝ,
      ∀ H : Ω → Height, Measurable H → P.map H = μ →
        Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Set.Ici s ×ˢ Set.univ)) P →
      ∀ t : ℝ, s < t → P.map (fun ω => center l (flow η d v ξ s t (H ω) ω)) = μ) ∧
    ∀ e : Plane ≃ᵃⁱ[ℝ] Plane, (∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) →
      μ.map (fun h : Height => h.comp ⟨e, e.continuous⟩) = μ

/-- **Stationarity with the initial height integrated out.** For a stationary law `μ`, every regular
white noise, `s ≤ t` and every measurable `Φ ≥ 0` on heights that does not change when a constant
is added, `∫ μ(dh) E[Φ(flow s t h)] = ∫ Φ dμ`.

Used in Step 3 of the proof of Proposition 5.1, the proof of Corollary 5.3 ("By stationarity modulo
constants"), Steps 2 and 4 of the proof of Proposition 5.10, the proof of Corollary 5.11 and
Step 3 of the proof of Proposition 5.13: the paper's `E[Φ(H_t)] = E[Φ(H_0)]` for `H_0 ~ μ`, in the
form in which conditional expectations given `H_0` are functions of `h = H_0`. Typical
`Φ`: functions of the maximiser `m_s(h)`, of `osc h`, of `F_s(h, x) - F_s(h, y)`, of `∇h`. For
integrable `Φ` of both signs apply it to `Φ^±`. -/
def StationaryKernel.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P → ∀ s t : ℝ, s ≤ t →
  ∀ Φ : Height → ℝ≥0∞, Measurable Φ →
    (∀ (h : Height) (c : ℝ), Φ (h + ContinuousMap.const Plane c) = Φ h) →
    ∫⁻ h, ∫⁻ ω, Φ (flow η d v ξ s t h ω) ∂P ∂μ = ∫⁻ h, Φ h ∂μ

/-- **Change of units.** For `a > 0`, the image of a stationary law `μ` for `(d, v, l)`
under `h ↦ h(a ·)` is a stationary law for `(d/a, v, l/a)`.

Section 6.2: "In units of length `λ ∈ [1, l]` and time `λ²`, the parameters of (2.2)
become `(d/λ, l/λ, v)`. ... The rescaling takes `μ` to the stationary law in the new units by
uniqueness"; Section 8.1: "For `1 < d ≤ l < ∞` we obtain the solution ... and the
stationary law `μ` modulo constants from Proposition 5.1 in units of `dR`, with cutoff one
and side `l/d ≥ 1`" (`a = d`). Also used in the proof of Proposition 7.6 and in Section 10.6. In the
new unit `aR` a point `x'` is the old point `a x'` and the height (dimensionless) is unchanged.
Any `a > 0`. The paper says that the rescaling takes `μ` to the stationary law; here the image is a
stationary law, and with `StationaryLaw` at the new parameters it is the only one. -/
def StationaryUnits.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ → ∀ a : ℝ, 0 < a →
    IsStationaryLaw η (d / a) v (l / ENNReal.ofReal a)
      (μ.map (fun h : Height => h.comp ⟨fun x => a • x, by fun_prop⟩))

/-- **The stationary field is of order `√v`.** For `1 ≤ p < ∞` there is `C`, depending
on `η, d, l, p`, such that for `0 < v ≤ 1` and every point `x`,
`E_μ[|h(x)|^p] ≤ (C √v)^p` for every stationary law `μ` (mean-zero representative).

Step 1 of the proof of Lemma 7.1: "We show that `‖φ_t‖_{L^p(L²(𝕋_l))} ≤ C√v`"
(`φ_t` has law `μ`). Stated pointwise in `x` (stronger; Step 1 proves it pointwise and then
averages in `y`). The constant depends on `d, l` as in Lemma 7.1 ("`C` depending only on `d, l,
j, p` and `η`"); `0 < d ≤ l < ∞` instead of `0 < d ≤ 1 ≤ l`. -/
def StationarySmallStrength.Stmt : Prop :=
  ∀ (η : Mollifier) (d : ℝ) (l : ℝ≥0∞), 0 < d → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ v : ℝ, 0 < v → v ≤ 1 →
  ∀ μ : Measure Height, IsStationaryLaw η d v l μ → ∀ x : Plane,
    ∫⁻ h : Height, ENNReal.ofReal (|h x| ^ p) ∂μ ≤ ENNReal.ofReal ((C * Real.sqrt v) ^ p)

end KPZ.Foundations
