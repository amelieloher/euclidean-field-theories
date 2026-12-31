module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 8.22 (`p.exports`, paper line 2586): moments, forces and prediction
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Phi44

/-- **Proposition 8.22** (`p.exports`, paper lines 2586–2601, proof 2531–2620; setting 2398–2417).

Paper: *Let `λ = λ⁺_{n,M}(θ')` for a stop `(n, θ')`, let `0 ≤ m ≤ n`, and let `Y` and `X` be the waves of `φ_m` and `φ` with
momenta `q` and `p`.
(S3) The bound of Lemma 8.19 holds for `φ_m` and `φ`.
(S4) The wave of `φ_m` satisfies `‖Π_Y^⊥(𝓛_mY + ν_m²g_m𝒲_m(q))‖ + |‖Y‖⁻² - Ĉ_m(q)⁻¹| ≤ Cg_m²`, `‖Π_Y^⊥𝒲_m(q)‖ ≤ C`, and the
wave of `φ` satisfies `‖Π_X^⊥𝓛X‖ ≤ Cg` and `‖X‖⁻² ≤ C(ω(p) + θ'ℓ_n⁻²)`.
(S5) If `ℓ_m|p| ≤ 2`, then `‖U‖ ≤ Cℓ_mg_m`. There is an absolute constant `K_0` such that, if `p ≠ 0` and `i = i(p) ≤ m`, then
`‖U‖ + ‖∂U‖ ≤ Cg_i(K_0/b)^{m-i}‖X‖` and `|∂³U| ≤ Cg_i(K_0/b)^{m-i}‖X‖(ℓ_m/L)²⟦1⟧_{ϱ'/2}(·; φ_m)`.*

Form of the Lean statement.
* Ruling D7: `λ` is any mass with `IsStopMass … C̄ K' λ` (exactly one exists, Theorem 8.15), and `ν_i`, `g_i` are the values
  of any family of coordinates at `λ` (`IsFlowCoords` on `{λ}`; they exist and are unique by Theorem 8.15); the laws are `levelLaw` (of `φ_m`, density `∝ e^{-H_m}`) and `spinLaw` (of `φ`); `E[X|φ_m]` is
  `predict` (the conditional expectation given `φ_0`, then the one-step conditional laws: the Markov property, line 2488).
* Waves: `Y = wave j` for a momentum index `j` of the torus at level `m` (all momenta), `X = wave p` for an index `p` of the torus
  of side `L`. In (S5) `Y` has the momentum `ℓ_m p` modulo `2π`, `foldMomentum p`, as in the definition of `U` (line 2484);
  `U = predictionPerp`. `|p| = momNorm p` for the representative in `(-π, π]⁴` (line 2474), `ω(p) = omegaSymbol` of
  `torusMomentum p` (periodic), `i(p) = momentumLevel b |p|`, `θ'ℓ_n⁻² = θ'/(b^n)²`, `(ℓ_m/L)² = N_m⁻²` with `N_m` the side.
* `𝓛_mY = generator H_m Y`, `𝓛X = generator (gibbsEnergy L λ g) X` (lines 2478–2479); `𝒲_m(q) = wickCube` at `(ν_m, t_m)`;
  `Ĉ_m(q) = convSymbol (refCov … ν_m t_m) j` (the symbol, line 603).
* Norms in `L²` as lower integrals, never junk: "`‖A‖ + |B| ≤ Cg_m²`" is split into `‖A‖² ≤ (Cg_m²)²` and `|B| ≤ Cg_m²`
  (equivalent up to the factor 2 in `C`); likewise "`‖U‖ + ‖∂U‖ ≤ …`". `‖Y‖⁻²` and `‖X‖⁻²` are real numbers: the conclusion
  states `Y, X ∈ L²` (used throughout Sections 10–14) and `‖Y‖, ‖X‖ > 0`, so that `‖Y‖² = (sqNorm …).toReal` is the true norm
  and its reciprocal a true reciprocal. `‖∂U‖² = sqNormField` of the classical gradient; the conclusion states that `U` is `C³`
  (the paper differentiates it three times).
* Domain: (S3) states that the laws of `φ_j`, `j ≤ n`, and of the spins
  are probability measures; (S5) states that the prediction `E[X|φ_m]` is in `L²(φ_m)`, so that `⟨Y, E[X|φ_m]⟩` in `U` is a true
  integral. That `predict` is a chain of true conditional expectations is `WavePredictionIntegrable.Stmt`, and that the laws
  have densities at every bare mass is `FlowDomain.Stmt` (`Statements/Background/FlowDomain.lean`).
* (S3) is `SubGaussianMoments` with the same constant `C`.
* Order (constants report: "`∃` absolute `K₀`; small(F); `∃ C`"): `K_0` first, before `ϱ'` and `b` (Section 13 needs
  `K_0 ≤ b^κ` with `b` chosen after `κ`, line 4445); then `ϱ'`, `b`, `θ`, `Q`, `C̄`, `K'`; then `C` (independent of `g`); then
  `g` small; then the depth, the stop, the level and the momenta. The constants of Section 7.2 other than `ϱ'`, and `K`, do not
  appear and are chosen in the proof.
* `K_0` before `ϱ'` is more than the paper's proof gives directly: the paper takes
  `K_0 = 2max(1, C_G)` (line 2677), and `C_G` depends on the rate `ϱ'` (Lemma 8.21, `OddObservableStep.Stmt`). It is true, by
  this argument: fix one admissible rate `ϱ'_0` and take `K_0 = 2max(1, C_G(ϱ'_0))`. The rate enters this
  statement only through the bracket `⟦1⟧_{ϱ'/2}` of the last bound of (S5) (the stop and coordinate predicates, the laws and
  the waves do not contain it), and the bracket is antitone in the rate (`envGrowth_antitone_rate`), so the statement at
  `ϱ'_0` gives it at every `ϱ' ≤ ϱ'_0`, with the thresholds of `ϱ'_0`. The weaker order `∀ᶠ ϱ', ∃ K₀, ∀ᶠ b` would also serve
  every use (line 4445 chooses `b` after `K_0` and after the fixed `ϱ'`); the stronger order is kept so that `K_0` is one
  number for all rates. -/
def FlowExports.Stmt : Prop :=
  ∃ K₀ > (0 : ℝ),
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (mass : ℝ), IsStopMass b Q M θ g s.n s.θ' Cbar K' mass →
  ∀ ν r gc : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g s.sched s.n {mass} ν r gc → ∀ m ≤ s.n,
    let νm := ν m mass
    let gm := gc m mass
    -- (S3), with the laws
    (∀ j ≤ s.n, IsProbabilityMeasure (levelLaw b Q M mass g j)) ∧ IsProbabilityMeasure (spinLaw b Q M mass g) ∧
    SubGaussianMoments b Q M C mass g s.n ∧
    -- (S4), the waves of `φ_m`
    (∀ j : TorusSite (levelSide Q b M m),
      MemLp (wave j) 2 (levelLaw b Q M mass g m) ∧ 0 < sqNorm (levelLaw b Q M mass g m) (wave j) ∧
      sqNorm (levelLaw b Q M mass g m)
          (perpPart (levelLaw b Q M mass g m) (wave j)
            (fun φ => generator (flowEnergy b Q M mass g m) (wave j) φ +
              ((νm ^ 2 * gm : ℝ) : ℂ) * wickCube b m (levelSide Q b M m) νm (s.sched m) j φ)) ≤
        ENNReal.ofReal ((C * gm ^ 2) ^ 2) ∧
      ‖(((sqNorm (levelLaw b Q M mass g m) (wave j)).toReal)⁻¹ : ℂ) -
          (convSymbol (refCov b m (levelSide Q b M m) νm (s.sched m)) j)⁻¹‖ ≤ C * gm ^ 2 ∧
      sqNorm (levelLaw b Q M mass g m)
          (perpPart (levelLaw b Q M mass g m) (wave j) (wickCube b m (levelSide Q b M m) νm (s.sched m) j)) ≤
        ENNReal.ofReal (C ^ 2)) ∧
    -- (S4), the waves of the spins
    (∀ p : TorusSite (levelSide Q b M 0),
      MemLp (wave p) 2 (spinLaw b Q M mass g) ∧ 0 < sqNorm (spinLaw b Q M mass g) (wave p) ∧
      sqNorm (spinLaw b Q M mass g)
          (perpPart (spinLaw b Q M mass g) (wave p) (generator (gibbsEnergy (levelSide Q b M 0) mass g) (wave p))) ≤
        ENNReal.ofReal ((C * g) ^ 2) ∧
      ((sqNorm (spinLaw b Q M mass g) (wave p)).toReal)⁻¹ ≤
        C * (omegaSymbol (torusMomentum p) + s.θ' / ((b : ℝ) ^ s.n) ^ 2)) ∧
    -- (S5), the prediction
    (∀ p : TorusSite (levelSide Q b M 0),
      MemLp (predict b Q M mass g (wave p) m) 2 (levelLaw b Q M mass g m) ∧
      ContDiff ℝ 3 (predictionPerp b Q M mass g m p) ∧
      ((b : ℝ) ^ m * momNorm p ≤ 2 →
        sqNorm (levelLaw b Q M mass g m) (predictionPerp b Q M mass g m p) ≤ ENNReal.ofReal ((C * (b : ℝ) ^ m * gm) ^ 2)) ∧
      (p ≠ 0 → momentumLevel b (momNorm p) ≤ m →
        let i := momentumLevel b (momNorm p)
        let bound := C * gc i mass * (K₀ / b) ^ (m - i) *
          Real.sqrt (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
        sqNorm (levelLaw b Q M mass g m) (predictionPerp b Q M mass g m p) ≤ ENNReal.ofReal (bound ^ 2) ∧
        sqNormField (levelLaw b Q M mass g m) (classicalGrad (predictionPerp b Q M mass g m p)) ≤
          ENNReal.ofReal (bound ^ 2) ∧
        ∀ (φ : TorusField (levelSide Q b M m)) (xs : Fin 3 → TorusSite (levelSide Q b M m)),
          ‖derivEntryC 3 (predictionPerp b Q M mass g m p) φ xs‖ ≤
            bound * (((levelSide Q b M m : ℕ) : ℝ) ^ 2)⁻¹ * envGrowth (ϱ' / 2) 1 xs φ))

end Phi44
