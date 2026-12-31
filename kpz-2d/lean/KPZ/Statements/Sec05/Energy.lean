module

public import KPZ.Statements.Sec05.Basic
public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Proposition 5.10 with its step (5.10), and Corollary 5.11

Uses.
* (5.10): Proposition 5.6, Lemma 5.9. No noise and no flow: see `DesignatedPairs`.
* Proposition 5.10: (5.10), Lemma 5.8, stationarity and translation invariance of `μ`
  (`KPZ.Foundations.StationaryKernel`, `StationaryInvariance`).
* Corollary 5.11: Lemma 5.2, Proposition 5.10.

Used by.
* Proposition 5.10: Corollary 5.11, Proposition 5.13 (orders `1`, `2`, `2p`), Proposition 5.15
  (order `2p`), Theorem 6.4 (order `1`), Proposition 6.11 (Step 3 of the proof).
* Corollary 5.11: Proposition 5.15 (Step 4 of the proof, order `2p(k+1)`), Lemma 6.7, Theorem 6.4
  (Step 6 of the proof), Lemma 6.8, Lemma 6.10 (Step 2 of the proof, at a centre `z`). Every use is
  at one time.

Norms in `L^p` are Mathlib's `eLpNorm`, in `[0, ∞]`: a lower Lebesgue integral, defined
without measurability, so a bound on it contains finiteness but not measurability. The functions
bounded here are measurable by `KPZ.Foundations.MaximiserMeasurable` (`pairDensity η l r A` is
`pairing η r 1 l A A`) and `JointTime`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- A smoothing time `s` is admissible on `𝕋_l`: `s ≥ 1`, and `s ≤ 4` unless `l = 1`.

Proposition 5.10: "Call `s` admissible if `s ≥ 1`, and `s ≤ 4` unless
`l = 1`." -/
def IsAdmissibleTime (l : ℝ≥0∞) (s : ℝ) : Prop := 1 ≤ s ∧ (s ≤ 4 ∨ l = 1)

/-- The test `f(X) = ∏_{a < q} ρ_D(x_{2a} - x_{2a+1})` of `q` designated pairs among `2q` positions,
`ρ_D` periodised; positions are numbered from `0` (`finProdFinEquiv (a, b) = 2a + b`).

Step 3 of the proof of Proposition 5.10: "let `f(X) = ∏_{a ≤ q} ρ_D(x_{2a-1} - x_{2a})`, so
`∫f dA^{⊗n} = R_D(A)^q`." -/
def designatedPairs (η : Mollifier) (l : ℝ≥0∞) (D : ℝ) (q : ℕ) (X : Fin (q * 2) → Plane) : ℝ :=
  ∏ a : Fin q, periodize l (rescale D η.autocorr)
    (X (finProdFinEquiv (a, 0)) - X (finProdFinEquiv (a, 1)))

/-- **Intermediate result (5.10) in the proof of Proposition 5.10** (Step 3 of the proof,
"We estimate `q` designated pairs before stopping").

"For `d ≤ D ≤ λ = √T` let `f(X) = ∏_{a≤q} ρ_D(x_{2a-1} - x_{2a})` ... We show
`E_μ[∫𝒫^w_{1,S}f dm̄_0^{⊗n}] ≤ C (Γ_D/(λ²Γ_λ))^q M_* (λ²Γ_λ)^{p'}`", with `n = 2q`, `q > p' + 2`,
`0 < T ≤ 1`, `S = 1 + T`, where `M_*` bounds the tails `K^{p'} P_μ{R_h(m_1) > KΓ_h}`, extended
to `m̄_0 = m_S(H_0)` by Step 1 of the proof at the cost of a constant.

Difference of form: the proof uses of `m̄_0` only that it is a random probability measure with
the tail bound `P{R_h(m̄_0) > KΓ_h} ≤ M K^{-p'}` for `d ≤ h ≤ 1`, `K > 0`. So the statement is
made for every random probability measure `A` on `𝕋_l` (a measure on the plane, read modulo
`lℤ²`) with such a bound; the noise, the flow and `μ` do not enter. Proposition 5.10 applies it
with `Ω = Height`, `P = μ`, `A(h) = m_{1+T}(h)`, `M = C M_*`. `C` depends only on
`p'`, `q` and `η`, and the bound is linear in `M`. -/
def DesignatedPairs.Stmt : Prop :=
  ∀ η : Mollifier, ∀ p' : ℝ, 1 ≤ p' → ∀ q : ℕ, p' + 2 < q → ∃ u₀ C : ℝ, 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ T D : ℝ, T ≤ 1 → d ≤ D → D ≤ Real.sqrt T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : Ω → Measure Plane), Measurable A → (∀ᵐ ω ∂P, IsProbabilityMeasure (A ω)) →
    ∀ M : ℝ, (∀ h K : ℝ, d ≤ h → h ≤ 1 → 0 < K →
      P {ω | K * gammaFactor η d v h < pairDensity η l h (A ω)} ≤ ENNReal.ofReal (M / K ^ p')) →
      let Γ := gammaFactor η d v
      ∫⁻ ω, ENNReal.ofReal (∫ Z, attractedTransfer η d v l 1 (1 + T) (designatedPairs η l D q) Z
          ∂Measure.pi fun _ => A ω) ∂P ≤
        ENNReal.ofReal (C * (Γ D / (T * Γ (Real.sqrt T))) ^ q * M *
          (T * Γ (Real.sqrt T)) ^ p')

/-- **Proposition 5.10** (Energy of the maximiser).

"For every `1 ≤ p < ∞` there are `u₀ > 0` and `C`, depending only on `p` and `η`, such that the
following holds whenever `u ≤ u₀`. Call `s` admissible if `s ≥ 1`, and `s ≤ 4` unless `l = 1`. For
admissible `s` and `d ≤ h ≤ 1`,
`‖∬ρ_h(y - z) m_s(dy) m_s(dz)‖_{L^p(μ)} ≤ C Γ_h`, `‖|m_s|²_w‖_{L^p(μ)} ≤ C u`."

Differences of form:
* `u = u_R` in the weak range (`WeakCoupling η u₀ d v`); `1 ≤ l < ∞` (Section 5.1).
* `m_s = m_s^0(h)` is the planar lift `maximiser s h 0`; `∬ρ_h dm_s dm_s` is `pairDensity`
  with `ρ_h` periodised, `|m_s|²_w` is `pairing`; both depend only on the measure on `𝕋_l`.
  The letter `h` of the scale is `r` below. -/
def MaximiserEnergy.Stmt : Prop :=
  ∀ η : Mollifier, ∀ p : ℝ, 1 ≤ p → ∃ u₀ C : ℝ, 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ s : ℝ, IsAdmissibleTime l s →
      (∀ r : ℝ, d ≤ r → r ≤ 1 →
        eLpNorm (fun h : Height => pairDensity η l r (maximiser s h 0)) (ENNReal.ofReal p)
          μ ≤ ENNReal.ofReal (C * gammaFactor η d v r)) ∧
      eLpNorm (fun h : Height => pairing η d v l (maximiser s h 0) (maximiser s h 0))
        (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C * referenceCoupling η d v)

/-- **Corollary 5.11** (Change of the height).

"With `p, u₀` as in Proposition 5.10 and `C` depending only on `p` and `η`, let `0 ≤ T ≤ 1` and
let `S - T` and `S` be admissible. If `H_0` is distributed by `μ` and `u ≤ u₀`, then `𝒴_t` of
Lemma 5.2 satisfies `‖sup_{0≤t≤T}|𝒴_t|‖_{L^p} ≤ C (uT)^{1/2}`."

Differences of form:
* The supremum in time is outside the norm, `sup_{0≤t≤T} ‖𝒴_t‖_{L^p} ≤ C(uT)^{1/2}`. This
  is weaker than the text. All uses (Proposition 5.15, Lemmas 6.7, 6.8 and 6.10, Theorem 6.4)
  are at one time.
* The pair `(H_0, noise)` is `(q.1, q.2)` under `μ ⊗ P`: `H_0` has law `μ` and is independent of the
  noise after `0`.
* `𝒴_t = F_{S-t}(H_t, x) - F_S(H_0, x)` at every centre `x`; the paper has `x = 0`.
  Step 2 of the proof of Lemma 6.10 applies the corollary "at `z` in the original units". `μ` is
  invariant under translations.
* The threshold `u₀` depends on `p` and `η`, as that of Proposition 5.10 (at an even order `≥ p`).
* `1 ≤ S - T` and "`S ≤ 4` unless `l = 1`" express that `S - T` and `S` are admissible. -/
def HeightChange.Stmt : Prop :=
  ∀ η : Mollifier, ∀ p : ℝ, 1 ≤ p → ∃ u₀ C : ℝ, 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ S T : ℝ, 0 ≤ T → T ≤ 1 → IsAdmissibleTime l (S - T) → IsAdmissibleTime l S →
    ∀ x : Plane, ∀ t ∈ Set.Icc 0 T,
      eLpNorm (fun q : Height × Ω => valueAlong η d v ξ S t q.1 x q.2) (ENNReal.ofReal p)
          (μ.prod P) ≤
        ENNReal.ofReal (C * Real.sqrt (referenceCoupling η d v * T))

end KPZ
