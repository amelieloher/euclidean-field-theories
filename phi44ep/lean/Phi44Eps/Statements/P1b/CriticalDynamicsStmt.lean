module

public import Phi44Eps.Defs.P1b.CriticalDynamicsDefs

/-!
# Theorem F: the critical dynamics (`t.dynamics`, paper lines 357–370)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-- **Theorem F** (`t.dynamics`, line 357, "Critical dynamics").

Paper: "Let `0 < ε < ε_*` and `0 < g < ∞`, and let `φ(0,·)` be the critical field. Let `ξ` be a white noise on `[0,∞) × ℤ³` which is
independent of `φ(0,·)`. There is exactly one solution of `∂ₜφ = −(Aφ + λ_cφ + gφ³) + √2ξ` for which the sums `∑_y |A(0,y)φ(t,y)|` are
integrable in `t` on bounded intervals. It is stationary and reversible. It is the limit in law of the dynamics on tori, at finitely many
sites and uniformly on bounded time intervals, if first their side tends to infinity at a mass `λ > λ_c` and then `λ ↓ λ_c`. For every rate
`κ > 0` the limit `1/a(κ) = lim_n κ|𝒬_n|⁻¹ ∫₀^∞ e^{-κt}(−∂ₜ𝔼[φ(0,𝒬_n)φ(t,𝒬_n)])dt` exists, and `0 < 1/a(κ) ≤ 1`."

Form of the statement.
* `ε_*` is any number below `ε₁`: the statement holds for all small `ε_*`. It contains no `R_*`.
* The critical mass and the critical field are the paper's objects (`CriticalObjectsWellDefined`, rule J), and the setting of the
  theorem, a critical field with an independent white noise, exists on some probability space.
* The class of solutions. The paper asks that the sums `∑_y |A(0,y) φ(t,y)|` at the site `0` are integrable in `t`; `IsLangevinSolution` asks it at every site. The second clause says that for continuous
  paths the first condition implies the second, so the two classes are the same.
* "Exactly one solution": on EVERY probability space with this setting there is a solution `φ` with `φ 0 = φ₀`, and two solutions with the
  given noise and (almost surely) the given initial field agree almost surely at all sites and times. No adaptedness is assumed in the
  uniqueness, as in the proof (line 5693); so this is stronger than uniqueness among adapted solutions or uniqueness in law.
* The two limits are one after the other. `Qtor λ n` is THE law of the stationary dynamics on the torus of side `n`, continued
  periodically (every law of it is `Qtor λ n`, and `Qtor λ n` is one); for every `λ > λ_c` it converges weakly on `C([0,∞), ℝ^{ℤ³})` to some
  `Qlat λ` as `n → ∞`, and `Qlat λ` converges to `Q`, the law of the critical dynamics, as `λ ↓ λ_c`. The topology is that of uniform
  convergence on bounded time intervals at every site (line 5793), so this is the convergence at finitely many sites, uniformly on
  bounded time intervals. The critical dynamics has the same law `Q` on every probability space.
* `HasMobility φ P κ` contains the existence of the limit, the bounds, and the convergence of the integrals in (e.mobility). -/
def CriticalDynamics.Stmt : Prop :=
  ∃ ε₁ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₁, ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    CriticalObjectsWellDefined ε g ∧
    (∀ u : ℝ≥0 → Field, (∀ x, Continuous fun t => u t x) →
      (∀ T : ℝ≥0, ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖latticeInteraction ε 0 y * u s.toNNReal y‖ₑ < ⊤) →
        ∀ (x : Site) (T : ℝ≥0), ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖latticeInteraction ε x y * u s.toNNReal y‖ₑ < ⊤) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
      IsProbabilityMeasure P ∧ IsNoiseWithInitialField (criticalLaw ε g) W φ₀ P) ∧
    ∃ (Q : ProbabilityMeasure C(ℝ≥0, Field)) (Qlat : ℝ → ProbabilityMeasure C(ℝ≥0, Field))
      (Qtor : ℝ → ℕ+ → ProbabilityMeasure C(ℝ≥0, Field)),
      (∀ lam, criticalMass ε g < lam → ∀ (n : ℕ+) (Q' : Measure C(ℝ≥0, Field)),
        IsTorusDynamicsLaw ε g lam n Q' ↔ Q' = Qtor lam n) ∧
      (∀ lam, criticalMass ε g < lam → Tendsto (Qtor lam) atTop (𝓝 (Qlat lam))) ∧
      Tendsto Qlat (𝓝[>] criticalMass ε g) (𝓝 Q) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
        IsNoiseWithInitialField (criticalLaw ε g) W φ₀ P →
        (∃ φ : ℝ≥0 → Ω → Field, φ 0 = φ₀ ∧
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ P) ∧
        (∀ φ φ' : ℝ≥0 → Ω → Field, φ 0 =ᵐ[P] φ₀ → φ' 0 =ᵐ[P] φ₀ →
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ P →
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ' P →
          ∀ᵐ ω ∂P, ∀ t, φ t ω = φ' t ω) ∧
        ∀ φ : ℝ≥0 → Ω → Field, φ 0 =ᵐ[P] φ₀ →
          IsLangevinSolution (latticeInteraction ε) (criticalMass ε g) g.toReal W φ P →
          IsStationaryProcess φ P ∧ IsReversibleProcess φ P ∧ HasPathLaw φ P Q ∧
          ∀ κ : ℝ, 0 < κ → HasMobility φ P κ

end Phi44Eps
