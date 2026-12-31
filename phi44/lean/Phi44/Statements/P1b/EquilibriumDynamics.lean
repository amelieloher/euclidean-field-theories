module

public import Phi44.Defs.P1b.Critical
public import Phi44.Statements.Foundations.P1b.Dynamics
public import Phi44.Defs.S1011.Domains
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem D (`t.OU`, paper line 209): equilibrium dynamics
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace Phi44

/-- **Theorem D** (`t.OU`, paper line 209, "Equilibrium dynamics").

Paper (lines 210–213): "For `g` sufficiently small there is `η_∞ = η_∞(g)` with `η_∞ν_∞ < 1` such that, as `R → ∞`, the
processes `t ↦ Rφ(R²t, ⌊R·⌋)`, tested against finitely many Schwartz functions, converge jointly in law, locally uniformly in
`t ∈ [0,∞)`, to those of the solution of (e.linear) with `η = η_∞` and `ν = ν_∞`. As `g ↓ 0`,
`η_∞ = 1 − (log(4/3)/(8π²)) g + o(g)`." Here `φ` solves (e.langevin) at `λ_c` from the critical field, independent of the noise
(lines 197–201).

Encoding and differences of form.
* `η_∞(g)` is the one object `criticalMobility g` (the infimum of line 270, see `Phi44.Defs.P1b.Critical`), not an
  existential, so that Theorem E and Proposition 1.3 speak of the same number (rule 3); `ν_∞(g)` is `stiffness g`, `λ_c` is
  `criticalMass g`, `μ` is `criticalLaw g` (`Phi44.Defs.P1.Critical`). So the statement also contains line 270 (the
  mobility of the limit is the static infimum); its proof uses the intermediate `Phi44.MobilityEqLimit.Stmt` (proved from
  Section 13 and the proof of Theorem E) to read the `η_∞ = lim α_R(0)⁻¹` of its proof (line 4933) as `criticalMobility g`.
  The paper's `ν_∞` is that of the flow (line 4933); it is `stiffness g` by `Phi44.FlowStiffnessEq.Stmt`.
* The conclusion contains `CriticalLawWellDefined g` (critical mass and law are the paper's),
  `StiffnessDefined g` (`ν_∞` is a positive limit; not the Green-function condition of `CriticalObjectsWellDefined`, which
  neither the statement nor its proof reads), `η_∞ > 0` (so the infimum is over a nonempty set), and
  `FreeFieldCovarianceIntegrable.Stmt` (the covariance of `Φ(0)` read by `IsLinearSolution` is the paper's
  `[ν_∞(−Δ)]^{-1}`).
* "the processes `t ↦ Rφ(R²t, ⌊R·⌋)`": for EVERY solution `φ` of e.langevin at `λ_c` (`IsCriticalLangevin`) on every
  probability space (Lemma 13.1: there is exactly one, `Phi44.CriticalLangevinExists.Stmt`, `Phi44.CriticalLangevinUnique.Stmt`).
  Likewise "the solution of (e.linear)": every solution (`IsLinearSolution`); all have the same law of tested paths
  (`Phi44.LinearDynamicsUniqueLaw.Stmt`, used at line 5008). Ruling 2(b): the statement asserts that both kinds of solutions
  exist (on some probability space), so it is not vacuous.
* "tested against `f`": `∫ f(y) Rφ(R²t, ⌊Ry⌋) dy` (`rescaledTested`). The conclusion states that this integral converges
  absolutely for all `t ≥ 0` and is continuous in `t`, a.s., for every `R > 0` (the paper takes this for granted when it calls
  them processes converging locally uniformly in `t`; without it the integral would be a junk value).
* "converge jointly in law, locally uniformly in `t ∈ [0,∞)`" for `f₁, …, fₙ`: convergence in distribution
  (`TendstoInDistribution`, weak convergence of laws, which includes the a.e.-measurability of the paths) of the
  `C([0,∞), ℝⁿ)`-valued paths, with the topology of local uniform convergence, as `R → ∞` over `R > 0`.
* "for `g` sufficiently small": `∃ g₀ > 0, ∀ g ∈ (0, g₀)`; the expansion as `g ↓ 0`
  has its own threshold `δ(ε) ≤ g₀`. -/
def EquilibriumDynamics.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ),
    (∀ g ∈ Set.Ioo 0 g₀,
      CriticalLawWellDefined g ∧ StiffnessDefined g ∧ 0 < criticalMobility g ∧
      criticalMobility g * stiffness g < 1 ∧ FreeFieldCovarianceIntegrable.Stmt ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
        IsProbabilityMeasure P ∧ IsCriticalLangevin g ξ φ P) ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ξ' : (ℝ × Space → ℝ) → Ω' → ℝ)
          (Φ : ℝ → Ω' → RealDistribution),
        IsProbabilityMeasure P' ∧ IsLinearSolution (criticalMobility g) (stiffness g) ξ' Φ P') ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (ξ' : (ℝ × Space → ℝ) → Ω' → ℝ) (Φ : ℝ → Ω' → RealDistribution),
        IsLinearSolution (criticalMobility g) (stiffness g) ξ' Φ P' →
      ∀ (n : ℕ) (f : Fin n → SchwartzTestFn),
        (∀ R : ℝ, 0 < R → ∀ j, ∀ᵐ ω ∂P,
          (∀ t : ℝ, 0 ≤ t → Integrable (fun y : Space => f j y * (R * φ (R ^ 2 * t) ω (floorSite R y)))) ∧
          Continuous fun t : ℝ≥0 => rescaledTested φ R (f j) t ω) ∧
        TendstoInDistribution (fun R : Set.Ioi (0 : ℝ) => rescaledPath φ R f) atTop (testedPath Φ f)
          (fun _ => P) P') ∧
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ g₀ ∧ ∀ g ∈ Set.Ioo 0 δ,
      |criticalMobility g - (1 - Real.log (4 / 3) / (8 * Real.pi ^ 2) * g)| ≤ ε * g

end Phi44
