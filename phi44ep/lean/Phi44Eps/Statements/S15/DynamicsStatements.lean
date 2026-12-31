module

public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Defs.S15.Response
public import Phi44Eps.Defs.S5.Volume

/-!
# Construction of the dynamics: Proposition 15.6 (paper, lines 5463–5468, 5661–5714, 5790–5796)

* `CriticalLimitOfMoments.Stmt`: the unnumbered facts of lines 5463–5468 with e.vol.l1: the critical field is the critical limit of the fields on tori.
* `IsWellPosedLangevin ε g m μ Q`: "there is exactly one solution, it is stationary and reversible, and it has the law `Q`" on every probability space, for the equation on `ℤ³`
  with the mass `m` and the initial law `μ`. The clauses are those of Theorem F (`CriticalDynamics.Stmt` of P1b), so the theorem reads them off.
* `LangevinTorusLimit.Stmt`: the three steps of the proof of Proposition 15.6 for any converging sequence of masses. The paper uses them twice, for `λ_j ↓ λ_c` (line 5696)
  and for `λ_j = λ` (line 5791, "The three steps of its proof also apply to this mass").
* `CriticalDynamicsConstruction.partSolution.Stmt`, `.partLimit.Stmt`: Proposition 15.6.

The law of the paths on a torus is that of the periodic field on `ℤ³` (line 5674). For `v ∈ ℓ¹(ℤ³)` and a periodic field `∑_x v(x)φ(x)` is the pairing of the periodisation of
`v` with the field on the torus, which is the paper's `X_v` on `𝕋_n` (line 5457). So `pathCorr Q v w t` is `𝔼[X_v(0)X_w(t)]` in both cases.

Range of `ε`: the paper has `0 < ε < ε_*` (line 5662). The proofs use only Section 5, so the statements are for `0 < ε ≤ 1/5`, the range of that section.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-- `𝔼[X_v(0) X_w(t)]` (e.vol.twotime, line 5687) for a process with values in the fields on `ℤ³`, as a function of the law `Q` of its paths. -/
noncomputable def pathCorr (Q : Measure C(ℝ≥0, Field)) (v w : Field) (t : ℝ≥0) : ℝ :=
  ∫ u, fieldPairing v (u 0) * fieldPairing w (u t) ∂Q

/-- The sums `X_v(0)`, `X_w(t)` converge absolutely, almost surely, and their product is integrable: `pathCorr Q v w t` is the paper's object (rule J). -/
structure HasPathCorr (Q : Measure C(ℝ≥0, Field)) (v w : Field) (t : ℝ≥0) : Prop where
  summable : ∀ᵐ u ∂Q, (Summable fun x => |v x * u 0 x|) ∧ Summable fun x => |w x * u t x|
  integrable : Integrable (fun u : C(ℝ≥0, Field) => fieldPairing v (u 0) * fieldPairing w (u t)) Q

/-- The equation e.langevin on `ℤ³` with the mass `m`, started from a field with the law `μ` which is independent of the noise, has exactly one solution in the class of Theorem F; it is
stationary and reversible, and `Q` is the law of its paths (Theorem F, lines 357–363; Proposition 15.6). -/
structure IsWellPosedLangevin (ε : ℝ) (g : ℝ≥0∞) (m : ℝ) (μ : Measure Field) (Q : Measure C(ℝ≥0, Field)) : Prop where
  /-- On every probability space with a noise and an initial field there is a solution. -/
  exists_solution : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
    IsNoiseWithInitialField μ W φ₀ P → ∃ φ : ℝ≥0 → Ω → Field, φ 0 = φ₀ ∧ IsLangevinSolution (latticeInteraction ε) m g.toReal W φ P
  /-- Two solutions with the same noise and the same initial field agree at all times and sites. -/
  unique : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
    IsNoiseWithInitialField μ W φ₀ P → ∀ φ φ' : ℝ≥0 → Ω → Field, φ 0 =ᵐ[P] φ₀ → φ' 0 =ᵐ[P] φ₀ →
      IsLangevinSolution (latticeInteraction ε) m g.toReal W φ P → IsLangevinSolution (latticeInteraction ε) m g.toReal W φ' P → ∀ᵐ ω ∂P, ∀ t, φ t ω = φ' t ω
  /-- Every solution is stationary and reversible and has the law `Q`. -/
  law : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
    IsNoiseWithInitialField μ W φ₀ P → ∀ φ : ℝ≥0 → Ω → Field, φ 0 =ᵐ[P] φ₀ → IsLangevinSolution (latticeInteraction ε) m g.toReal W φ P →
      IsStationaryProcess φ P ∧ IsReversibleProcess φ P ∧ HasPathLaw φ P Q

/-- **The critical field is the critical limit of the fields on tori** (unnumbered facts, lines 5463–5468, with e.vol.l1). Paper: "By Lemma 5.8, the moments of finitely many spins converge in the critical
limit to those of the critical field. This holds without cutoff, and under `𝔼_r` uniformly for `r` in a compact interval. … `𝔼[X_v X_w]` on `𝕋_n` `⟶` `𝔼[X_v X_w]` for the critical field
(`v, w ∈ ℓ¹(ℤ³)`) in the critical limit."

Form. The first part is `ConvergesLocally`: moments and exponential moments of finitely many spins. The case with a cutoff `r` is contained in Lemma 15.1 (`h = 0`). `v` acts on the torus through its
periodisation. "Close to criticality `𝔼[φ(0)²]` is bounded" is asserted too. All `0 < g ≤ ∞`. -/
def CriticalLimitOfMoments.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g →
    LatticeLawExists ε g (criticalMass ε g) 0 0 ∧
    ConvergesLocally (fun q : ℝ × ℕ+ => torusFieldLaw q.2 ε g q.1 ⊤ 0) (criticalLimit ε g) (criticalLaw ε g) ∧
    (∃ M : ℝ, CloseToCriticality ε g fun lam n => ∀ x : TorusSite n, Integrable (fun φ => φ x ^ 2) (torusLaw n ε g lam 0 0) ∧ ∫ φ, φ x ^ 2 ∂torusLaw n ε g lam 0 0 ≤ M) ∧
    ∀ v w : Field, Summable (fun x => |v x|) → Summable (fun x => |w x|) →
      MemLp (fieldPairing v) 2 (criticalLaw ε g) ∧ MemLp (fieldPairing w) 2 (criticalLaw ε g) ∧
      Tendsto (fun q : ℝ × ℕ+ => ∫ φ, fieldPairing (periodize q.2 v) φ * fieldPairing (periodize q.2 w) φ ∂torusLaw q.2 ε g q.1 0 0) (criticalLimit ε g)
        (𝓝 (∫ φ, fieldPairing v φ * fieldPairing w φ ∂criticalLaw ε g))

/-- **Limits of the dynamics on tori** (intermediate statement: the three steps of the proof of Proposition 15.6, lines 5691–5713, for any converging masses). Let `λ_j → λ` be real numbers and
`n_j → ∞`, and let the laws of the fields on the tori converge locally to a law `μ` on `ℤ³`. Then the equation with the mass `λ` and the initial law `μ` has exactly one solution, it is
stationary and reversible, the laws of the paths of the dynamics on the tori converge to that of the solution, and the correlations of `X_v(0)` and `X_w(t)` converge for `v, w ∈ ℓ¹(ℤ³)`.

The paper uses this for `λ_j ↓ λ_c` with the critical field, and in the proof of Theorem F for `λ_j = λ > λ_c` with the free state (line 5791). In the proof only the moment bound e.ferro.second enters,
which holds for all masses in a bounded set. `Qs j` is any law of the paths on the torus of index `j`; there is exactly one (`TorusDynamicsLawUnique.Stmt`). -/
def LangevinTorusLimit.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (lams : ℕ → ℝ) (ns : ℕ → ℕ+) (lam : ℝ) (μ : Measure Field), IsProbabilityMeasure μ → Tendsto lams atTop (𝓝 lam) → Tendsto ns atTop atTop →
      ConvergesLocally (fun j => torusFieldLaw (ns j) ε g (lams j) ⊤ 0) atTop μ →
      ∃ Q : ProbabilityMeasure C(ℝ≥0, Field), IsWellPosedLangevin ε g lam μ Q ∧
        (∀ v w : Field, Summable (fun x => |v x|) → Summable (fun x => |w x|) → ∀ t, HasPathCorr Q v w t) ∧
        ∀ Qs : ℕ → ProbabilityMeasure C(ℝ≥0, Field), (∀ j, IsTorusDynamicsLaw ε g (lams j) (ns j) (Qs j)) →
          Tendsto Qs atTop (𝓝 Q) ∧
          ∀ v w : Field, Summable (fun x => |v x|) → Summable (fun x => |w x|) → ∀ t,
            (∀ j, HasPathCorr (Qs j) v w t) ∧ Tendsto (fun j => pathCorr (Qs j) v w t) atTop (𝓝 (pathCorr Q v w t))

/-- **The dynamics on a torus has one law** (unnumbered fact, line 5673): "there is exactly one solution for every initial field. It is stationary and reversible if the initial field has the density
proportional to `e^{-H}`." For every real mass and every side there is exactly one law `Q` of the paths, as a periodic field on `ℤ³`, and every solution is stationary and reversible. It follows from the background
statements `FiniteLangevinPathExistsUnique.Stmt` and `FiniteLangevinReversible.Stmt` of P1b, since for `g < ∞` the torus law is the law with the density proportional to `e^{-H}`. -/
def TorusDynamicsLawUnique.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ+),
    (∃ Q : ProbabilityMeasure C(ℝ≥0, Field), ∀ Q' : Measure C(ℝ≥0, Field), IsTorusDynamicsLaw ε g lam n Q' ↔ Q' = Q) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n),
      IsTorusDynamics ε g lam n W φ P → IsStationaryProcess φ P ∧ IsReversibleProcess φ P

/-- **Proposition 15.6, The critical dynamics** (`p.vol.dynamics`, line 5683), the solution. Paper: "Let `φ(0,·)` be the critical field and `ξ` an independent white noise. Equation (e.langevin) has exactly one
solution for which the sums `∑_y |A(0,y)φ(t,y)|` are integrable in `t` on bounded intervals. It is stationary and reversible."

Form. `IsWellPosedLangevin` with the mass `λ_c` and the critical field: on every probability space there is a solution, any two solutions agree, and all have the same law `Q`, which `partLimit` shares.
The class of solutions is that of Theorem F (see `IsLangevinPath`). -/
def CriticalDynamicsConstruction.partSolution.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    LatticeLawExists ε g (criticalMass ε g) 0 0 ∧ ∃ Q : ProbabilityMeasure C(ℝ≥0, Field), IsWellPosedLangevin ε g (criticalMass ε g) (criticalLaw ε g) Q

/-- **Proposition 15.6, The critical dynamics** (`p.vol.dynamics`, line 5683), the critical limit. Paper: "In the critical limit the stationary dynamics on `𝕋_n` converges to it in law, at finitely many
sites and uniformly on bounded time intervals. For all `v, w ∈ ℓ¹(ℤ³)` and `t ≥ 0` also `𝔼[X_v(0)X_w(t)]` on `𝕋_n` `⟶` `𝔼[X_v(0)X_w(t)]` on `ℤ³` in the critical limit."

Form. `Q` is any law of the critical dynamics, and `Qtor λ n` that of the dynamics on the torus as a periodic field (`TorusDynamicsLawUnique.Stmt`). The convergence in law is weak convergence on `C([0,∞), ℝ^{ℤ³})`, the space of
line 5793. `pathCorr` on the torus is the correlation of the periodisations. -/
def CriticalDynamicsConstruction.partLimit.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ →
    ∀ (Q : ProbabilityMeasure C(ℝ≥0, Field)) (Qtor : ℝ → ℕ+ → ProbabilityMeasure C(ℝ≥0, Field)), IsWellPosedLangevin ε g (criticalMass ε g) (criticalLaw ε g) Q →
      (∀ lam (n : ℕ+), IsTorusDynamicsLaw ε g lam n (Qtor lam n)) →
      Tendsto (fun q : ℝ × ℕ+ => Qtor q.1 q.2) (criticalLimit ε g) (𝓝 Q) ∧
      ∀ v w : Field, Summable (fun x => |v x|) → Summable (fun x => |w x|) → ∀ t,
        HasPathCorr Q v w t ∧ (∀ lam (n : ℕ+), HasPathCorr (Qtor lam n) v w t) ∧
        Tendsto (fun q : ℝ × ℕ+ => pathCorr (Qtor q.1 q.2) v w t) (criticalLimit ε g) (𝓝 (pathCorr Q v w t))

end Phi44Eps
