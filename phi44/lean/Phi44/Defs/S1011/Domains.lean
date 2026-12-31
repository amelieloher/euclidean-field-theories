module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Defs.P1.Critical
public import Phi44.Statements.Foundations.S1011.FreeState

/-!
# The domains of the literal formulas read in Sections 10 and 11

A literal formula may be total, but every statement that reads it at an argument asserts the condition that
makes it the paper's object there. The statements of Sections 10–11 read three groups of literal formulas; each group has
one predicate here, which the statements conclude.

* `FlowInDomain b Q M λ g`: the energies `H_m = flowEnergy b Q M λ g m` of the torus of depth `M` at the bare mass `λ` are
  the paper's, and so are their laws `levelLaw = gibbsLaw H_m`: every step `H_m ↦ H_{m+1}` is in the domain of `rgStep`
  (`StepDomain`: every slice of `e.Rmap` is integrable, paper line 284), and every `e^{-H_m}`, `m ≤ M`, has a finite positive
  normaliser (`HasGibbsDensity`, line 274). The background `FlowDomain.Stmt` gives it at every bare mass and
  `g > 0` (`flowInDomain_of_flowDomain`, proved below), so the conclusions need no further hypothesis.
* `CriticalFieldDefined g`: the literal formulas `criticalMass` (an `sInf` of the masses where the literal
  `susceptibility` is finite), `criticalLaw` (a `limUnder`), `twoPoint` (a Bochner integral) and `latticeGreen` (a Bochner
  integral of `1/ω`) of Part I, as read at `g`. Since `criticalMass g` reads `susceptibility g λ`, hence `freeState g λ`, at
  every mass `λ`, the predicate certifies the free state at every mass: at every `λ` the box Gibbs measures are probability
  measures, they converge weakly (so the `limUnder` in `freeState g λ` is a limit), locally with all moments, to
  `freeState g λ` (`IsFreeState`, which contains the integrability of every polynomial of finitely many spins), and the
  correlations `E[φ(0)φ(x)]` of `freeState g λ` are nonnegative (so `ENNReal.ofReal` in `susceptibility` clips nothing);
  further `susceptibility g λ` is finite exactly for `λ > criticalMass g`, and `1/ω` is integrable on `[-π, π]⁴`. The
  accessor `CriticalFieldDefined.isFreeState` gives the case `λ = criticalMass g` (`criticalLaw g` is the law of the critical
  field). Producers: Theorem 9.4 (`CriticalPoint.Stmt`, `GibbsMoments`) and the free-state backgrounds `FreeStateLaw.Stmt`,
  `FreeStateCorrelationsNonnegative.ofLimit.Stmt` (successors of the Part I backgrounds
  `FreeStateExists.Stmt`, `FreeStateCorrelationsNonnegative.Stmt`), before Section 10; or Part I's
  `CriticalObjectsWellDefined g` with the two backgrounds
  (`CriticalObjectsWellDefined.criticalFieldDefined_and_stiffnessDefined`, proved below).
* `StiffnessDefined g`: the limit `stiffness g = lim_{|x|→∞} (4π²|x|²G(x))⁻¹` (a `limUnder`) exists and is positive (the
  fields `stiffness_pos`, `tendsto_stiffness` of `CriticalObjectsWellDefined g`). It is proved in Section 10 (proof of
  Theorem A, line 3244: `FlowStiffnessEq.Stmt`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Phi44

/-- The domain condition for the flow of the torus of depth `M` (side `Q b^M`) at the bare mass `λ` and the coupling `g`: every step
`H_{m+1} = rgStep H_m` (`m < M`) is in the domain of `rgStep` (`StepDomain`, paper line 284), and every `e^{-H_m}` (`m ≤ M`)
has a finite positive normaliser (`HasGibbsDensity`, line 274), so that `flowEnergy` and `levelLaw` are the paper's `H_m` and
law of `φ_m`. -/
def FlowInDomain (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) : Prop :=
  (∀ m ≤ M, HasGibbsDensity (flowEnergy b Q M mass g m)) ∧
    ∀ m : ℕ, m + 1 ≤ M → StepDomain b (levelSide Q b M (m + 1)) (stepEnergy b Q M mass g m)

/-- The background `FlowDomain.Stmt` gives `FlowInDomain` at every bare mass and every `g > 0`. -/
theorem flowInDomain_of_flowDomain (h : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) :
    FlowInDomain b Q M mass g :=
  ⟨(h b Q M mass g hg).2.2.1, (h b Q M mass g hg).2.2.2⟩

/-- The domain condition for the critical field at the coupling `g` (Part I, lines 113–115, 122, 148; lines 2703, 2748; Theorem 9.4).
`criticalMass g` is the `sInf` of the masses where the literal `susceptibility g λ` is finite, and `susceptibility g λ` reads
the correlations of `freeState g λ` (a `limUnder`) at every mass `λ`; so the predicate certifies, at every `λ`: the box Gibbs
measures are probability measures (line 2703), they converge weakly to some finite measure (line 2748, so `freeState g λ`
is their limit), they converge to `freeState g λ` locally with all moments (`IsFreeState`), and the correlations of
`freeState g λ` are nonnegative (line 2748, so `ENNReal.ofReal` clips nothing). Further `χ(λ) < ∞ ↔ λ > λ_c` (line 122),
and `1/ω` is integrable on `[-π, π]⁴` (so `latticeGreen` is `G₀`). At `λ = criticalMass g` (accessor
`CriticalFieldDefined.isFreeState`), `criticalLaw g` is the law of the critical field, and every polynomial of finitely many
spins, `φ(0)φ(x)` in `twoPoint g x` among them, is integrable under it. -/
structure CriticalFieldDefined (g : ℝ) : Prop where
  boxGibbs_isProbability : ∀ (lam : ℝ) (n : ℕ), IsProbabilityMeasure (boxGibbs g lam n)
  freeState_tendsto : ∀ lam : ℝ, ∃ ν : FiniteMeasure Field, Tendsto (boxGibbsFinite g lam) atTop (𝓝 ν)
  isFreeState_atMass : ∀ lam : ℝ, IsFreeState g lam (freeState g lam)
  freeState_correlations_nonnegative : ∀ (lam : ℝ) (x : Site), 0 ≤ ∫ φ, φ 0 * φ x ∂freeState g lam
  susceptibility_lt_top_iff : ∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam
  integrableOn_inv_latticeSymbol : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone

/-- The critical law is the free state at the critical mass: the box Gibbs measures at `criticalMass g` converge to
`criticalLaw g` locally with all moments. -/
theorem CriticalFieldDefined.isFreeState {g : ℝ} (h : CriticalFieldDefined g) :
    IsFreeState g (criticalMass g) (criticalLaw g) :=
  h.isFreeState_atMass _

/-- The domain condition for the stiffness `ν_∞ = stiffness g` (Theorem A, line 124): the limit of `(4π²|x|²G(x))⁻¹` as `|x| → ∞`
exists, and it is positive. -/
def StiffnessDefined (g : ℝ) : Prop :=
  0 < stiffness g ∧
    Tendsto (fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹) cofinite (𝓝 (stiffness g))

/-- Part I's `CriticalObjectsWellDefined g` (`g > 0`), with the backgrounds `FreeStateLaw.Stmt` (box probabilities and weak
convergence of the box Gibbs measures) and `FreeStateCorrelationsNonnegative.ofLimit.Stmt`, gives both predicates. -/
theorem CriticalObjectsWellDefined.criticalFieldDefined_and_stiffnessDefined {g : ℝ}
    (h : CriticalObjectsWellDefined g) (hg : 0 < g)
    (hExists : FreeStateLaw.Stmt) (hNonneg : FreeStateCorrelationsNonnegative.ofLimit.Stmt) :
    CriticalFieldDefined g ∧ StiffnessDefined g :=
  ⟨⟨fun lam => (hExists g hg lam).1,
    fun lam => (hExists g hg lam).2.1,
    h.isFreeState,
    fun lam => hNonneg g hg lam (freeState g lam)
      (hExists g hg lam).1 (h.isFreeState lam),
    h.susceptibility_lt_top_iff,
    h.integrableOn_inv_latticeSymbol⟩,
    h.stiffness_pos, h.tendsto_stiffness⟩

end Phi44
