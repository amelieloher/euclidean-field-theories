module

public import Phi44.Defs.P1.Gibbs
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Order.Real

/-!
# The critical mass, the critical field and the stiffness

Paper `paper/phi44.tex`, Theorem A (`t.two`, line 122), line 148 (the critical field), 2812 (the paper's definition of `λ_c`
in the proof of Theorem 9.4), 2849 (the paper's definition of `ν_∞` in Proposition 9.5). These are the shared objects of
Theorems A–E and Sections 9–14 (one Lean object each, rule 3). All three are literal formulas (ruling 2(a)); none of them
carries a proof argument (ruling 4).

* `criticalMass g = λ_c(g) := inf {λ : χ(λ) < ∞}`. Theorem A (`Phi44.CriticalTwoPoint.Stmt`) asserts `χ(λ) < ∞ ↔ λ > λ_c(g)` for
  this number, which determines it (`criticalMass_eq_of_iff`). The paper defines `λ_c` in the proof of Theorem 9.4 (`t.crit`,
  line 2884) as `sup {λ : ∂_h⁺p(λ,0) > 0}`; by Theorem 9.4 (iii) the two numbers agree. Junk value of `sInf` where the set is
  empty or not bounded below; every statement that reads `criticalMass g` asserts the characterisation.
* `criticalLaw g = μ`: the law of the critical field, the free state at `λ_c` (line 148: "`φ` is the critical field, that is,
  `λ = λ_c`"). By Theorem A it is the unique tempered Gibbs measure at `λ_c`; by Theorem 9.4 (iv) it is the free state.
* `twoPoint g x = E[φ(0)φ(x)]` under `μ`.
* `stiffness g = ν_∞(g) := lim_{|x|→∞} (4π²|x|²E[φ(0)φ(x)])⁻¹`, the limit along the cofinite filter of `ℤ⁴`. By (e.two) of
  Theorem A the limit exists and is the number `ν_∞` of Theorem A (`stiffness_eq_of_tendsto`). The paper defines `ν_∞` as the
  limit of the stiffnesses `ν_m` of the critical flow (Proposition 9.5, line 2921); that these agree is
  `Phi44.FlowStiffnessEq.Stmt` (Section 10, proof of Theorem A, lines 3239–3248). Junk value of `limUnder` if the limit does not
  exist; every statement that reads `stiffness g` asserts the convergence.
* `CriticalObjectsWellDefined g`: the conditions under which these literal formulas are the paper's objects at
  `g` — the box specifications are probability measures, the free state exists at every mass with convergence of all
  moments, the susceptibility is finite exactly above `criticalMass g` (so the `sInf` is that of a set `(λ_c, ∞)`), the
  stiffness is a positive limit, and `1/ω` is integrable (so `G₀ = latticeGreen` is not a junk integral). Every Part I statement
  asserts it for the `g` it concerns; Theorem A proves it.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- The critical mass `λ_c(g) = inf {λ : χ(λ) < ∞}` (Theorem A, line 122). -/
def criticalMass (g : ℝ) : ℝ := sInf {lam : ℝ | susceptibility g lam < ⊤}

/-- The law `μ` of the critical field (line 148): the free state at the critical mass. -/
def criticalLaw (g : ℝ) : Measure Field := freeState g (criticalMass g)

/-- The two-point function `E[φ(0)φ(x)]` of the critical field (e.two, line 124). -/
def twoPoint (g : ℝ) (x : Site) : ℝ := ∫ φ, φ 0 * φ x ∂criticalLaw g

/-- The stiffness `ν_∞(g)` (Theorem A, line 124): the limit of `(4π²|x|² E[φ(0)φ(x)])⁻¹` as `|x| → ∞`. -/
def stiffness (g : ℝ) : ℝ :=
  limUnder cofinite fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹

/-- Well-definedness of the critical objects at the coupling `g`: the conditions that make the literal formulas `specification`,
`freeState`, `susceptibility`, `criticalMass`, `criticalLaw`, `stiffness` and `latticeGreen` the paper's objects. Asserted by
every statement of Part I for the `g` it concerns (Theorem A proves it for `g` small). -/
structure CriticalObjectsWellDefined (g : ℝ) : Prop where
  /-- The Gibbs measures in finite sets are probability measures (finite positive normaliser, line 2703). -/
  specification_isProbability : ∀ (lam h : ℝ) (U : Finset Site) (η : Field),
    IsProbabilityMeasure (specification g lam h U η)
  /-- The free state exists at every mass: the box Gibbs measures converge to `freeState g λ`, locally with all moments. -/
  isFreeState : ∀ lam : ℝ, IsFreeState g lam (freeState g lam)
  /-- `χ(λ) < ∞ ↔ λ > λ_c` (so `criticalMass g` is the infimum of the nonempty, bounded below set `(λ_c, ∞)`). -/
  susceptibility_lt_top_iff : ∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam
  /-- `ν_∞ > 0`. -/
  stiffness_pos : 0 < stiffness g
  /-- The limit defining `ν_∞` exists. -/
  tendsto_stiffness : Tendsto (fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹) cofinite
    (𝓝 (stiffness g))
  /-- `1/ω` is integrable on `[-π, π]⁴`, so the integral defining `G₀` is not a junk value. -/
  integrableOn_inv_latticeSymbol : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone

/-- If `χ(λ) < ∞ ↔ λ > a` for all `λ` (Theorem A), then `λ_c = a`. -/
theorem criticalMass_eq_of_iff {g a : ℝ} (h : ∀ lam, susceptibility g lam < ⊤ ↔ a < lam) :
    criticalMass g = a := by
  have hset : {lam : ℝ | susceptibility g lam < ⊤} = Set.Ioi a := Set.ext h
  rw [criticalMass, hset, csInf_Ioi]

/-- If `(4π²|x|²E[φ(0)φ(x)])⁻¹ → a` as `|x| → ∞` (which follows from e.two), then `ν_∞ = a`. -/
theorem stiffness_eq_of_tendsto {g a : ℝ}
    (h : Tendsto (fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹) cofinite (𝓝 a)) :
    stiffness g = a :=
  h.limUnder_eq

/-- Under `CriticalObjectsWellDefined`, the critical law is a probability measure. -/
theorem CriticalObjectsWellDefined.isProbabilityMeasure_criticalLaw {g : ℝ} (h : CriticalObjectsWellDefined g) :
    IsProbabilityMeasure (criticalLaw g) :=
  (h.isFreeState _).1

end Phi44
