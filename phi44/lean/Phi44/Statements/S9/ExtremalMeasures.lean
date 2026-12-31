module

public import Phi44.Defs.S9.FiniteVolume
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 9.2 (`l.extremal`, paper line 2755): extremal measures
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44

/-- **Lemma 9.2** (`l.extremal`, paper `phi44.tex` lines 2755–2762, proof 2692–2722, *Extremal measures*).

Paper: "Let `λ ∈ ℝ`. At zero field there are a largest and a smallest tempered Gibbs measure `γ⁺` and `γ⁻` for the stochastic
order. They are translation invariant, and `γ^±[φ(0)] = ∂_h^± p(λ, 0)` (e.slope). If `∂_h^+ p(λ, 0) = 0`, then the tempered
Gibbs measure at `(λ, 0)` is unique." Line 2627: `g > 0` is arbitrary.

Differences of form, with reasons.
* Ruling D7: `γ^±` are not Lean objects. "There are a largest and a smallest" is `∃!` of `IsLargestTemperedGibbs` (Part I)
  and `IsSmallestTemperedGibbs` (a largest element is unique once the stochastic order is antisymmetric on probability
  measures, Step 3, line 2781); the other claims hold for every `γ` with the property. The first clause contains the
  background `Phi44.PlusStateExistsUnique.Stmt` of Part I.
* (e.slope) is `HasDerivWithinAt (p(λ, ·)) (γ^±[φ(0)]) (Ici 0 / Iic 0) 0`: the one-sided derivatives exist and equal the
  means. The paper knows that they exist since `p(λ, ·)` is convex (line 2754); here their existence is asserted, so no junk
  value of a derivative enters. `φ(0)` is integrable under `γ^±` (stated; the proof has Gaussian moments, Step 1).
* `p` is `Phi44.pressure`, the literal limit of the torus pressures (line 2752). The convergence of the torus
  pressures to `p(λ, h)`, at this `λ` and every `h`, is asserted (lines 2750–2752; `Phi44.PressureLimit.Stmt`).
* "the tempered Gibbs measure is unique": `∃!`. -/
def ExtremalMeasures.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ,
    -- D8: `p(λ, ·)` is the limit of the torus pressures
    (∀ h : ℝ, Tendsto (fun N : ℕ => torusPressure (N + 1) lam g h) atTop (𝓝 (pressure g lam h))) ∧
    -- `γ⁺` and `γ⁻` exist and are unique
    (∃! γ : Measure Field, IsLargestTemperedGibbs g lam γ) ∧
    (∃! γ : Measure Field, IsSmallestTemperedGibbs g lam γ) ∧
    -- translation invariance and (e.slope)
    (∀ γ : Measure Field, IsLargestTemperedGibbs g lam γ →
      IsTranslationInvariant γ ∧ Integrable (fun φ : Field => φ 0) γ ∧
        HasDerivWithinAt (fun h => pressure g lam h) (∫ φ, φ 0 ∂γ) (Set.Ici 0) 0) ∧
    (∀ γ : Measure Field, IsSmallestTemperedGibbs g lam γ →
      IsTranslationInvariant γ ∧ Integrable (fun φ : Field => φ 0) γ ∧
        HasDerivWithinAt (fun h => pressure g lam h) (∫ φ, φ 0 ∂γ) (Set.Iic 0) 0) ∧
    -- uniqueness if `∂_h^+ p(λ, 0) = 0`
    (HasDerivWithinAt (fun h => pressure g lam h) 0 (Set.Ici 0) 0 →
      ∃! γ : Measure Field, IsTemperedGibbs g lam 0 γ)

end Phi44
