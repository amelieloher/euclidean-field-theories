module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.ContinuousMap.Compact
public import SigmaModel.Defs.Spins

/-!
# b.path-limit

Continuous versions of processes with bounded increment moments, and the modulus of continuity
with a rate, for the path laws of Theorem G (L515–L523, L8266, L8295–L8299).
Two further statements on weak limits of path laws were withdrawn: the rates are part of
Theorem G, and the convergence follows from them (L8309).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg

/-- A continuous version on the same probability space, as needed for the
individual Gaussian tests in u.s1719.limit-path (L8266, L8297).
The constant is the common increment moment constant. The moment bound and
pointwise a.e. measurability are supplied by the white-noise evaluations and
the profile variance bound. Use dyadic interpolation and a limiting measurable
map into the continuous-map space. `H` may be a Hilbert space. -/
def PathModification.Stmt : Prop :=
  ∀ {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ), 0 ≤ T →
    let I := Set.Icc (0 : ℝ) T
    ∀ (X : I → Ω → H) (p q : ℝ) (C : ℝ≥0), 0 < p → 1 < q →
      (∀ t, AEMeasurable (X t) P) →
      (∀ s t : I, (∫⁻ o, ‖X t o - X s o‖ₑ ^ p ∂P) ≤ C * edist s t ^ q) →
      ∃ Y : Ω → C(I, H), AEMeasurable Y P ∧ ∀ t, (fun o => Y o t) =ᵐ[P] X t

/-- Modulus of continuity of a continuous path, with a rate in the number `N` of intervals
(L8274-L8278 with p = 32, q = 8; L8285-L8288 with q = p/4). `A` depends on the exponents only.
The bound serves the values between grid times and the linear interpolant alike. -/
def PathModulus.Stmt : Prop :=
  ∀ p q : ℝ, 0 < p → 1 < q → ∃ A : ℝ≥0,
    ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [SecondCountableTopology H]
      [MeasurableSpace H] [BorelSpace H] (P : Measure Ω) (T : ℝ), 0 ≤ T →
      let I := Set.Icc (0 : ℝ) T
      ∀ (Y : Ω → C(I, H)) (C : ℝ≥0), (∀ t, AEMeasurable (fun o => Y o t) P) →
        (∀ s t : I, (∫⁻ o, ‖Y o t - Y o s‖ₑ ^ p ∂P) ≤ C * edist s t ^ q) →
        ∀ N : ℕ, 0 < N →
          (∫⁻ o, (⨆ (s : I) (t : I) (_ : dist s t ≤ T / N), ‖Y o t - Y o s‖ₑ) ^ p ∂P) ≤
            A * C * ENNReal.ofReal (T ^ q * (N : ℝ) ^ (1 - q))

end SigmaModel.Bg
