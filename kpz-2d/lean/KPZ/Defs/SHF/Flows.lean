module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Random flows of measures and their convergence in law

Source: `paper-shf/sections/02-setting.tex:65-75` (SHF(θ) as a process of locally finite measures
on `ℝ² × ℝ²`), `04-stationary.tex:29` ("vaguely in probability" means for every test function),
and the limit-point route.

* `Flow Ω` is a family `Z s t ω` of measures on pairs of points `(x, y)`; only `s < t` is used.
* `pairing Z s t f ω = Z_{s,t}(f) = ∫ f dZ_{s,t}` for a compactly supported continuous test `f`.
* `IsRandomFlow Z`: every `Z s t` is measurable for the Giry σ-algebra (the σ-algebra of the
  evaluations `μ ↦ μ B`, which is the Borel σ-algebra of the vague topology on locally finite
  measures, `KPZ.RandomMeasure.eval_eq_vague_borel`), and `Z s t ω` is locally finite for
  `s < t` and every `ω` (a normalisation: an almost surely locally finite random measure has
  such a version with the same finite-dimensional laws).
* `FddTendsto P X P' Y`: the real families `X k j` converge to `Y j` in finite-dimensional
  law: for every finite list of indices `j_1, …, j_n` the vectors converge in law. The index
  type `J` carries the tests and times; joint convergence of several families is convergence of
  the family indexed by the sum type.
* `flowPairings Z` is the family of pairings indexed by `FlowTest`, the triples `(s, t, f)` with
  `s < t`. Convergence in law of random flows, `FlowTendsto`, is `FddTendsto` of the pairings.
* `dilate a Z` reads the flow `Z` in the unit of length `1/a`:
  `(dilate a Z)_{s,t}(f) = a² Z_{s/a², t/a²}(f(a ·))`.

Departure from print, and why it is faithful. The paper's convergence in law is for the vague
topology on locally finite measures, at all times. Convergence of the laws of
`(Z^k_{s_i,t_i}(f_i))_{i ≤ n}` for all finite lists is equivalent to vague convergence in law of
the finite-dimensional marginals when the sequence is tight
(`KPZ.RandomMeasure.tendsto_probabilityMeasure_iff_finite_vagueProductReadoutLaws`, ported
from `Critical2DKPZ`), and the prelimit kernels are tight since `E[Z^k_{s,t}(B)] = ∫_B p_{t-s}`
is bounded on compact sets `B` uniformly in `k`. The joint law of finitely many pairings
determines the law of a random measure (`probabilityMeasure_eq_of_finite_vagueProductReadoutLaws`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace KPZ.SHF

/-- A random flow on the sample space `Ω`: a measure `Z s t ω` on pairs of points `(x, y)` for
times `s < t` (the values at `s ≥ t` are not used). -/
abbrev Flow (Ω : Type*) := ℝ → ℝ → Ω → Measure (Plane × Plane)

/-- The pairing `Z_{s,t}(f) = ∫ f dZ_{s,t}` of a flow with a compactly supported continuous
test function on `ℝ² × ℝ²`. -/
def pairing {Ω : Type*} (Z : Flow Ω) (s t : ℝ) (f : C_c(Plane × Plane, ℝ)) (ω : Ω) : ℝ :=
  ∫ z, f z ∂(Z s t ω)

/-- A random flow: measurable for the Giry σ-algebra, and locally finite at ordered times. -/
structure IsRandomFlow {Ω : Type*} [MeasurableSpace Ω] (Z : Flow Ω) : Prop where
  /-- Each `Z s t` is a random measure. -/
  measurable : ∀ s t, Measurable (Z s t)
  /-- `Z s t ω` is locally finite for `s < t`. -/
  locallyFinite : ∀ s t, s < t → ∀ ω, IsLocallyFiniteMeasure (Z s t ω)

/-- The tests of a flow: ordered times `s < t` and a compactly supported continuous function on
`ℝ² × ℝ²`. -/
def FlowTest : Type := {q : ℝ × ℝ × C_c(Plane × Plane, ℝ) // q.1 < q.2.1}

/-- All pairings of a flow, indexed by `FlowTest`. -/
def flowPairings {Ω : Type*} (Z : Flow Ω) (q : FlowTest) (ω : Ω) : ℝ :=
  pairing Z q.1.1 q.1.2.1 q.1.2.2 ω

/-- Convergence in finite-dimensional law of real families indexed by `J`, along `atTop`. -/
def FddTendsto {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)] (X : ∀ k, J → Ω k → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Y : J → Ω' → ℝ) : Prop :=
  ∀ (n : ℕ) (j : Fin n → J),
    TendstoInDistribution (fun k ω i => X k (j i) ω) atTop (fun ω i => Y (j i) ω) P P'

/-- Convergence in law of random flows: of all finite families of pairings. -/
def FlowTendsto {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)] (Z : ∀ k, Flow (Ω k))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z' : Flow Ω') : Prop :=
  FddTendsto P (fun k => flowPairings (Z k)) P' (flowPairings Z')

/-- The flow `Z` read in the unit of length `1/a`:
`(dilate a Z)_{s,t} = a² · (image of Z_{s/a², t/a²} under (x, y) ↦ (a x, a y))`, so that
`(dilate a Z)_{s,t}(f) = a² Z_{s/a², t/a²}(f(a ·))`. If `Z` is the flow of the equation with
the parameters `(ε, v)`, then `dilate a Z` has the law of the flow with `(a ε, v)`
(Lemma 2.1 with `R = 1/a`). -/
def dilate {Ω : Type*} (a : ℝ) (Z : Flow Ω) : Flow Ω := fun s t ω =>
  ENNReal.ofReal (a ^ 2) •
    (Z (s / a ^ 2) (t / a ^ 2) ω).map (fun z : Plane × Plane => (a • z.1, a • z.2))

/-- The flow translated in time and space: `(Z_{s+τ, t+τ})` read at `(x + e, y + e)`. -/
def translate {Ω : Type*} (τ : ℝ) (e : Plane) (Z : Flow Ω) : Flow Ω := fun s t ω =>
  (Z (s + τ) (t + τ) ω).map (fun z : Plane × Plane => (z.1 - e, z.2 - e))

/-- The flow reversed in time: `Z^←_{s,t}(dx, dy) = Z_{-t,-s}(dy, dx)`. -/
def reverse {Ω : Type*} (Z : Flow Ω) : Flow Ω := fun s t ω =>
  (Z (-t) (-s) ω).map Prod.swap

/-- The image of a flow under a linear isometry `A` of the plane: `(x, y) ↦ (A x, A y)`. -/
def rotate {Ω : Type*} (A : Plane ≃ₗᵢ[ℝ] Plane) (Z : Flow Ω) : Flow Ω := fun s t ω =>
  (Z s t ω).map (fun z : Plane × Plane => (A z.1, A z.2))

end KPZ.SHF
