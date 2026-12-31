module

public import Phi44.Defs.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# White noise on `[0,∞) × ℤ⁴` and on `[0,∞) × ℝ⁴` (paper, lines 201 and 206)

A white noise of intensity `ν` on a measure space `(T, ν)` is the isonormal Gaussian process on `L²(ν)`: a random linear map
`h ↦ ξ(h)` with `ξ(h)` centred Gaussian of variance `‖h‖²_{L²(ν)}` (Nualart, *The Malliavin calculus*, Definition 1.1.1).
It is encoded on functions `h : T → ℝ` rather than classes: the clauses only concern `h ∈ L²(ν)`, and two functions equal
`ν`-a.e. have a.s. equal images (their difference has variance `0`), so nothing depends on the representative. Joint
Gaussianity with covariance `⟨h, k⟩` follows from linearity and the one-dimensional laws (polarisation).

* White noise on `[0,∞) × ℤ⁴` (line 201): intensity `Leb|_{[0,∞)} ⊗ counting`; `ξ(1_{[0,t]×{x}}) = B_x(t)` are independent
  standard Brownian motions, and `∂_tφ = … + √2ξ` means `φ(t,x) = φ(0,x) + ∫₀ᵗ(…) + √2 B_x(t)`.
* White noise on `[0,∞) × ℝ⁴` (line 206): intensity `Leb|_{[0,∞)} ⊗ Leb`.
* `noiseLpCoordinates ν ξ ω`: the values of `ξ` on `L²(ν)` only (`NoiseTest ν`). Independence of the noise from the initial field
  is independence from these coordinates: the values of `ξ` at functions outside `L²(ν)` carry no meaning and are not
  constrained (requiring independence of the whole map `h ↦ ξ(h)` excluded some solutions of the paper).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace Phi44

/-- `ξ` is a white noise of intensity `ν` under `P`: for `h ∈ L²(ν)`, `ξ(h)` is centred Gaussian with variance `∫ h² dν`, and
`ξ` is a.s. linear on `L²(ν)`. -/
structure IsWhiteNoise {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] (ν : Measure T)
    (ξ : (T → ℝ) → Ω → ℝ) (P : Measure Ω) : Prop where
  hasLaw : ∀ h : T → ℝ, MemLp h 2 ν → HasLaw (ξ h) (gaussianReal 0 (∫ t, h t ^ 2 ∂ν).toNNReal) P
  linear : ∀ (a : ℝ) (h k : T → ℝ), MemLp h 2 ν → MemLp k 2 ν →
    ξ (a • h + k) =ᵐ[P] fun ω => a * ξ h ω + ξ k ω

/-- The test functions of a white noise of intensity `ν`: the functions in `L²(ν)`. -/
abbrev NoiseTest {T : Type*} [MeasurableSpace T] (ν : Measure T) := {h : T → ℝ // MemLp h 2 ν}

/-- The values of `ξ` on `L²(ν)`, as one random element of `NoiseTest ν → ℝ` (product σ-algebra). -/
def noiseLpCoordinates {T Ω : Type*} [MeasurableSpace T] (ν : Measure T) (ξ : (T → ℝ) → Ω → ℝ) (ω : Ω) :
    NoiseTest ν → ℝ :=
  fun h => ξ h.1 ω

/-- The intensity `Leb|_{[0,∞)} ⊗ counting` of white noise on `[0,∞) × ℤ⁴` (line 201). -/
def latticeNoiseIntensity : Measure (ℝ × Site) :=
  (volume.restrict (Set.Ici (0 : ℝ))).prod Measure.count

/-- The continuum space `ℝ⁴` (Euclidean). -/
abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- The intensity `Leb|_{[0,∞)} ⊗ Leb` of white noise on `[0,∞) × ℝ⁴` (line 206). -/
def continuumNoiseIntensity : Measure (ℝ × Space) :=
  (volume.restrict (Set.Ici (0 : ℝ))).prod volume

/-- `1_{[0,t] × {x}}`, so that `ξ(1_{[0,t]×{x}})` is the Brownian motion `B_x(t) = ∫₀ᵗ ξ(s,x) ds`. -/
def timeSiteIndicator (t : ℝ) (x : Site) : ℝ × Site → ℝ :=
  (Set.Icc 0 t ×ˢ {x}).indicator 1

end Phi44
