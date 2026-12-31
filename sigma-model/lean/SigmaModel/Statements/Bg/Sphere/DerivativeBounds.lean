module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# b.rot-deriv-bounds

l.loc.prefix/ii needs normalized expectations and selector branch composition
(L2740–2760). l.spin.action fixes the derivative exponent before the accuracy
(L3254–3260). e.lift.flat, u.s1011.gauss-bounds, p.lift.one/construct and
u.s1011.pin-source use chart changes, fixed-order derivatives, finite sums,
freezing and polynomial bounds (L3883–3900, L3950–3979, L4003–4020, L4400–4434).
Sources for the ambient rules are the moderate-growth lemmas and
Mathlib's `norm_iteratedFDerivWithin_comp_le` and bilinear jet bounds.
For unbounded Gaussian integrands with an integrable majorant use the existing
`ParametricIntegralJet.Stmt` in Bg/Gauss/ParamSmooth.lean.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Bg

section Ambient

variable {T O : Type*} {V W Y Z : T → Type*}
  [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
  [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
  [∀ t, NormedAddCommGroup (Y t)] [∀ t, NormedSpace ℝ (Y t)]
  [∀ t, NormedAddCommGroup (Z t)] [∀ t, NormedSpace ℝ (Z t)]

/-- At order (r) the exponent is uniform over all accuracy choices (o) and
parameters (t). The prefactor can depend on (o,r) but is uniform in (t). Order zero is included and the norm of
the derivatives sums over the sites, so the class applies to one derivative of an action with all but finitely many
sites frozen, not to the action itself. -/
def ModerateAmbient (b : T → ℝ) (U : ∀ t, Set (V t)) (F : O → ∀ t, V t → W t) : Prop :=
  (∀ o t, ContDiffOn ℝ ∞ (F o t) (U t)) ∧
    ∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ‖iteratedFDerivWithin ℝ r (F o t) (U t) v‖ ≤ C * b t ^ e

/-- The product rule includes scalar multiplication, tensor contractions and
composition of linear maps. The caller supplies the uniform operator norm bound.
The open chart domains and (bge1) occur at L3881–3892 and L4016. -/
def ModerateBilinear.Stmt : Prop :=
  ∀ {T O : Type*} {V W Y Z : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    [∀ t, NormedAddCommGroup (Y t)] [∀ t, NormedSpace ℝ (Y t)]
    [∀ t, NormedAddCommGroup (Z t)] [∀ t, NormedSpace ℝ (Z t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)), (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (F : O → ∀ t, V t → W t) (G : O → ∀ t, V t → Y t)
      (B : ∀ t, W t →L[ℝ] Y t →L[ℝ] Z t),
      ModerateAmbient b U F → ModerateAmbient b U G → (∀ t, ‖B t‖ ≤ 1) →
      ModerateAmbient b U (fun o t v => B t (F o t v) (G o t v))

/-- Composition, including freezing coordinates by affine maps of norm at most
one. L4016–4018 and L4407–4416 keep the free chart coordinates in their open domains. -/
def ModerateComposition.Stmt : Prop :=
  ∀ {T O : Type*} {V W Y : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    [∀ t, NormedAddCommGroup (Y t)] [∀ t, NormedSpace ℝ (Y t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)) (U' : ∀ t, Set (W t)),
    (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) → (∀ t, IsOpen (U' t)) →
    ∀ (F : O → ∀ t, V t → W t) (G : O → ∀ t, W t → Y t),
      ModerateAmbient b U F → ModerateAmbient b U' G →
      (∀ o t, Set.MapsTo (F o t) (U t) (U' t)) →
      ModerateAmbient b U (fun o t v => G o t (F o t v))

/-- Summation with a power bound on the number of summands. The exponent (k)
is fixed over all accuracies. The cardinality prefactor may depend on accuracy.
At L4016–4020 the range bound gives the count; fixed powers of log b can replace
that count with a common power of b. -/
def ModerateSum.Stmt : Prop :=
  ∀ {T O : Type*} {V W : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)) (A : T → Type*) (k : ℕ),
    (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (s : O → ∀ t, Finset (A t)) (F : O → (p : Σ t, A t) → V p.1 → W p.1),
      (∀ o, ∃ K : ℝ, ∀ t, ((s o t).card : ℝ) ≤ K * b t ^ k) →
      ModerateAmbient (fun p : Σ t, A t => b p.1) (fun p => U p.1) F →
      ModerateAmbient b U (fun o t v => ∑ a ∈ s o t, F o ⟨t, a⟩ v)

/-- Scalar inverse and exponential. Their values must have a polynomial bound
of order zero. L2754–2760 uses branch or score bounds before normalization;
L3892 and L4016 use denominators separated from zero on the chart.
The exponent (k) for the value is uniform in accuracy. -/
def ModerateScalar.Stmt : Prop :=
  ∀ {T O : Type*} {V : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)), (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (F : O → ∀ t, V t → ℝ) (k : ℕ), ModerateAmbient b U F →
      ((∀ o t v, v ∈ U t → F o t v ≠ 0) →
        (∀ o, ∃ C : ℝ, ∀ t, ∀ v ∈ U t, |(F o t v)⁻¹| ≤ C * b t ^ k) →
        ModerateAmbient b U (fun o t v => (F o t v)⁻¹)) ∧
      ((∀ o, ∃ C : ℝ, ∀ t, ∀ v ∈ U t, Real.exp (F o t v) ≤ C * b t ^ k) →
        ModerateAmbient b U (fun o t v => Real.exp (F o t v)))

/-- Inverse in a real Banach algebra, using the norm bound on the inverse itself.
For matrix families in moving frames, restrict to the domain on which the
inverse is defined and the spectral lower bound gives its polynomial bound.
The exponent (k) is uniform in accuracy. -/
def ModerateRingInverse.Stmt : Prop :=
  ∀ {T O : Type*} {V R : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedRing (R t)] [∀ t, NormedAlgebra ℝ (R t)] [∀ t, CompleteSpace (R t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)), (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (F : O → ∀ t, V t → R t) (k : ℕ), ModerateAmbient b U F →
      (∀ o t v, v ∈ U t → IsUnit (F o t v)) →
      (∀ o, ∃ C : ℝ, ∀ t, ∀ v ∈ U t, ‖Ring.inverse (F o t v)‖ ≤ C * b t ^ k) →
      ModerateAmbient b U (fun o t v => Ring.inverse (F o t v))

/-- Integration of a normalized density with polynomially bounded score and test jets.
The density's own values can exceed all powers of (b). At L2754–2760 the
positive observation mixture gives the density and the score. The density is
integrable at each parameter, and the score and test are strongly measurable
sections. Local domination follows by integrating the bound on the score.
Use `s89/Moderate.lean:ModerateIn.expect` with sectional measurability and the
finite-dimensional measurability rule in Bg/Gauss/ParamSmooth.lean. -/
def ModerateExpectation.Stmt : Prop :=
  ∀ {T O : Type*} {V W : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    [∀ t, FiniteDimensional ℝ (V t)] [∀ t, CompleteSpace (W t)]
    (Ω : T → Type*) [∀ t, MeasurableSpace (Ω t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)) (μ : ∀ t, Measure (Ω t)),
    (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (p : O → ∀ t, V t → Ω t → ℝ)
      (S : O → ∀ t, V t → Ω t → V t →L[ℝ] ℝ)
      (F : O → ∀ t, V t → Ω t → W t),
      (∀ o t v, v ∈ U t → (∀ z, 0 ≤ p o t v z) ∧ Integrable (p o t v) (μ t) ∧
        (∫ z, p o t v z ∂μ t) = 1 ∧
        (∀ z, HasFDerivAt (fun y => p o t y z) (p o t v z • S o t v z) v) ∧
        StronglyMeasurable (F o t v) ∧ StronglyMeasurable (S o t v)) →
      ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
        (fun o a v => F o a.1 v a.2) →
      ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
        (fun o a v => S o a.1 v a.2) →
      ModerateAmbient b U (fun o t v => ∫ z, p o t v z • F o t v z ∂μ t)

end Ambient

section Rotations

variable {T O : Type*} {W V : T → Type*}
  [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
  [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]

/-- Pointwise rotation bounds on a varying finite product with the same order
of exponents as `ModerateAmbient`. The finite site type can vary with the
parameter. Only words of unit-sized skew generators are tested. -/
def ModerateRot (n : ℕ) (ι : T → Type*) [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (b : T → ℝ)
    (D : ∀ t, Set (Config (ι t) n))
    (F : O → ∀ t, (ι t → Amb n) → W t) : Prop :=
  (∀ o t, ContDiff ℝ ∞ (F o t)) ∧
  ∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ q ∈ D t,
    ∀ (w : List (ι t × (Amb n →L[ℝ] Amb n))), w.length = r →
    (∀ a ∈ w, SpinSkew a.2 ∧ ‖a.2‖ ≤ 1) →
    ‖rotWord w (F o t) (ambientConfig q)‖ ≤ C * b t ^ e

/-- Ambient derivatives bound rotation words in the sup-norm configuration
space, with no volume loss. The extensions at L4018–4020 supply smoothness
and the open chart contains the readout set. -/
def RotDerivBounds.Stmt : Prop :=
  ∀ {T O : Type*} {W : T → Type*}
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    (n : ℕ) (ι : T → Type*) [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (b : T → ℝ)
    (U : ∀ t, Set (ι t → Amb n)) (D : ∀ t, Set (Config (ι t) n)),
    (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    (∀ t, Set.MapsTo ambientConfig (D t) (U t)) →
    ∀ (F : O → ∀ t, (ι t → Amb n) → W t),
      (∀ o t, ContDiff ℝ ∞ (F o t)) → ModerateAmbient b U F → ModerateRot n ι b D F

/-- A chart taking values in the spin product converts controlled rotation words to
ambient parameter derivatives. The site count exponent (k) is independent of
accuracy. At L4016–4020 and L4407–4416 the polylogarithmic support and chart
derivatives supply the count and the chart bounds. Unused sites may be fixed
components of the chart. -/
def ModerateSpinChart.Stmt : Prop :=
  ∀ {T O : Type*} {V W : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    (n k : ℕ) (ι : T → Type*) [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (b : T → ℝ)
    (U : ∀ t, Set (V t)) (D : ∀ t, Set (Config (ι t) n)),
    (∀ t, IsOpen (U t)) → (∀ t, 1 ≤ b t) →
    (∃ K : ℝ, ∀ t, (Fintype.card (ι t) : ℝ) ≤ K * b t ^ k) →
    ∀ (F : O → ∀ t, (ι t → Amb n) → W t)
      (Q : O → ∀ t, V t → ι t → Amb n),
      ModerateRot n ι b D F → ModerateAmbient b U Q →
      (∀ o t, ∀ v ∈ U t, ∃ q ∈ D t, Q o t v = ambientConfig q) →
      ModerateAmbient b U (fun o t v => F o t (Q o t v))

end Rotations

end SigmaModel.Bg
