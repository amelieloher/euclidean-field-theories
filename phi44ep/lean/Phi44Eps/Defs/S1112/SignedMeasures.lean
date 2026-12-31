module

public import Phi44Eps.Defs.Core.Running
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Signed measures on `ℝ³` and on configurations

Paper `paper/phi44eps.tex`, lines 4284–4294 (variation, total mass, Fourier transform, trace). The measures of Section 12 are finite signed measures. They are Mathlib's
`SignedMeasure`, with Mathlib's variation `μ.variation` (the paper's `|μ|`, a measure) and integral `∫ᵛ x, f x ∂•μ`. The paper's `‖μ‖` is `μ.variation Set.univ`, in `ℝ≥0∞`.

* `signedDiff μ ν = μ - ν` for two finite positive measures.
* `signedConv μ ν = μ * ν`, the image of the product measure under the sum, on any additive monoid (`ℝ³`, or configurations of points).
* `convPow μ j = μ^{*j}` for a positive measure.
* Configurations of `m` points modulo translations are represented as in `Core/Running.lean`, by their representative with the first point at the origin.
* `configTrace k μ`: the measure `tr μ` of e.ampl.tr (line 4290), with the function `k` in the place of `Q_r`; `signedConfigTrace` is the same for a signed measure.
* `configFourier μ q = ∫ cos(∑ qᵢ·zᵢ) dμ(z)`, `measureFourier`, `signedFourier`: the Fourier transforms (line 4286). All measures of Section 12 are even, so the imaginary
  part of the paper's integral is zero; the statements that read them assert this (`IsEvenMeasure`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps

section General

variable {X : Type*} [MeasurableSpace X]

/-- The signed measure `μ - ν` for two finite measures. (It is `0` if one of them is infinite; the statements that read it assert finiteness.) -/
def signedDiff (μ ν : Measure X) : SignedMeasure X :=
  open Classical in
  if h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν then
    (haveI := h.1; μ.toSignedMeasure) - (haveI := h.2; ν.toSignedMeasure)
  else 0

/-- The convolution of two signed measures: the image of the product measure under `(x, y) ↦ x + y`. -/
def signedConv {G : Type*} [Add G] [MeasurableSpace G] (μ ν : SignedMeasure G) : SignedMeasure G :=
  (μ.prod ν (ContinuousLinearMap.mul ℝ ℝ)).map fun p => p.1 + p.2

/-- The convolution power `μ^{*j}` of a positive measure, with `μ^{*0} = δ₀`. -/
def convPow {G : Type*} [AddMonoid G] [MeasurableSpace G] (μ : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 0
  | j + 1 => (convPow μ j).conv μ

/-- `μ` is invariant under `x ↦ -x`. -/
def IsEvenMeasure {G : Type*} [Neg G] [MeasurableSpace G] (μ : Measure G) : Prop := μ.map (fun x => -x) = μ

end General

/-! ### Fourier transforms -/

/-- The Fourier transform `∫ cos(q·x) dμ(x)` of an even measure on `ℝ³`. -/
def measureFourier (μ : Measure Space) (q : Space) : ℝ := ∫ x, Real.cos ⟪q, x⟫ ∂μ

/-- The Fourier transform `∫ cos(q·x) dμ(x)` of an even signed measure on `ℝ³`. -/
def signedFourier (μ : SignedMeasure Space) (q : Space) : ℝ := ∫ᵛ x, Real.cos ⟪q, x⟫ ∂•μ

/-- The Fourier transform `∫ cos(∑ᵢ qᵢ·zᵢ) dμ(z)` of an even measure on configurations modulo translations, at frequencies with `∑ᵢ qᵢ = 0` (line 4286). -/
def configFourier {m : ℕ} (μ : Measure (Fin m → Space)) (q : Fin m → Space) : ℝ := ∫ z, Real.cos (∑ i, ⟪q i, z i⟫) ∂μ

/-- The Fourier transform of an even signed measure on configurations modulo translations, at frequencies with `∑ᵢ qᵢ = 0`. -/
def signedConfigFourier {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (q : Fin m → Space) : ℝ := ∫ᵛ z, Real.cos (∑ i, ⟪q i, z i⟫) ∂•μ

/-! ### Operations on configurations -/

/-- The trace of a positive measure on configurations of `m + 2` points (e.ampl.tr, line 4290): the last two points are joined by the function `k` and forgotten,
`∫ f d(tr μ) = ∫ f(z₁,…,z_m) k(z_{m+1} - z_{m+2}) dμ(z)`. -/
def configTrace (k : Space → ℝ) {m : ℕ} (μ : Measure (Fin (m + 2) → Space)) : Measure (Fin m → Space) :=
  (μ.withDensity fun z => ENNReal.ofReal (k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)))).map fun z i => z (Fin.castAdd 2 i)

/-- The trace of a signed measure on configurations, `tr μ = tr μ⁺ - tr μ⁻` with the Jordan decomposition of `μ`. -/
def signedConfigTrace (k : Space → ℝ) {m : ℕ} (μ : SignedMeasure (Fin (m + 2) → Space)) : SignedMeasure (Fin m → Space) :=
  signedDiff (configTrace k μ.toJordanDecomposition.posPart) (configTrace k μ.toJordanDecomposition.negPart)

/-- `m` points, displaced from one centre by independent vectors with the laws `νᵢ`, modulo translations. If all `νᵢ` are equal to `μ` this is `μ^{⊗m}` of e.ampl.differences
(line 4330). -/
def starConfig {m : ℕ} [NeZero m] (ν : Fin m → Measure Space) : Measure (Fin m → Space) := (Measure.pi ν).map pinConfig

/-- Two vertices `w`, `w'` such that `w' - w` has the law `μ`, and `m` points displaced by independent vectors with the law `μ`, the points `i ∈ B` from `w` and the others from `w'`,
modulo translations. It is the continuum form of `pairShape` of Section 7 (line 1861). -/
def pairConfig (μ : Measure Space) {m : ℕ} [NeZero m] (B : Finset (Fin m)) : Measure (Fin m → Space) :=
  ((Measure.pi fun _ : Fin m => μ).prod μ).map fun p => pinConfig fun i => p.1 i + if i ∈ B then 0 else p.2

/-- The measure `μ` on configurations after a displacement of the point `zᵢ` by an independent vector with the law `ν` (lines 4303, 4391). No statement uses it; it is for Step 2 of the proof of Proposition 12.4 (line 4486). -/
def displacePoint {m : ℕ} [NeZero m] (i : Fin m) (ν : Measure Space) (μ : Measure (Fin m → Space)) : Measure (Fin m → Space) :=
  (μ.prod ν).map fun p => pinConfig (p.1 + Pi.single i p.2)

/-- The signed measure `μ` on configurations after independent displacements of all points by vectors with the law `ν`: `ν^{⊗m} * μ` (line 4415). -/
def displaceAll {m : ℕ} [NeZero m] (ν : Measure Space) (μ : SignedMeasure (Fin m → Space)) : SignedMeasure (Fin m → Space) :=
  (signedConv (signedDiff (Measure.pi fun _ : Fin m => ν) 0) μ).map pinConfig

/-! ### Checks -/

theorem signedDiff_apply {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    signedDiff μ ν s = μ.real s - ν.real s := by
  rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
  simp [Measure.toSignedMeasure_apply_measurable hs]

theorem convPow_one {G : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] (μ : Measure G) [SFinite μ] : convPow μ 1 = μ := by
  simp [convPow, Measure.dirac_zero_conv]

end Phi44Eps
