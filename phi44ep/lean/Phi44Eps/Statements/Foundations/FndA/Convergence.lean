module

public import Phi44Eps.Defs.S5.Moments
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Background: convergence and identification of laws from their moments (survey rows I1, I3)

Paper `paper/phi44eps.tex`, lines 744–766, 983, 1041–1056, 3536, 3839: moments that increase and are bounded converge, laws converge "with all moments and exponential moments", and the limit is
determined by its moments. In all statements the exponential moments are bounded uniformly; then the moments determine the limits.

`HasUniformExpMoments μ l`: for every finite set `s` of sites and every `C` the integrals of `exp (C ∑_{x ∈ s} |φ(x)|)` are eventually bounded along the filter `l`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction

namespace Phi44Eps

/-- Eventually along `l` the laws `μ i` are probability measures, and for every finite `s` and every `C` their exponential moments are eventually bounded by one number. -/
def HasUniformExpMoments {X ι : Type*} (μ : ι → Measure (X → ℝ)) (l : Filter ι) : Prop :=
  (∀ᶠ i in l, IsProbabilityMeasure (μ i)) ∧
  ∀ (s : Finset X) (C : ℝ), ∃ K : ℝ, ∀ᶠ i in l,
    Integrable (fun φ : X → ℝ => Real.exp (C * ∑ x ∈ s, |φ x|)) (μ i) ∧ ∫ φ, Real.exp (C * ∑ x ∈ s, |φ x|) ∂μ i ≤ K

/-- **A law with exponential moments is determined by its moments** (I3; lines 983, 3536). `X` is any set of sites.

Route: finitely many spins suffice. There the Laplace transform is finite everywhere, so the characteristic function is the sum of the power series given by the moments (dominated by
`E[e^{∑|t(x)φ(x)|}]`), and it determines the law (`Measure.ext_of_charFun`). Size 200. -/
def LawDeterminedByMoments.Stmt : Prop :=
  ∀ (X : Type) (μ ν : Measure (X → ℝ)), HasExpMoments μ → HasExpMoments ν →
    (∀ (m : ℕ) (x : Fin m → X), spinMoment μ univ x = spinMoment ν univ x) → μ = ν

/-- **Convergence from convergence of the moments** (I3; lines 1041–1056) on a finite set of spins: with uniform exponential moments, convergence of all moments gives convergence of the means of all continuous
functions that grow at most exponentially.

Route: `HasExpMoments ν` follows from the bounds and is assumed for convenience. The characteristic functions converge (Taylor series, tails bounded uniformly by the exponential moments), so the laws converge weakly
(Lévy's theorem is in Mathlib); then cut `F` off, by the uniform bound for a larger `C`. Size 250. -/
def ConvergenceFromMoments.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ι : Type) (l : Filter ι) (μ : ι → Measure (X → ℝ)) (ν : Measure (X → ℝ)), HasUniformExpMoments μ l → HasExpMoments ν →
    (∀ (m : ℕ) (x : Fin m → X), Tendsto (fun i => spinMoment (μ i) univ x) l (𝓝 (spinMoment ν univ x))) →
    ∀ F : (X → ℝ) → ℝ, Continuous F → ExpBounded F →
      Integrable F ν ∧ (∀ᶠ i in l, Integrable F (μ i)) ∧ Tendsto (fun i => ∫ φ, F φ ∂μ i) l (𝓝 (∫ φ, F φ ∂ν))

/-- **Convergence from convergence of the Laplace transforms** (I3; used where a limit is identified through `E[e^{⟨f,φ⟩}]`, lines 3536 and 3839).

Only the convergence of the Laplace transforms to numbers is assumed, as at lines 3536 and 3839; that these numbers are the Laplace transform of a law `ν` is a conclusion, and `ν` is unique.

Route: the uniform exponential bound is `e^{C|s|} ≤ e^{Cs} + e^{-Cs}`. The Laplace transforms are entire functions, locally bounded uniformly in `i`, that converge at the real points; so they converge
at the imaginary points (one variable at a time; Vitali, or: their derivatives at `0` converge by the uniform bounds of all derivatives, which gives the moments). Then
`ConvergenceFromMoments`. The law `ν` is a cluster point of the tight family `μ i`; its Laplace transform is the limit by the uniform bound. Uses `ConvergenceFromMoments`. Size 300. -/
def ConvergenceFromLaplace.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (ι : Type) (l : Filter ι) [l.NeBot] (μ : ι → Measure (X → ℝ)), (∀ᶠ i in l, HasExpMoments (μ i)) →
    (∀ t : X → ℝ, ∃ a : ℝ, Tendsto (fun i => ∫ φ, Real.exp (∑ x, t x * φ x) ∂μ i) l (𝓝 a)) →
    ∃ ν : Measure (X → ℝ), HasExpMoments ν ∧
      (∀ F : (X → ℝ) → ℝ, Continuous F → ExpBounded F →
        Integrable F ν ∧ (∀ᶠ i in l, Integrable F (μ i)) ∧ Tendsto (fun i => ∫ φ, F φ ∂μ i) l (𝓝 (∫ φ, F φ ∂ν))) ∧
      ∀ ν' : Measure (X → ℝ), HasExpMoments ν' →
        (∀ t : X → ℝ, Tendsto (fun i => ∫ φ, Real.exp (∑ x, t x * φ x) ∂μ i) l (𝓝 (∫ φ, Real.exp (∑ x, t x * φ x) ∂ν'))) → ν' = ν

/-- **Local limits exist** (I1; lines 744–766 and 983: the definition of the free state). If the laws `μ i` on `ℝ^{ℤ³}` have locally bounded exponential moments and all their moments converge, then they
converge locally, with all moments and exponential moments, to a probability measure `ν` with exponential moments. They also converge weakly on the product space, which identifies the literal limit `freeState`
of the core (`freeState_eq_of_tendsto`).

Used for `FreeStateExistence` (P1a) and `FreeStateLimit` (Section 5): there the moments of the free laws in boxes increase (`EvenSpinGriffiths`) and are bounded (`SecondMomentByRowSum` with the Gaussian bounds of
Lemma 5.1). Route: for each finite `s` the laws of `φ|_s` are tight and their limit points have the same moments, so they converge (`LawDeterminedByMoments`, `ConvergenceFromMoments`); the limits are consistent, and
a cluster point in the Polish space `ℝ^{ℤ³}` is `ν` (Prokhorov's theorem is in Mathlib, `isCompact_closure_of_isTightMeasureSet`; no extension theorem is needed). For the last clause
approximate a bounded continuous function on a compact product of intervals, and in a neighbourhood of it, by functions of finitely many spins. Size 400. -/
def LocalLimitExists.Stmt : Prop :=
  ∀ (ι : Type) (l : Filter ι) [l.NeBot] (μ : ι → Measure Field), HasUniformExpMoments μ l →
    (∀ (m : ℕ) (x : Fin m → Site), ∃ a : ℝ, Tendsto (fun i => spinMoment (μ i) univ x) l (𝓝 a)) →
    ∃ ν : Measure Field, HasExpMoments ν ∧ ConvergesLocally μ l ν ∧ ∀ F : Field →ᵇ ℝ, Tendsto (fun i => ∫ φ, F φ ∂μ i) l (𝓝 (∫ φ, F φ ∂ν))

end Phi44Eps
