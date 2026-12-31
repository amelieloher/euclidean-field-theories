module

public import YMFlow.Defs.Measure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Infinite-volume limits and the correlation length

sections/01-results.tex:20: "An *infinite-volume limit*~$\mu_\beta$ is a weak limit of the laws~(e.wilson) as
$L\to\infty$ along the sides specified in Theorem~t.flow. ... The *correlation length*
$\xi(\beta)\in[0,\infty]$ is defined by the condition that $e^{-1/\xi(\beta)}$ is the largest point of
the spectrum of this operator on the orthogonal complement of the constants."

sections/05-proofs.tex:143: "Let $\Theta$ be the operation on functions of the field which is given by the
reflection $x_4\mapsto-x_4$. Let $\mathcal A_+$ be the set of bounded measurable real gauge invariant
functions of finitely many links of~$\Z^4$ whose endpoints satisfy $x_4\ge0$."

*The limit.* Wilson's law on the torus of side `L` is carried to the fields of `ℤ⁴` by the periodic
extension (`periodicWilson`, a probability measure: the periodic extension is measurable). The fields
of `ℤ⁴` carry the product topology and the product σ-algebra, which is the Borel σ-algebra. An
infinite-volume limit along the multiples of `L₂` is a `ProbabilityMeasure` on the fields of `ℤ⁴` to
which these images converge, in Mathlib's topology of `ProbabilityMeasure` (weak convergence: the
expectations of all bounded continuous functions converge), along a sequence of sides which are
multiples of `L₂` and tend to infinity. Proved in `Proofs/WeakLimit.lean`
(`IsInfiniteVolumeLimit.tendsto_integral`): the expectations of continuous functions of finitely many
links converge along that sequence; the proofs of the paper (sections/05-proofs.tex:121) and of
Theorem M1 (the working note for M1, Statement 1.3) use only this. Not proved in Lean: the converse
(convergence of these expectations implies weak convergence, by the Stone–Weierstrass theorem on the
compact product), and the existence of limits for every `L₂` (the probability measures on a compact
metrizable space form a compact metrizable space).

*The correlation length.* The paper defines `ξ` by the spectrum of the transfer operator. Here it is
defined by the quotients `E[(ΘΨ) θ_{e₄}Ψ] / E[(ΘΨ) Ψ]` over continuous `Ψ ∈ 𝒜₊` of mean zero with
positive denominator: if `r` is the supremum of these quotients (`-∞` if there is no such `Ψ`), then
`ξ` is `0` for `r ≤ 0`, `-1 / log r` for `0 < r < 1`, and `∞` exactly when `r ≥ 1`.
For an infinite-volume limit of Wilson's laws along even sides at `β ≥ 0` this is the number of
sections/01-results.tex:20: the limit is reflection positive, the transfer operator is a positive
self-adjoint contraction on the completion of the centred functions with the reflection form, the
continuous centred functions of finitely many links are dense there, and the top `r ≤ 1` of the
spectrum of a positive self-adjoint operator is the supremum of its quotients. This identification is
the theorem `XiSpectral` of the library. For other probability measures the supremum need not be a point of a spectrum and
can exceed `1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow

open MeasureTheory Filter Topology
open scoped ENNReal

variable {N : ℕ}

/-! ## Infinite-volume limits -/

/-- The periodic extension of fields on the torus of side `L` to fields on `ℤ⁴` is measurable. -/
theorem measurable_periodic (L : ℕ+) :
    Measurable fun U : Field (Torus L) (SU N) => periodic L U :=
  measurable_pi_lambda _ fun e => measurable_pi_apply (projLink L e)

/-- The image of Wilson's law at `β` on the torus of side `L` under the periodic extension, a
probability measure on the fields of `ℤ⁴` (sections/01-results.tex:20, "a weak limit of the laws
(e.wilson)"; the periodic extension as in sections/02-construction.tex:48). -/
def periodicWilson (N : ℕ) (β : ℝ) (L : ℕ+) : ProbabilityMeasure (Field ℤ (SU N)) :=
  ⟨(wilsonLaw L β).map fun U => periodic L U, by
    haveI := isProbabilityMeasure_wilsonLaw N L β
    exact Measure.isProbabilityMeasure_map (measurable_periodic L).aemeasurable⟩

/-- `μ` is an infinite-volume limit of Wilson's laws at `β` along tori whose sides are multiples of
`L₂` (sections/01-results.tex:20): along some sequence of such sides tending to infinity, the images of
Wilson's laws under the periodic extension converge to `μ` in the topology of `ProbabilityMeasure`
(weak convergence). -/
def IsInfiniteVolumeLimit (N : ℕ) (β : ℝ) (L₂ : ℕ+) (μ : ProbabilityMeasure (Field ℤ (SU N))) :
    Prop :=
  ∃ L : ℕ → ℕ+, (∀ k, (L₂ : ℕ) ∣ (L k : ℕ)) ∧ Tendsto (fun k => (L k : ℕ)) atTop atTop ∧
    Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ)

/-- `Ψ` is a local observable: a continuous function of the field on `ℤ⁴` which depends only on finitely
many links (the test functions of the weak limit, sections/01-results.tex:20). -/
def IsLocalObservable (Ψ : Field ℤ (SU N) → ℝ) : Prop :=
  Continuous Ψ ∧ ∃ Y : Finset (Link ℤ), DependsOn Ψ ↑Y

/-! ## The correlation length -/

/-- The continuous part of the paper's `𝒜₊` (sections/05-proofs.tex:143): continuous gauge invariant real
functions of finitely many links whose endpoints satisfy `x₄ ≥ 0`. For the link `(x, i)` this is
`0 ≤ x₄`, because the other endpoint `x + e_i` has the same or a larger fourth coordinate. The
paper's `x₄` is the coordinate `3`. -/
def positiveAlgebra (N : ℕ) : Set (Field ℤ (SU N) → ℝ) :=
  {Ψ | Continuous Ψ ∧ GaugeInv Ψ ∧
    ∃ Y : Finset (Link ℤ), (∀ e ∈ Y, 0 ≤ e.1 3) ∧ DependsOn Ψ ↑Y}

/-- The reflection form `⟨Ψ, Ψ⟩_Θ = E_μ[(ΘΨ) Ψ]` (sections/05-proofs.tex:147), with `(ΘΨ)(U) = Ψ(U^Θ)`
and `U^Θ` the field reflected by `x₄ ↦ -x₄` (`reflect4.pull`, sections/07-large.tex:8). It is used
only on continuous functions (the elements of `positiveAlgebra N`); a continuous function of the field
is bounded, the space of fields being compact, so the integrand is integrable. For other functions
the formula is defined but the integral may take Mathlib's value `0` of a non-integrable function. -/
def reflectionForm (μ : ProbabilityMeasure (Field ℤ (SU N))) (Ψ : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, Ψ (reflect4.pull U) * Ψ U ∂(μ : Measure (Field ℤ (SU N)))

/-- The transfer form `⟨Ψ, TΨ⟩_Θ = E_μ[(ΘΨ) θ_{e₄}Ψ]` (sections/05-proofs.tex:145), `T` the transfer
operator; `θ_{e₄}Ψ` reads the links `e + e₄` (sections/05-proofs.tex:99), which is
`Ψ ∘ translate (unit 3)`. It is used only on continuous functions (the elements of
`positiveAlgebra N`), where the integrand is bounded and continuous, hence integrable. -/
def transferForm (μ : ProbabilityMeasure (Field ℤ (SU N))) (Ψ : Field ℤ (SU N) → ℝ) : ℝ :=
  ∫ U, Ψ (reflect4.pull U) * Ψ (translate (unit 3) U) ∂(μ : Measure (Field ℤ (SU N)))

/-- The statement `ξ(μ) ≥ X`. For `X ≤ 0` it holds. For `X > 0` it says: the supremum of
`E[(ΘΨ) θ_{e₄}Ψ] / E[(ΘΨ) Ψ]` over `Ψ ∈ positiveAlgebra N` with mean zero and positive denominator
is at least `exp(-1/X)`; every `a < exp(-1/X)` is beaten by some such `Ψ`. If there is no such `Ψ`
the statement fails for every `X > 0` (`ξ = 0`); if the supremum is at least `1` it holds for every
`X` (`ξ = ∞`). The only division is by `X > 0`; the quotients are written as products with the
positive denominator, and no logarithm occurs (sections/01-results.tex:20;
sections/05-proofs.tex:147-153). -/
def CorrelationLengthAtLeast (μ : ProbabilityMeasure (Field ℤ (SU N))) (X : ℝ) : Prop :=
  0 < X → ∀ a : ℝ, a < Real.exp (-1 / X) → ∃ Ψ ∈ positiveAlgebra N,
    ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))) = 0 ∧ 0 < reflectionForm μ Ψ ∧
      a * reflectionForm μ Ψ < transferForm μ Ψ

/-- The correlation length `ξ(μ) ∈ [0, ∞]`: the supremum of the `X > 0` with `ξ(μ) ≥ X`, and `0` if
there is none. It is `∞` exactly when the supremum of the quotients is at least `1`. For the
infinite-volume limits of Wilson's laws along even sides at `β ≥ 0` this is the number of
sections/01-results.tex:20 defined by the spectrum of the transfer operator, by the argument in the
header of this file; the library proves this in the theorem `XiSpectral`. -/
def correlationLength (μ : ProbabilityMeasure (Field ℤ (SU N))) : ℝ≥0∞ :=
  ⨆ (X : ℝ) (_ : 0 < X ∧ CorrelationLengthAtLeast μ X), ENNReal.ofReal X

end YMFlow
