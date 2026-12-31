module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Square-integrable weak gradients and the weak generator (Section 12)

Section 12 works in the complex space `L²` of the law of a field on a finite torus (paper, line 3839:
"A vector field at level `m` is a function `v` of `φ_m` whose values are functions on the torus at level `m`;
`‖v‖` is the norm of `|v|` in `L²` of the law of `φ_m`, and `⟨·,·⟩` the inner product of this space, antilinear in
the first argument. Functions and vector fields to which a gradient is applied have square-integrable weak gradients,
and where `𝓛_m f` or `𝓛 f` appears, `f` lies in the domain of the generator.")

Everything here is generic: `ι` is a finite set of sites, `μ` a measure on the fields `ι → ℝ`.

* Norms are `ℝ≥0∞`-valued lower integrals (`sqNorm`, `sqNormField`), so that a bound on a norm is never a junk value.
* The weak gradient (`IsWeakGrad`) is the distributional gradient for Lebesgue measure, square integrable for `μ`. For
  the laws of the paper, which have a smooth positive density `e^{-H}`, this is the closure of the gradient on smooth
  functions with compact support (the form domain of the Dirichlet form), and functions agreeing `μ`-a.e. have the same
  weak gradients.
* `IsWeakGenerator μ F G h` says that `F` lies in the domain of the generator `𝓛` of the closed form
  `∫ ⟨∂ψ, ∂F⟩ dμ` with `𝓛 F = h` (the self-adjoint operator of the form, as at line 3840). For a law with density
  `e^{-H}` and smooth `F` of moderate growth this is `𝓛 F = ∑ₓ (∂ₓ² F - ∂ₓ H ∂ₓ F)` (line 2480).
* `IsFormResolvent μ S s z f G` says that `f = (-𝓛^S + s)⁻¹ z` for a datum `z ∈ L²(μ)`, where `𝓛^S` is the operator of
  the same form restricted to the functions of a class `S` (a closed subspace of `L²(μ)` in the paper's uses: the sector
  of a wave, orthogonal to the wave, line 4305), and `G` is the weak gradient of `f`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

namespace Phi44

variable {ι : Type*} [Fintype ι]

/-- The squared norm `‖F‖² = 𝔼|F|²` in `L²(μ)` of a complex function of the field, as a lower integral. -/
noncomputable def sqNorm (μ : Measure (ι → ℝ)) (F : (ι → ℝ) → ℂ) : ℝ≥0∞ :=
  ∫⁻ φ, ‖F φ‖ₑ ^ 2 ∂μ

/-- The squared norm `‖v‖² = 𝔼 ∑ₓ |v(x)|²` of a vector field (or an array) `v` with entries indexed by `κ`. -/
noncomputable def sqNormField {κ : Type*} [Fintype κ] (μ : Measure (ι → ℝ)) (v : (ι → ℝ) → κ → ℂ) : ℝ≥0∞ :=
  ∫⁻ φ, ∑ x, ‖v φ x‖ₑ ^ 2 ∂μ

/-- The inner product `⟨F, G⟩ = 𝔼[conj F · G]` of `L²(μ)`, antilinear in the first argument (line 3839). -/
noncomputable def l2Inner (μ : Measure (ι → ℝ)) (F G : (ι → ℝ) → ℂ) : ℂ :=
  ∫ φ, conj (F φ) * G φ ∂μ

/-- The inner product `⟨v, w⟩ = 𝔼 ∑ₓ conj (v(x)) w(x)` of vector fields (or arrays). -/
noncomputable def l2InnerField {κ : Type*} [Fintype κ] (μ : Measure (ι → ℝ)) (v w : (ι → ℝ) → κ → ℂ) : ℂ :=
  ∫ φ, ∑ x, conj (v φ x) * w φ x ∂μ

/-- The classical partial derivative `∂ₓ ψ (φ)` of a function of the field in the direction of the site `x`. -/
noncomputable def partialAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (ψ : (ι → ℝ) → E) (x : ι) (φ : ι → ℝ) : E :=
  fderiv ℝ ψ φ (Pi.single x 1)

/-- The classical gradient `∂ψ (φ) = (∂ₓ ψ (φ))ₓ` of a complex function of the field. -/
noncomputable def classicalGrad [DecidableEq ι] (ψ : (ι → ℝ) → ℂ) (φ : ι → ℝ) : ι → ℂ :=
  fun x => partialAt ψ x φ

/-- `G` is a square-integrable weak gradient of `F` for `μ`: `F` and every `G(·)(x)` lie in `L²(μ)`, and `G` is the
distributional gradient of `F` (for Lebesgue measure on `ℝ^ι`): for every smooth real `ψ` with compact support and
every site `x`, `F ∂ₓψ` and `G(x) ψ` are Lebesgue integrable and `∫ F ∂ₓψ = -∫ G(x) ψ`. Paper, line 3840. -/
def IsWeakGrad [DecidableEq ι] (μ : Measure (ι → ℝ)) (F : (ι → ℝ) → ℂ) (G : (ι → ℝ) → ι → ℂ) : Prop :=
  MemLp F 2 μ ∧ (∀ x, MemLp (fun φ => G φ x) 2 μ) ∧
    ∀ ψ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ x : ι,
      Integrable (fun φ => F φ * ((partialAt ψ x φ : ℝ) : ℂ)) volume ∧
      Integrable (fun φ => G φ x * (ψ φ : ℂ)) volume ∧
      ∫ φ, F φ * ((partialAt ψ x φ : ℝ) : ℂ) = -∫ φ, G φ x * (ψ φ : ℂ)

/-- `F` lies in the domain of the generator `𝓛` of the Dirichlet form of `μ`, with weak gradient `G`, and `𝓛 F = h`:
`h ∈ L²(μ)` and `⟨∂ψ, ∂F⟩ = -⟨ψ, h⟩` for every `ψ` with a square-integrable weak gradient `Gψ`. This is the
self-adjoint operator of the closed form `∫ ⟨∂ψ, ∂F⟩ dμ` (paper, lines 2480 and 3840). -/
def IsWeakGenerator [DecidableEq ι] (μ : Measure (ι → ℝ)) (F : (ι → ℝ) → ℂ) (G : (ι → ℝ) → ι → ℂ)
    (h : (ι → ℝ) → ℂ) : Prop :=
  IsWeakGrad μ F G ∧ MemLp h 2 μ ∧
    ∀ (ψ : (ι → ℝ) → ℂ) (Gψ : (ι → ℝ) → ι → ℂ), IsWeakGrad μ ψ Gψ → l2InnerField μ Gψ G = -l2Inner μ ψ h

/-- `f = (-𝓛^S + s)⁻¹ z` with weak gradient `G`: the datum `z` lies in `L²(μ)`, `f` belongs to the class `S`, has a
square-integrable weak gradient `G`, and `⟨∂h, ∂f⟩ + s ⟨h, f⟩ = ⟨h, z⟩` for every `h ∈ S` with a square-integrable weak
gradient `Gh`. Here `𝓛^S` is the operator of the closed form `-‖∂f‖²` on the functions of `S` (paper, line 4305 with `S` the
functions in the sector of `Y_j` orthogonal to `Y_j`, `sectorPerp`, and lines 4323 and 4365). For `s > 0` and a closed
subspace `S` of `L²(μ)` the function `f` exists and is unique (Lax–Milgram); this predicate does not say so (it is a
characterization, not a choice), and the statements that use it assert the existence where the paper uses it
(`FormResolvent.ExistsUnique.Stmt`, `SourceResolvent.Stmt`). With `z ∈ L²(μ)` and `h ∈ L²(μ)` (from `IsWeakGrad`) every
inner product in the equation is a true integral. -/
def IsFormResolvent [DecidableEq ι] (μ : Measure (ι → ℝ)) (S : Set ((ι → ℝ) → ℂ)) (s : ℝ)
    (z f : (ι → ℝ) → ℂ) (G : (ι → ℝ) → ι → ℂ) : Prop :=
  MemLp z 2 μ ∧ f ∈ S ∧ IsWeakGrad μ f G ∧
    ∀ (h : (ι → ℝ) → ℂ) (Gh : (ι → ℝ) → ι → ℂ), h ∈ S → IsWeakGrad μ h Gh →
      l2InnerField μ Gh G + (s : ℂ) * l2Inner μ h f = l2Inner μ h z

/-- The mean `𝔼[v]` of a vector field, entry by entry (Bochner integral; the vector fields to which it is applied lie
in `L²` of a probability measure). -/
noncomputable def meanField {κ : Type*} (μ : Measure (ι → ℝ)) (v : (ι → ℝ) → κ → ℂ) : κ → ℂ :=
  fun x => ∫ φ, v φ x ∂μ

end Phi44
