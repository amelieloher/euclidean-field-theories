module

public import Phi44.Defs.S12.WeakCalculus

/-!
# The response to a wave: `Z_R`, `α_R`, `W_R` (paper, e.ZR line 360, e.WR line 371, Section 12.2 line 4090)

Line 310: "For a length `R` we solve `(-𝓛 + R⁻²) Z_R = 𝒜_R(p) X`. By (e.AR) the gradient of the solution has the mean
`𝔼[∂Z_R] = ∂X`." Line 4018 (on the torus): "Let `Z_R` be the solution of (e.ZR) on the torus, with the generator `𝓛` of
Proposition 8.22 and with the number `𝒜_R(p) > 0` for which `𝔼[∂Z_R] = ∂X`, and let `α_R` and `W_R` be as in (e.WR)."
Line 315: "`Z_R = α_R(p) X + W_R`, `Π W_R = 0`", with `Π` the projection on the closed span of the spins.

Encoding. Everything is generic in a measure `μ` on the fields `ι → ℝ` (the Gibbs law of the torus in Section 12), a function
`X` (the wave) and a vector `gradX` (its gradient, which is deterministic). We do not choose the solution:

* `IsResponse μ X gradX R A Z G` says that `(A, Z)` is the pair of line 4090 at the length `R`, with `G` the weak gradient
  of `Z`: `A > 0`, `Z` solves `(-𝓛 + R⁻²) Z = A X` in the form sense, and `𝔼[G] = gradX`. The pair is unique when it exists
  (`Z` is linear in `A`, and the mean of the gradient of the resolvent applied to `X` is a nonzero multiple of `∂X`); existence
  and uniqueness are the background statement `ResponseFamily.ExistsUnique.Stmt` (file `Background/Existence.lean`).
* `IsResponseFamily` asks this at every length `R > 0`. The statements of Section 12 take the family `(A, Z, G)` with this
  hypothesis as a parameter (one object for all lengths, as the paper's `Z_R`, `R > 0`).
* `α_R` is determined by (e.WR): `Π W_R = 0` gives `⟨X, W_R⟩ = 0`, so `α_R = ⟨X, Z_R⟩ / ‖X‖²`. The paper's `α_R` is real
  (line 4102); `responseCoeff` is the real part, and `ResponseIdentities.Stmt` states that the imaginary part vanishes and that
  `Π W_R = 0`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(A, Z)` is the response at the length `R` to the wave `X`, whose gradient is the constant vector `gradX`, and `G` is
the weak gradient of `Z` (paper, e.ZR line 360 and line 4090): `0 < A`, `𝔼[∂Z] = ∂X`, and
`⟨∂ψ, ∂Z⟩ + R⁻² ⟨ψ, Z⟩ = A ⟨ψ, X⟩` for every `ψ` with a square-integrable weak gradient. -/
def IsResponse (μ : Measure (ι → ℝ)) (X : (ι → ℝ) → ℂ) (gradX : ι → ℂ) (R A : ℝ) (Z : (ι → ℝ) → ℂ)
    (G : (ι → ℝ) → ι → ℂ) : Prop :=
  0 < A ∧ IsWeakGrad μ Z G ∧ meanField μ G = gradX ∧
    ∀ (ψ : (ι → ℝ) → ℂ) (Gψ : (ι → ℝ) → ι → ℂ), IsWeakGrad μ ψ Gψ →
      l2InnerField μ Gψ G + ((R ^ 2)⁻¹ : ℝ) * l2Inner μ ψ Z = (A : ℂ) * l2Inner μ ψ X

/-- The family `R ↦ (𝒜_R(p), Z_R, ∂Z_R)` of the responses at all lengths `R > 0`. -/
def IsResponseFamily (μ : Measure (ι → ℝ)) (X : (ι → ℝ) → ℂ) (gradX : ι → ℂ) (A : ℝ → ℝ)
    (Z : ℝ → (ι → ℝ) → ℂ) (G : ℝ → (ι → ℝ) → ι → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → IsResponse μ X gradX R (A R) (Z R) (G R)

/-- The coefficient `α_R(p)` of `X` in `Π Z_R` (paper, e.WR line 371): `⟨X, Z_R⟩ / ‖X‖²` (real part). -/
noncomputable def responseCoeff (μ : Measure (ι → ℝ)) (X Z : (ι → ℝ) → ℂ) : ℝ :=
  (l2Inner μ X Z).re / (sqNorm μ X).toReal

/-- The nonlinear response `W_R = Z_R - α_R X` (paper, e.WR line 371). -/
noncomputable def nonlinearResponse (μ : Measure (ι → ℝ)) (X Z : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun φ => Z φ - (responseCoeff μ X Z : ℂ) * X φ

/-- The weak gradient `∂W_R = ∂Z_R - α_R ∂X` of the nonlinear response. -/
noncomputable def nonlinearResponseGrad (μ : Measure (ι → ℝ)) (X Z : (ι → ℝ) → ℂ) (G : (ι → ℝ) → ι → ℂ)
    (gradX : ι → ℂ) : (ι → ℝ) → ι → ℂ :=
  fun φ x => G φ x - (responseCoeff μ X Z : ℂ) * gradX x

/-- `Π F = 0`: `F` is orthogonal in `L²(μ)` to every spin `φ(x)` (paper, line 245 and e.WR). The span of the spins is
finite-dimensional on a torus, hence closed. -/
def OrthogonalToSpins (μ : Measure (ι → ℝ)) (F : (ι → ℝ) → ℂ) : Prop :=
  ∀ x : ι, l2Inner μ (fun φ => (φ x : ℂ)) F = 0

omit [Fintype ι] [DecidableEq ι] in
/-- Check: `Z_R = α_R X + W_R` (e.WR). -/
theorem nonlinearResponse_add (μ : Measure (ι → ℝ)) (X Z : (ι → ℝ) → ℂ) (φ : ι → ℝ) :
    (responseCoeff μ X Z : ℂ) * X φ + nonlinearResponse μ X Z φ = Z φ := by
  simp [nonlinearResponse]

end Phi44
