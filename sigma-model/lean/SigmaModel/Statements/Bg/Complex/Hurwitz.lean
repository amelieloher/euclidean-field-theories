module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# b.hurwitz

`t.mass.graph/lines`, `/stable`, `/limit`, `u.s1415.limitpoly`, `u.s1415.cone`
and `u.s1415.typreal` supply entire functions and locally uniform convergence from
the polynomial, restricted-field and integral limits (L6406–L6415, L6426–L6436,
L6462–L6470, L6491–L6497, L6519–L6521). A nonzero coefficient, surviving leading term
or positive value at zero supplies the witness, which may be outside the open set.
Real-root limits use the upper half-plane and conjugation.

The one-variable proof follows the formalization of the long-range φ⁴ paper,
`lean/Phi44Eps/Proofs/Foundations/LeeYang/Hurwitz.lean`,
`Phi44Eps.Proofs.LeeYang.entire_limit_ne_zero`.
Mathlib's locally uniform limit theorem supplies holomorphy of the limit on each line.
The affine restriction is `S1415.Stable.of_tendsto`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace SigmaModel.Bg

/-- Open sets in one complex variable. The functions are entire, hence the nonzero
witness can be anywhere and the open set need not be connected. -/
def Hurwitz.Stmt : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] (U : Set ℂ), IsOpen U →
    ∀ (F : ι → ℂ → ℂ) (f : ℂ → ℂ),
      (∀ i, Differentiable ℂ (F i)) → TendstoLocallyUniformly F f l →
      (∀ᶠ i in l, ∀ z ∈ U, F i z ≠ 0) →
      (∃ w, f w ≠ 0) → ∀ z ∈ U, f z ≠ 0

/-- The same conclusion over tube domains, by restricting to entire affine lines.
The open-set input also permits the one- and two-field specializations at L6519–L6521. -/
def HurwitzTube.Stmt : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ι} [l.NeBot] (U : Set E), IsOpen U →
    ∀ (F : ι → E → ℂ) (f : E → ℂ),
      (∀ i, Differentiable ℂ (F i)) → TendstoLocallyUniformly F f l →
      (∀ᶠ i in l, ∀ z ∈ U, F i z ≠ 0) →
      (∃ w, f w ≠ 0) → ∀ z ∈ U, f z ≠ 0

/-- Coefficientwise convergence with a bounded degree gives the convergence that b.hurwitz needs
(L6426, L6433–L6436, L6462, L6491). -/
def PolynomialLimit.Stmt : Prop :=
  ∀ {ι : Type*} {l : Filter ι} (d D : ℕ) (p : ι → MvPolynomial (Fin d) ℂ) (q : MvPolynomial (Fin d) ℂ),
    (∀ i, (p i).totalDegree ≤ D) → q.totalDegree ≤ D →
    (∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (q.coeff k))) →
    TendstoLocallyUniformly (fun i z => MvPolynomial.eval z (p i)) (fun z => MvPolynomial.eval z q) l

end SigmaModel.Bg
