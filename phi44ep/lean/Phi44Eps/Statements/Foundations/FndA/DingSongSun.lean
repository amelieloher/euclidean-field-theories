module

public import Phi44Eps.Defs.S5.Moments
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Background: the inequality of Ding, Song and Sun (survey row F10)

`J. Ding, J. Song, R. Sun, A new correlation inequality for Ising models with external fields`, cited in the proof of Lemma 5.5(ii) (`paper/phi44eps.tex`, lines 918 and 925). For the
Ising model with `b = 1` the law `ferroLaw ⊤ 1 J h` lives on `{-1,1}^X`.

Three statements: the algebra of one step (`partAlgebra`), the theorem for the means (`partMeans`), the corollary for the covariances (`partCovariance`). The version for the spins of the
paper, `ArbitraryField.partCovariance` of Section 5, follows from the last one by scaling (`b ≠ 1`) and by `SignApproximation` (`g < ∞`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- **The algebraic lemma** (F10). Let `t ≥ 0` and `tanh x - tanh y ≤ 2 tanh z`, and let `α = (1 - tanh t)/(1 + tanh t tanh z)`. There is `H` with
`tanh(x+t) ≤ α tanh(x+H) + 1 - α` and `α tanh(y+H) - (1-α) ≤ tanh(y-t)`.

It is the step from `n` to `n+1` spins in `partMeans`: `x`, `y` are the effective fields at a site in the fields `g+h`, `g-h`, and `α` the factor by which the conditioning on the added
spin is weakened. One `H` serves for both inequalities. Checked numerically (20 000 random points).

Route: in the variables `X = tanh x`, …, `T = tanh t ∈ [0,1)`, both conditions are bounds for `tanh H`, one from below and one from above; that they are compatible is a rational
inequality in `X, Y, Z, T ∈ (-1,1)`, linear in the difference `2Z - (X - Y) ≥ 0`. -/
def DingSongSun.partAlgebra.Stmt : Prop :=
  ∀ x y z t : ℝ, 0 ≤ t → Real.tanh x - Real.tanh y ≤ 2 * Real.tanh z →
    let α : ℝ := (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z)
    ∃ H : ℝ, Real.tanh (x + t) ≤ α * Real.tanh (x + H) + 1 - α ∧ α * Real.tanh (y + H) - (1 - α) ≤ Real.tanh (y - t)

/-- **The theorem of Ding, Song and Sun** (F10) for the means. For signs with ferromagnetic couplings, every field `g` and every `h ≥ 0`,
`E_{g+h}[σ(o)] - E_{g-h}[σ(o)] ≤ E_h[σ(o)] - E_{-h}[σ(o)]`.

Route: induction on the number of spins, by conditioning on one spin and `partAlgebra`; the monotonicity of the means in the field is `ProductFKG`.
Uses `partAlgebra`, `ProductFKG`. -/
def DingSongSun.partMeans.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (J : Matrix X X ℝ) (g h : X → ℝ), IsFerromagnetic J → (∀ x, 0 ≤ h x) → ∀ o : X,
    fieldMean (ferroLaw ⊤ 1 J (g + h)) o - fieldMean (ferroLaw ⊤ 1 J (g - h)) o ≤ fieldMean (ferroLaw ⊤ 1 J h) o - fieldMean (ferroLaw ⊤ 1 J (-h)) o

/-- **The corollary for the covariances** (F10; Lemma 5.5(ii), line 918, for signs). In every field `g` the covariances are nonnegative and at most those at zero field.

Route: put `h = s 1_y` in `partMeans`, divide by `2s`, and let `s ↓ 0`; the derivative of the mean in the field is the covariance (`FieldDerivatives`, or a finite sum here). The lower bound is
`ProductFKG`. Uses `partMeans`, `ProductFKG`. Size 100. -/
def DingSongSun.partCovariance.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (J : Matrix X X ℝ) (g : X → ℝ), IsFerromagnetic J → ∀ x y : X,
    0 ≤ fieldCov (ferroLaw ⊤ 1 J g) x y ∧ fieldCov (ferroLaw ⊤ 1 J g) x y ≤ pairMoment (ferroLaw ⊤ 1 J 0) x y

end Phi44Eps
