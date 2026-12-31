module

public import SigmaModel.Statements.Bg.Kernels.KernelAlgebra
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.PosDef

/-!
# b.inverse-sqrt-polynomial

The spectral interval and the matrix range come from the precision in
`e.lift.gauss` (L3906–L3912), `l.lift.inverse/local` (L3950–L3956) and
its weighted bound at L3975. The positive-coefficient inverse-root polynomial
also serves the angle-homotopy construction in the s1011 survey.
Use `Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero` for the series.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- The coefficient of `z^k` in the expansion of `(1-z)^{-1/2}`. -/
noncomputable def invSqrtCoeff (k : ℕ) : ℝ :=
  ((2 * k).choose k : ℝ) / 4 ^ k

/-- Scalar degree-`N` truncation in `1-x/C`. -/
noncomputable def invSqrtPolynomial (C : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt C)⁻¹ * ∑ k ∈ Finset.range (N + 1), invSqrtCoeff k * (1 - x / C) ^ k

/-- Explicit matrix powers of the same polynomial. -/
noncomputable def invSqrtMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ℝ) (N : ℕ) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * invSqrtCoeff k) • (1 - C⁻¹ • H) ^ k

/-- The rate and error prefactor depend only on the spectral endpoints.
This includes the one-point interval and the constant polynomial. -/
def InverseSqrtPolynomial.Stmt : Prop :=
  (∀ k, 0 < invSqrtCoeff k ∧ invSqrtCoeff k ≤ 1) ∧
  ∀ (c C : ℝ), 0 < c → c ≤ C →
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (N : ℕ) (x : ℝ), c ≤ x → x ≤ C →
      let r := invSqrtPolynomial C N x
      0 < r ∧ r ≤ (Real.sqrt x)⁻¹ ∧ |x * r ^ 2 - 1| ≤ K * ρ ^ (N + 1)

/-- The two quadratic bounds specify the common spectral interval. -/
def MatrixInSpectralInterval {ι : Type*} [Fintype ι] (c C : ℝ) (H : Matrix ι ι ℝ) : Prop :=
  H.IsHermitian ∧
    ∀ v : ι → ℝ, c * (∑ i, v i ^ 2) ≤ ∑ i, v i * (H *ᵥ v) i ∧
      (∑ i, v i * (H *ᵥ v) i) ≤ C * (∑ i, v i ^ 2)

/-- The rate and error prefactor depend only on the endpoints, with a counting
quadratic bound on the residual. This gives the finite-range positive covariance
`R * R` with controlled relative precision error. -/
def InverseSqrtMatrixError.Stmt : Prop :=
  ∀ (c C : ℝ), 0 < c → c ≤ C →
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ),
        MatrixInSpectralInterval c C H → ∀ N : ℕ,
        let R := invSqrtMatrix C N H
        R.PosDef ∧ ∀ v : ι → ℝ,
          (∑ i, (((H * (R * R) - 1) *ᵥ v) i) ^ 2) ≤
            (K * ρ ^ (N + 1)) ^ 2 * (∑ i, v i ^ 2)

/-- The smaller rate and uniform bound depend only on the spectral endpoints,
the input rate and kernel bound, and the quadratic ball count. At L3975 the latter
comes from the torus distance, with a fixed multiplicity for the tangent labels. -/
def InverseSqrtWeighted.Stmt : Prop :=
  ∀ (c C a B V : ℝ), 0 < c → c ≤ C → 0 < a → 0 < B → 0 < V →
    ∃ b K : ℝ, 0 < b ∧ b < a ∧ 0 < K ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (H : Matrix ι ι ℝ),
        (∀ i j, 0 ≤ d i j ∧ d i j = d j i) → (∀ i, d i i = 0) →
        (∀ i j k, d i k ≤ d i j + d j k) →
        (∀ (i : ι) (r : ℕ), (Nat.card {j : ι // d i j ≤ (r : ℝ)} : ℝ) ≤ V * (1 + r) ^ 2) →
        MatrixInSpectralInterval c C H → KernelBound d a H B B →
        ∀ N : ℕ, KernelBound d b (invSqrtMatrix C N H) K K

/-- Range and exact patch restriction for every matrix polynomial of degree at most
`N`. L3950 supplies the radius as degree times the input range. The restriction
only needs the ball of that radius about the row, allowing comparison across tori. -/
def MatrixPolynomialLocal.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (R : ℝ),
    0 ≤ R → (∀ i, d i i = 0) → (∀ i j k, d i k ≤ d i j + d j k) →
    ∀ (H : Matrix ι ι ℝ), (∀ i j, R < d i j → H i j = 0) →
    ∀ (a : ℕ → ℝ) (N : ℕ),
      let P := fun M : Matrix ι ι ℝ => ∑ k ∈ Finset.range (N + 1), a k • M ^ k
      (∀ i j, (N : ℝ) * R < d i j → P H i j = 0) ∧
      ∀ (U : Finset ι) (i j : U), (∀ k, d (i : ι) k ≤ (N : ℝ) * R → k ∈ U) →
        P H i j =
          (∑ k ∈ Finset.range (N + 1), a k •
            (H.submatrix (Subtype.val : U → ι) (Subtype.val : U → ι)) ^ k :
              Matrix U U ℝ) i j

/-- The scalar covariance factor in the linear Gaussian evolution at L3906. -/
noncomputable def liftHeatRoot (t x : ℝ) : ℝ :=
  Real.sqrt ((1 - Real.exp (-2 * t * x)) / x)

/-- The Taylor coefficient of a scalar function at the indicated midpoint. -/
noncomputable def liftTaylorCoeff (f : ℝ → ℝ) (m : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k f m / k.factorial

/-- Derivative-weighted Taylor coefficient tails of the three functions used at
L3952–L3956. The rate is uniform in time and the derivative order; the prefactor
may depend also on the derivative order. The enlarged radius `R` bounds the
polynomial of each matrix insertion order by an absolutely convergent majorant. -/
def LiftTaylorTails.Stmt : Prop :=
  ∀ (c C : ℝ), 0 < c → c ≤ C →
    ∃ R b ρ : ℝ, (C - c) / 2 < R ∧ R < (C + c) / 2 ∧
      0 < b ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ r : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ), 0 ≤ t → ∀ N : ℕ,
        let m := (C + c) / 2
        let a := fun (f : ℝ → ℝ) (k : ℕ) =>
          (k + 1 : ℝ) ^ r * |liftTaylorCoeff f m k| * R ^ k
        let F := fun x : ℝ => Real.exp (-t * x)
        let B := liftHeatRoot t
        let J := fun x : ℝ => x⁻¹
        (Summable (a F) ∧ Summable (a B) ∧ Summable (a J)) ∧
        (∑' k : ℕ, a F (N + 1 + k)) ≤ K * ρ ^ (N + 1) * Real.exp (-b * t) ∧
        (∑' k : ℕ, a B (N + 1 + k)) ≤ K * ρ ^ (N + 1) * min (Real.sqrt t) 1 ∧
        (∑' k : ℕ, a J (N + 1 + k)) ≤ K * ρ ^ (N + 1)

/-- The series evaluate to the three scalar functions on the spectral interval.
The lower bound and degree threshold depend only on the spectral endpoints,
and apply to the exact and truncated covariance factors in L3956. -/
def LiftTaylorEvaluation.Stmt : Prop :=
  ∀ (c C : ℝ), 0 < c → c ≤ C →
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ (t x : ℝ), 0 ≤ t → c ≤ x → x ≤ C →
        let m := (C + c) / 2
        let a := fun (f : ℝ → ℝ) (k : ℕ) => liftTaylorCoeff f m k * (x - m) ^ k
        let F := fun y : ℝ => Real.exp (-t * y)
        let B := liftHeatRoot t
        let J := fun y : ℝ => y⁻¹
        HasSum (a F) (F x) ∧ HasSum (a B) (B x) ∧ HasSum (a J) (J x) ∧
        η * min (Real.sqrt t) 1 ≤ B x ∧
        ∀ N : ℕ, N₀ ≤ N →
          η * min (Real.sqrt t) 1 ≤ ∑ k ∈ Finset.range (N + 1), a B k

end SigmaModel.Bg
