module

public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.Order

/-!
# Expectations of polynomials in a Gaussian field

the working note for M1, Definition 4.1, realization (c): "The expectation of a polynomial (Definition 4.2)
of such a field is the sum of its coefficients times the moments of the finitely many named values.
It is used only when the sum of the absolute values of the coefficients times the corresponding
absolute moments is finite; this is shown at each use."

A Gaussian field `X` with values in the Lie algebra, with mean `μ` and covariance
`cov(X^a_e, X^{a'}_{e'}) = Γ(e,e') δ_{aa'}` in an orthonormal basis `(t_a)` of the Lie algebra (all
covariances of the note act in the same way on each component), is not constructed as a measure on
fields. Each term `P^{(l)}(e_1,…,e_l)[X_{e_1},…,X_{e_l}]` needs only the joint law of the finitely many
values `X_{e_1}, …, X_{e_l}`: the Gaussian law on `(Fin l × basis) → ℝ` with mean `0` for the centred
part and covariance `Γ(e_i,e_j) δ_{ab}`, which is Mathlib's `multivariateGaussian` (it is the Dirac
mass at the mean if the matrix is not positive semidefinite; for the covariances of the note it is
positive semidefinite). The expectation of the polynomial is the sum of these terms (a `tsum`).
`gaussPolyExp_zero_cov`: with covariance zero it is the value of the polynomial at the mean.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YMFlow

variable {N : ℕ}

/-- The index set of an orthonormal basis of the Lie algebra. -/
abbrev LieIdx (N : ℕ) : Type := Fin (Module.finrank ℝ (Lie N))

/-- The fixed orthonormal basis of the Lie algebra (Mathlib's standard one, as in the Core's
`scalarPart`). -/
def lieBasis (N : ℕ) : OrthonormalBasis (LieIdx N) ℝ (Lie N) := stdOrthonormalBasis ℝ (Lie N)

/-- The covariance matrix of the coordinates `X^a_{e_i}` of the values at the links `e_1,…,e_l`:
`Γ(e_i,e_j) δ_{ab}`. -/
def covMat (Γ : Kern) {l : ℕ} (es : Fin l → Link ℤ) :
    Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ :=
  fun p q => if p.2 = q.2 then Γ (es p.1) (es q.1) else 0

/-- The covariance matrix of the coordinates is positive semidefinite when the gathered link matrix
`(Γ(e_i,e_j))_{ij}` is (it is that matrix tensor the identity); then `multivariateGaussian` is the
Gaussian law and not the Dirac fallback (proved there and here). -/
theorem covMat_posSemidef (Γ : Kern) {l : ℕ} (es : Fin l → Link ℤ)
    (h : (Matrix.of fun i j : Fin l => Γ (es i) (es j)).PosSemidef) :
    (covMat (N := N) Γ es).PosSemidef := by
  classical
  have he : covMat (N := N) Γ es =
      Matrix.kroneckerMap (· * ·) (Matrix.of fun i j : Fin l => Γ (es i) (es j))
        (1 : Matrix (LieIdx N) (LieIdx N) ℝ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b <;> simp [covMat, Matrix.kroneckerMap, Matrix.one_apply, hab]
  rw [he]
  exact h.kronecker Matrix.PosSemidef.one

/-- A repeated link gives the same row of the covariance matrix: the two coordinates have the same
law jointly with all others. -/
theorem covMat_row_of_eq (Γ : Kern) {l : ℕ} (es : Fin l → Link ℤ) (i j : Fin l) (a : LieIdx N)
    (h : es i = es j) (q : Fin l × LieIdx N) : covMat Γ es (i, a) q = covMat Γ es (j, a) q := by
  simp [covMat, h]

/-- The expectation of `F[X_{e_1},…,X_{e_l}]` for the Gaussian field with mean `μ` and covariance
`Γ(e,e') δ_{aa'}`: the integral of `F[μ_{e_i} + Σ_a x_{(i,a)} t_a]` against the centred Gaussian law
of the coordinates. -/
def gaussTerm (Γ : Kern) (μ : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) : ℝ :=
  ∫ x, F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a) ∂(multivariateGaussian 0 (covMat Γ es))

/-- `E[P(X)]` for the Gaussian field `X` with mean `μ` and covariance `Γ(e,e')δ_{aa'}` (note,
Definition 4.1(c)): the sum over the terms of `P` of their expectations. -/
def gaussPolyExp {d : ℕ} (P : Poly N d) (μ : Field ℤ (Lie N)) (Γ : Kern) : ℝ :=
  ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, gaussTerm Γ μ es (P.coef l es)

/-- `𝒥_{m,i} P(B) = E[P(J_{m,i}B + Z_{m,i})]` (note, Statement 8.5), with `Z_{m,i}` the centred
Gaussian field of covariance `Σ_{i'<i} J_{m,i'} Γ_{m+i'} J_{m,i'}*` (Statement 4.15). -/
def Jexp (p : BlockParams) (m i : ℕ) {d : ℕ} (P : Poly N d) (B : Field ℤ (Lie N)) : ℝ :=
  gaussPolyExp P ((Jmulti p m i).act B) (covMulti p m i)

/-- The Gaussian law with covariance zero is the Dirac mass at the mean. -/
theorem multivariateGaussian_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) : multivariateGaussian μ 0 = Measure.dirac μ := by
  simp [multivariateGaussian, Measure.map_const]

/-- With covariance zero, a term is the coefficient at the mean. -/
theorem gaussTerm_zero (μ : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTerm (fun _ _ => 0) μ es F = F (fun i => μ (es i)) := by
  have h : covMat (N := N) (fun _ _ => 0) es = 0 := by
    funext p q
    simp [covMat]
  unfold gaussTerm
  rw [h, multivariateGaussian_zero, integral_dirac]
  simp

/-- With covariance zero, the expectation of a polynomial is its value at the mean (note,
Definition 4.1(c), a characterisation of `gaussPolyExp`). -/
theorem gaussPolyExp_zero_cov {d : ℕ} (P : Poly N d) (μ : Field ℤ (Lie N)) :
    gaussPolyExp P μ (fun _ _ => 0) = P.eval μ := by
  unfold gaussPolyExp Poly.eval
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun es => ?_
  exact gaussTerm_zero μ es (P.coef l es)

end YMFlow
