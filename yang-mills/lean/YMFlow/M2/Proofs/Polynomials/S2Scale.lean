module

public import YMFlow.M2.Proofs.Polynomials.PolyL2

/-!
# Polynomials, helper (Step 2): the law of `ϑA + (1-ϑ)JB + (1-ϑ²)^{1/2}Z`

The image of the centred Gaussian with covariance `S` under `x ↦ t x` is the centred Gaussian with covariance
`t²S` (characteristic functions). So the expectations in `f^ϑ` and `(∂_e f)^ϑ` (09:112-114) are expectations at
`A_ϑ + Z_ϑ`, `A_ϑ = ϑA + (1-ϑ)JB`, `Z_ϑ` the Gaussian with covariance `(1-ϑ²)Γ`, to which l.gaussaverage applies.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ}

/-- **Scaling of a centred Gaussian.** -/
theorem map_smul_multivariateGaussian {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun x => t • x) =
      multivariateGaussian 0 ((t ^ 2) • S) := by
  have hS' : ((t ^ 2) • S).PosSemidef := hS.smul (by positivity)
  apply Measure.ext_of_charFun
  funext y
  rw [charFun_map_smul, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, WithLp.ofLp_smul,
    Matrix.mulVec_smul, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  push_cast
  ring

theorem fieldOfCoord_smul {L : ℕ+} (t : ℝ) (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) :
    fieldOfCoord (t • x) = t • fieldOfCoord (N := N) x := by
  funext e
  simp [fieldOfCoord, Finset.smul_sum, smul_smul]

/-- `A_ϑ = ϑA + (1-ϑ)JB`. -/
def shiftT {Lc Lf : ℕ+} (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : Field (Torus Lf) (Lie N) :=
  ϑ • A + (1 - ϑ) • applyJT J B

theorem thetaArg_fieldOfCoord {Lc Lf : ℕ+} (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) :
    thetaArg J ϑ A B (fieldOfCoord x) = shiftT J ϑ A B + fieldOfCoord (Real.sqrt (1 - ϑ ^ 2) • x) := by
  rw [fieldOfCoord_smul]
  rfl

/-- **The expectation at the argument of `f^ϑ` is the expectation for the covariance `(1-ϑ²)S`.** -/
theorem lintegral_thetaArg {Lc Lf : ℕ+} (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    {S : Matrix (Link (Torus Lf) × LieIdx N) (Link (Torus Lf) × LieIdx N) ℝ} (hS : S.PosSemidef)
    {g : Field (Torus Lf) (Lie N) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (thetaArg J ϑ A B (fieldOfCoord x)) ∂(multivariateGaussian 0 S) =
      ∫⁻ y, g (shiftT J ϑ A B + fieldOfCoord y) ∂(multivariateGaussian 0 ((1 - ϑ ^ 2) • S)) := by
  have h1 : (1 - ϑ ^ 2) = Real.sqrt (1 - ϑ ^ 2) ^ 2 := by
    rw [Real.sq_sqrt]; nlinarith [hϑ.1, hϑ.2]
  rw [h1, ← map_smul_multivariateGaussian hS]
  have hm : Measurable fun y : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      g (shiftT J ϑ A B + fieldOfCoord y) :=
    hg.comp (continuous_const.add YMFlow.Lib.Gaussian.continuous_fieldOfCoord).measurable
  rw [lintegral_map hm (measurable_const_smul _)]
  simp_rw [thetaArg_fieldOfCoord]

/-- The scaled covariance is positive semidefinite. -/
theorem posSemidef_scale {ι : Type} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) : ((1 - ϑ ^ 2) • S).PosSemidef :=
  hS.smul (by nlinarith [hϑ.1, hϑ.2])

/-- The diagonal of the scaled covariance. -/
theorem diag_scale_le {ι : Type} {S : Matrix ι ι ℝ} (hS : ∀ i, 0 ≤ S i i) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (i : ι) : ((1 - ϑ ^ 2) • S) i i ≤ S i i := by
  rw [Matrix.smul_apply, smul_eq_mul]
  have h0 : 0 ≤ 1 - ϑ ^ 2 := by nlinarith [hϑ.1, hϑ.2]
  have h1 : 1 - ϑ ^ 2 ≤ 1 := by nlinarith [hϑ.1, hϑ.2]
  nlinarith [hS i]

end YMFlow.M2.Proofs.Polynomials
