module

public import YMFlow.Lib.Gaussian.Gaussian03
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Gaussian ratios as expectations

For a positive definite `M` there is `Lm` with `Lmᵀ M Lm = 1` (`exists_whiten`, spectral theorem); then
`M⁻¹ = Lm Lmᵀ` (`whiten_inv`) and the ratio `∫ e^{-(½yᵀMy + c)} Q(Py) / ∫ e^{-(½yᵀMy + c)}` is the expectation of
`Q` under `N(0, P M⁻¹ Pᵀ)` (`ratio_mvGaussian`; `Lib.Gaussian.integral_comp_matCLM`, `integral_mvGaussian`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory ProbabilityTheory Matrix YMFlow.Lib.Gaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_whiten {M : Matrix ι ι ℝ} (hM : M.PosDef) : ∃ Lm : Matrix ι ι ℝ, Lmᵀ * M * Lm = 1 := by
  set U : Matrix ι ι ℝ := (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hD : star U * M * U = diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) := by
    have := hM.1.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at this
  have hst : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hst] at hD
  refine ⟨U * diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹), ?_⟩
  rw [transpose_mul, diagonal_transpose, show
      diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹) * Uᵀ * M *
        (U * diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹)) =
      diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹) * (Uᵀ * M * U) *
        diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹) by simp only [Matrix.mul_assoc],
    hD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have hpos := hM.eigenvalues_pos i
  have hs := Real.sq_sqrt hpos.le
  have hs0 : 0 < Real.sqrt (hM.1.eigenvalues i) := Real.sqrt_pos.2 hpos
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id]
  field_simp
  linarith

theorem det_whiten_ne {M Lm : Matrix ι ι ℝ} (hL : Lmᵀ * M * Lm = 1) : Lm.det ≠ 0 := by
  intro h
  have := congrArg det hL
  simp [det_mul, h] at this

theorem whiten_inv {M Lm : Matrix ι ι ℝ} (hL : Lmᵀ * M * Lm = 1) : M⁻¹ = Lm * Lmᵀ := by
  have hu : IsUnit Lmᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact (det_whiten_ne hL).isUnit)
  refine inv_eq_right_inv (hu.mul_left_cancel ?_)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq ι] in
theorem matCLM_ofLp {κ : Type} [Fintype κ] [DecidableEq κ] (Lm : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (YMFlow.Lib.Gaussian.matCLM Lm x).ofLp = Lm *ᵥ x.ofLp := by
  funext p
  rw [mulVec, dotProduct]
  exact YMFlow.Lib.Gaussian.matCLM_apply Lm x p

theorem quad_whiten {M Lm : Matrix ι ι ℝ} (hL : Lmᵀ * M * Lm = 1) (x : EuclideanSpace ℝ ι) :
    (YMFlow.Lib.Gaussian.matCLM Lm x).ofLp ⬝ᵥ M *ᵥ (YMFlow.Lib.Gaussian.matCLM Lm x).ofLp = ‖x‖ ^ 2 := by
  rw [matCLM_ofLp, mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc, hL,
    vecMul_one, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

omit [DecidableEq ι] in
theorem integral_gpdf : ∫ x : EuclideanSpace ℝ ι, gpdf x = 1 := by
  unfold gpdf
  rw [integral_div]
  exact div_self (gZ_pos _).ne'

theorem gauss_ratio {M Lm : Matrix ι ι ℝ} (hL : Lmᵀ * M * Lm = 1) (c : ℝ) (q : EuclideanSpace ℝ ι → ℝ) :
    (∫ y : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp) + c)) * q y) /
        (∫ y : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp) + c))) =
      ∫ x, gpdf x * q (YMFlow.Lib.Gaussian.matCLM Lm x) := by
  have hd := det_whiten_ne hL
  have h1 := integral_comp_matCLM Lm hd (fun y => Real.exp (-(1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp) + c)) * q y)
  have h2 := integral_comp_matCLM Lm hd (fun y => Real.exp (-(1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp) + c)))
  simp only [quad_whiten hL] at h1 h2
  have hdpos : 0 < |Lm.det|⁻¹ := by positivity
  rw [← mul_div_mul_left _ _ hdpos.ne', ← h1, ← h2]
  have e1 : ∀ x : EuclideanSpace ℝ ι,
      Real.exp (-(1 / 2 * ‖x‖ ^ 2 + c)) = Real.exp (-c) * (gZ (EuclideanSpace ℝ ι) * gpdf x) := by
    intro x
    unfold gpdf
    rw [mul_div_cancel₀ _ (gZ_pos _).ne', ← Real.exp_add]
    ring_nf
  simp_rw [e1, mul_assoc, integral_const_mul, integral_gpdf]
  have := gZ_pos (EuclideanSpace ℝ ι)
  field_simp

theorem matCLM_mul {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (P : Matrix σ ι ℝ) (Lm : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) :
    YMFlow.Lib.Gaussian.matCLM (P * Lm) y = YMFlow.Lib.Gaussian.matCLM P (YMFlow.Lib.Gaussian.matCLM Lm y) := by
  apply WithLp.ofLp_injective
  rw [matCLM_ofLp, matCLM_ofLp, matCLM_ofLp, mulVec_mulVec]

/-- **The Gaussian ratio is an expectation** under `N(0, P M⁻¹ Pᵀ)`. -/
theorem ratio_mvGaussian {σ : Type} [Fintype σ] [DecidableEq σ] {M Lm : Matrix ι ι ℝ} (hL : Lmᵀ * M * Lm = 1)
    (P : Matrix σ ι ℝ) (Q : EuclideanSpace ℝ σ → ℝ) (hQ : Continuous Q) (c : ℝ) :
    (∫ y : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp) + c)) *
        Q (YMFlow.Lib.Gaussian.matCLM P y)) /
        (∫ y : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp) + c))) =
      ∫ z, Q z ∂(multivariateGaussian 0 (P * M⁻¹ * Pᵀ)) := by
  rw [gauss_ratio hL c, whiten_inv hL]
  have h := integral_mvGaussian (P * Lm) Q hQ
  rw [transpose_mul, show P * Lm * (Lmᵀ * Pᵀ) = P * (Lm * Lmᵀ) * Pᵀ by simp only [Matrix.mul_assoc]] at h
  rw [h]
  simp only [matCLM_mul]

end YMFlow.M3.Proofs.VacuumGraphs
