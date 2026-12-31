module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.Tangent.First
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The drift of a positive perturbation

For `∂²U = D⁻¹ - G` the drift `b_c(φ) = -D (∂U(φ) + c)` has the derivative `D G(φ) - 1`, for every vector `c`. Since `0 ≤ D G ≤ Pbar`, it is globally Lipschitz
(paper `paper/phi44eps.tex`, line 8107: "the derivative `G_r(k)` of `m_r` is bounded, so the drift is globally Lipschitz"). The vector `c` describes the family of energies: the gradients of two energies
with the same Hessian differ by a constant.
-/

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.PositiveHS

variable {X : Type} [Fintype X] [DecidableEq X] {D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {U : (X → ℝ) → ℝ}

/-- The drift `-D (∂U + c)`. -/
@[expose] public noncomputable def shiftedDrift (D : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (c φ : X → ℝ) : X → ℝ := -(D *ᵥ (spinGradient U φ + c))

private theorem gradient_contDiff (hU : ContDiff ℝ 2 U) (y : X) : ContDiff ℝ 1 fun φ => spinGradient U φ y :=
  (hU.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)

private theorem hessian_symm (hU : ContDiff ℝ 2 U) (φ : X → ℝ) (x y : X) : spinHessian U φ x y = spinHessian U φ y x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ U) φ := (hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero φ
  have h (a b : X) : spinHessian U φ a b = fderiv ℝ (fderiv ℝ U) φ (Pi.single a 1) (Pi.single b 1) := by
    simp only [spinHessian, spinGradient]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hU.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem fderiv_apply_sum (f : (X → ℝ) → ℝ) (φ v : X → ℝ) : fderiv ℝ f φ v = ∑ x, spinGradient f φ x * v x := by
  have hv : (∑ x : X, v x • Pi.single x (1 : ℝ)) = v := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, spinGradient]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Two functions with the same Hessian have gradients which differ by a constant. -/
public theorem gradient_sub_const {V : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) (h : ∀ φ, spinHessian U φ = spinHessian V φ) (φ : X → ℝ) :
    spinGradient U φ = spinGradient V φ + (spinGradient U 0 - spinGradient V 0) := by
  funext y
  have h1 : Differentiable ℝ fun φ => spinGradient U φ y := (gradient_contDiff hU y).differentiable one_ne_zero
  have h2 : Differentiable ℝ fun φ => spinGradient V φ y := (gradient_contDiff hV y).differentiable one_ne_zero
  have h3 : ∀ φ, fderiv ℝ (fun φ => spinGradient U φ y - spinGradient V φ y) φ = 0 := fun φ => by
    rw [fderiv_fun_sub (h1 φ) (h2 φ), sub_eq_zero]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_apply_sum, fderiv_apply_sum]
    exact Finset.sum_congr rfl fun x _ => congrArg (· * v x) (congrFun (congrFun (h φ) x) y)
  have h4 := is_const_of_fderiv_eq_zero (h1.sub h2) h3 φ 0
  simp only [Pi.add_apply, Pi.sub_apply]
  simp only [Pi.sub_apply] at h4
  linarith only [h4]

namespace Perturbation

public theorem isUnit_det (h : IsPositivePerturbation D Pbar G U) : IsUnit D.det := isUnit_iff_ne_zero.2 h.posDef.det_pos.ne'

public theorem transpose_eq (h : IsPositivePerturbation D Pbar G U) : Dᵀ = D := by simpa using h.posDef.isHermitian.eq

public theorem inv_transpose (h : IsPositivePerturbation D Pbar G U) : (D⁻¹)ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, transpose_eq h]

private theorem G_eq (h : IsPositivePerturbation D Pbar G U) (k : X → ℝ) : G k = D⁻¹ - spinHessian U k := by rw [h.hessian k, sub_sub_cancel]

public theorem G_transpose (h : IsPositivePerturbation D Pbar G U) (k : X → ℝ) : (G k)ᵀ = G k := by
  rw [G_eq h, Matrix.transpose_sub, inv_transpose h]
  congr 1
  ext x y
  exact hessian_symm h.energy.contDiff k y x

public theorem continuous_G (h : IsPositivePerturbation D Pbar G U) : Continuous G := by
  rw [funext (G_eq h)]
  refine continuous_const.sub (continuous_pi fun x => continuous_pi fun y => ?_)
  exact ((gradient_contDiff h.energy.contDiff y).continuous_fderiv one_ne_zero).clm_apply continuous_const

public theorem Pbar_nonneg (h : IsPositivePerturbation D Pbar G U) (x y : X) : 0 ≤ Pbar x y := (h.nonneg 0 x y).trans (h.le 0 x y)

private theorem contDiff_drift (h : IsPositivePerturbation D Pbar G U) (c : X → ℝ) : ContDiff ℝ 1 (shiftedDrift D U c) := by
  have hg (y : X) := gradient_contDiff h.energy.contDiff y
  refine contDiff_pi.mpr fun x => ?_
  change ContDiff ℝ 1 fun φ => -(∑ y, D x y * (spinGradient U φ y + c y))
  exact (ContDiff.sum fun y _ => contDiff_const.mul ((hg y).add contDiff_const)).neg

public theorem continuous_drift (h : IsPositivePerturbation D Pbar G U) (c : X → ℝ) : Continuous (shiftedDrift D U c) := (contDiff_drift h c).continuous

public theorem differentiable_drift (h : IsPositivePerturbation D Pbar G U) (c : X → ℝ) : Differentiable ℝ (shiftedDrift D U c) :=
  (contDiff_drift h c).differentiable one_ne_zero

/-- The derivative of the drift is `D G - 1`. -/
public theorem jacobian (h : IsPositivePerturbation D Pbar G U) (c : X → ℝ) (t : ℝ≥0) (φ : X → ℝ) :
    driftJacobian (fun _ => shiftedDrift D U c) t φ = D * G φ - 1 := by
  have hg (y : X) : Differentiable ℝ fun φ => spinGradient U φ y := (gradient_contDiff h.energy.contDiff y).differentiable one_ne_zero
  ext x y
  have h1 : HasFDerivAt (fun φ => shiftedDrift D U c φ x) (-∑ z, D x z • fderiv ℝ (fun ψ => spinGradient U ψ z) φ) φ :=
    (HasFDerivAt.fun_sum fun z _ => ((hg z φ).hasFDerivAt.add_const (c z)).const_mul (D x z)).neg
  have h2 := (hasFDerivAt_pi'.1 (differentiable_drift h c φ).hasFDerivAt x).unique h1
  have h3 : D * G φ - 1 = -(D * spinHessian U φ) := by
    rw [h.hessian φ, mul_sub, Matrix.mul_nonsing_inv D (isUnit_det h)]
    abel
  rw [h3]
  change (ContinuousLinearMap.proj x ∘L fderiv ℝ (shiftedDrift D U c) φ) (Pi.single y 1) = _
  rw [h2]
  simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.mul_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun z _ => ?_)
  rw [hessian_symm h.energy.contDiff]
  rfl

/-- A bound for the operators `D G - 1` in the maximum norm. -/
@[expose] public def lipschitzBound (Pbar : Matrix X X ℝ) : ℝ := ∑ x, ∑ y, (Pbar x y + 1)

public theorem lipschitzBound_nonneg (h : IsPositivePerturbation D Pbar G U) : 0 ≤ lipschitzBound Pbar :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => add_nonneg (Pbar_nonneg h x y) zero_le_one

public theorem abs_entry_le (h : IsPositivePerturbation D Pbar G U) (φ : X → ℝ) (x y : X) : |(D * G φ - 1) x y| ≤ Pbar x y + 1 := by
  have h1 := h.nonneg φ x y
  have h2 := h.le φ x y
  have h3 : (0 : ℝ) ≤ (1 : Matrix X X ℝ) x y ∧ (1 : Matrix X X ℝ) x y ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  rw [Matrix.sub_apply, abs_le]
  exact ⟨by linarith only [h1, h2, h3.2], by linarith only [h2, h3.1]⟩

public theorem norm_mulVec_le (h : IsPositivePerturbation D Pbar G U) (φ d : X → ℝ) : ‖(D * G φ - 1) *ᵥ d‖ ≤ lipschitzBound Pbar * ‖d‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (lipschitzBound_nonneg h) (norm_nonneg _))).2 fun x => ?_
  calc ‖((D * G φ - 1) *ᵥ d) x‖ ≤ ∑ y, ‖(D * G φ - 1) x y * d y‖ := norm_sum_le _ _
    _ ≤ ∑ y, (Pbar x y + 1) * ‖d‖ := Finset.sum_le_sum fun y _ => by
        rw [norm_mul]
        exact mul_le_mul (abs_entry_le h φ x y) (norm_le_pi_norm d y) (norm_nonneg _) (add_nonneg (Pbar_nonneg h x y) zero_le_one)
    _ = (∑ y, (Pbar x y + 1)) * ‖d‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => ∑ y, (Pbar x y + 1))
        (fun x _ => Finset.sum_nonneg fun y _ => add_nonneg (Pbar_nonneg h x y) zero_le_one) (Finset.mem_univ x)) (norm_nonneg _)

/-- The drift is globally Lipschitz. -/
public theorem norm_drift_sub_le (h : IsPositivePerturbation D Pbar G U) (c φ ψ : X → ℝ) :
    ‖shiftedDrift D U c φ - shiftedDrift D U c ψ‖ ≤ lipschitzBound Pbar * ‖φ - ψ‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => differentiable_drift h c z) (fun z _ => ?_) (mem_univ ψ) (mem_univ φ)
  refine ContinuousLinearMap.opNorm_le_bound _ (lipschitzBound_nonneg h) fun d => ?_
  have h1 := Tangent.fderiv_eq_mulVec (b := fun _ => shiftedDrift D U c) 0 z d
  rw [jacobian h] at h1
  rw [h1]
  exact norm_mulVec_le h z d

public theorem isDissipative (h : IsPositivePerturbation D Pbar G U) (c : X → ℝ) : IsDissipativeDrift fun _ => shiftedDrift D U c := by
  refine ⟨(continuous_drift h c).comp continuous_snd, fun T r => ⟨lipschitzBound Pbar, fun t _ φ ψ _ _ => norm_drift_sub_le h c φ ψ⟩,
    1, Fintype.card X * lipschitzBound Pbar, Matrix.PosDef.one, fun t φ ψ => ?_⟩
  rw [Matrix.one_mulVec, Matrix.one_mulVec]
  let d := φ - ψ
  have h1 : ‖d‖ ^ 2 ≤ d ⬝ᵥ d := by
    obtain hX | hX := isEmpty_or_nonempty X
    · simp [Subsingleton.elim d 0]
    · obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖d x‖
      have h2 : ‖d‖ ≤ ‖d x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hx
      calc ‖d‖ ^ 2 ≤ ‖d x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = d x * d x := by rw [Real.norm_eq_abs, sq_abs, sq]
        _ ≤ _ := Finset.single_le_sum (f := fun x => d x * d x) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ x)
  have hL := lipschitzBound_nonneg h
  calc d ⬝ᵥ (shiftedDrift D U c φ - shiftedDrift D U c ψ) ≤ ∑ _x : X, ‖d‖ * (lipschitzBound Pbar * ‖d‖) := by
        refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm d x) ((norm_le_pi_norm _ x).trans (norm_drift_sub_le h c φ ψ)) (abs_nonneg _) (norm_nonneg _)
    _ = Fintype.card X * lipschitzBound Pbar * ‖d‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Perturbation

end Phi44Eps.Proofs.PositiveHS
