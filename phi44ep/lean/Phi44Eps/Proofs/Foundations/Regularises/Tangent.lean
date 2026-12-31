module

public import Phi44Eps.Proofs.Foundations.DiffusionGradient.Solution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The derivative of the solution in its initial value, in the norm of the mobility

Let `∂²U ≥ -K (Bᵀ B)⁻¹`. In the variable `y = (Bᵀ)⁻¹ u` two solutions with the same noise satisfy `|y(t) - y'(t)| ≤ e^{Kt} |y(0) - y'(0)|`
(`hess_pull` and the synchronous comparison). So the derivative `J` of the solution in its initial value satisfies
`|(Bᵀ)⁻¹ J Bᵀ ξ| ≤ e^{Kt} |ξ|`, and `⟨a, J Bᵀ ξ⟩ ≤ e^{Kt} |B a| |ξ|` (`dotProduct_tangent_le`): the bound for the matrix `z(t)` in the
paper `paper/phi44eps.tex`, lines 6588–6596.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped NNReal Matrix Gradient

namespace Phi44Eps.Proofs.Regularises

open Reversible _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The Hessian of `U(Bᵀ y)` is at least `-K`. (The computation is that of `Reversible.exists_hess_pull`.) -/
private theorem hess_pull {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) {K : ℝ}
    (hK : HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U) (y v : EuclideanSpace ℝ X) :
    -K * ‖v‖ ^ 2 ≤ ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ := by
  have hg : ContDiff ℝ 1 (spinGradient U) :=
    contDiff_pi.mpr fun _ => (hU.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hgd := hg.differentiable one_ne_zero
  have hfd (φ d : X → ℝ) : fderiv ℝ (spinGradient U) φ d = (spinHessian U φ)ᵀ *ᵥ d := by
    funext y
    have h2 := (hasFDerivAt_pi'.1 (hgd φ).hasFDerivAt y).fderiv
    have h : fderiv ℝ (spinGradient U) φ d y = fderiv ℝ (fun ψ => spinGradient U ψ y) φ d := by
      rw [h2]
      rfl
    rw [h, fderiv_apply_eq_sum]
    rfl
  let L : (X → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : X => ℝ).symm.toContinuousLinearMap ∘L (Matrix.toLin' B).toContinuousLinearMap
  let d := pull B v
  have hder : HasFDerivAt (fun y => WithLp.toLp 2 (B *ᵥ spinGradient U (pull B y))) (L ∘L (fderiv ℝ (spinGradient U) (pull B y) ∘L pull B)) y :=
    L.hasFDerivAt.comp y ((hgd (pull B y)).hasFDerivAt.comp y (pull B).hasFDerivAt)
  have he : ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ = d ⬝ᵥ (spinHessian U (pull B y) *ᵥ d) := by
    rw [Energy.hess, gradient_pull B hU, hder.fderiv]
    change ⟪WithLp.toLp 2 (WithLp.ofLp v), WithLp.toLp 2 (B *ᵥ fderiv ℝ (spinGradient U) (pull B y) d)⟫_ℝ = _
    rw [hfd, inner_toLp_toLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change d ⬝ᵥ _ = _
    rw [Matrix.dotProduct_transpose_mulVec]
  have h := (hK (pull B y)).dotProduct_mulVec_nonneg d
  change 0 ≤ d ⬝ᵥ ((spinHessian U (pull B y) - (-K • (Bᵀ * B)⁻¹)) *ᵥ d) at h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  have hd : d ⬝ᵥ ((Bᵀ * B)⁻¹ *ᵥ d) = ‖v‖ ^ 2 := by
    have h1 : (Bᵀ * B)⁻¹ *ᵥ d = B⁻¹ *ᵥ WithLp.ofLp v := by
      change (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ WithLp.ofLp v) = _
      rw [Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.mul_one]
    rw [h1]
    change (Bᵀ *ᵥ WithLp.ofLp v) ⬝ᵥ _ = _
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec,
      ← inner_toLp_toLp, ← real_inner_self_eq_norm_sq]
  rw [he]
  rw [hd] at h
  linarith only [h]

omit [DecidableEq X] in
public theorem norm_toLp_eq (a : X → ℝ) : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ X)‖ = √(a ⬝ᵥ a) := by
  rw [norm_eq_sqrt_real_inner, inner_toLp_toLp]

/-- `⟨a, J Bᵀ ξ⟩ ≤ e^{Kt} |B a| |ξ|` for the derivative `J` of the solution at the time `t` in its initial value. -/
public theorem dotProduct_tangent_le {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) {K : ℝ}
    (hK : HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U) {w : X → ℝ≥0 → ℝ} (hw : ∀ x, Continuous (w x)) {Φ : (X → ℝ) → ℝ≥0 → X → ℝ}
    (hΦ : ∀ u, Φ u 0 = u ∧ IsDiffusionPath B U w (Φ u)) (t : ℝ≥0) (u a : X → ℝ) (ξ : EuclideanSpace ℝ X) :
    a ⬝ᵥ (fderiv ℝ (fun v => Φ v t) u (pull B ξ)) ≤ Real.exp (K * t) * √((B *ᵥ a) ⬝ᵥ (B *ᵥ a)) * ‖ξ‖ := by
  have hess := hess_pull hB hU.contDiff hK
  let G : Wiener.WienerPath X := ⟨fun t => WithLp.toLp 2 fun x => w x t, (PiLp.continuous_toLp 2 _).comp (continuous_pi hw)⟩
  have hpp (y : EuclideanSpace ℝ X) : push B (pull B y) = y := push_transpose_mulVec hB _
  let Y : EuclideanSpace ℝ X → EuclideanSpace ℝ X := fun y => push B (Φ (pull B y) t)
  have hY (y : EuclideanSpace ℝ X) : Y y = Flow.gradientDiffusionPath (fun y => U (pull B y)) (contDiff_pull B hU.contDiff) K hess y (√2 • G) t := by
    have h := diffusion_eq_pull hB hU.contDiff K hess (G := G) (fun _ => rfl) (hΦ (pull B y)).2 t
    simp only [Y]
    rw [h, (hΦ (pull B y)).1, hpp, hpp]
  have hLip : LipschitzWith ⟨Real.exp (K * t), (Real.exp_pos _).le⟩ Y := LipschitzWith.of_dist_le_mul fun y z => by
    rw [dist_eq_norm, dist_eq_norm, hY, hY]
    exact Flow.gradientDiffusionPath_sub_le _ (contDiff_pull B hU.contDiff) K hess _ _ _ t
  have hd := ((contDiff_solution hB hU.contDiff hU.semiconvex hw hΦ t).differentiable one_ne_zero u).hasFDerivAt
  let J := fderiv ℝ (fun v => Φ v t) u
  have hYd : HasFDerivAt Y (push B ∘L (J ∘L pull B)) (push B u) := by
    refine (push B).hasFDerivAt.comp (push B u) (HasFDerivAt.comp (g := fun v => Φ v t) (push B u) ?_ (pull B).hasFDerivAt)
    rw [pull_push hB]
    exact hd
  have hn : ‖push B (J (pull B ξ))‖ ≤ Real.exp (K * t) * ‖ξ‖ := by
    have h1 := norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := push B u)
    rw [hYd.fderiv] at h1
    exact ((push B ∘L (J ∘L pull B)).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have he : a ⬝ᵥ J (pull B ξ) = ⟪WithLp.toLp 2 (B *ᵥ a), push B (J (pull B ξ))⟫_ℝ := by
    conv_lhs => rw [← pull_push hB (J (pull B ξ)), pull_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact (inner_toLp_toLp _ _).symm
  change a ⬝ᵥ J (pull B ξ) ≤ _
  rw [he, ← norm_toLp_eq]
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq ?_)
  ring

end Phi44Eps.Proofs.Regularises
