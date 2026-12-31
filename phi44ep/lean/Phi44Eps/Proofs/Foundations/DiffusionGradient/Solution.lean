module

public import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
public import Phi44Eps.Proofs.Foundations.Reversible.Pullback
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.ForcedGlobal
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.KernelFlow
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Tangent.First
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Solutions and test functions in the variable `y = (Bᵀ)⁻¹ u`

* `diffusion_eq_pull`: a solution of `du = -Bᵀ B ∂U(u) dt + √2 Bᵀ dw` is the image under `Bᵀ` of the gradient diffusion with the energy
  `U(Bᵀ y)` of `Reversible/Flow`. (The proof is the one of the private theorem with this name in `Reversible/Model.lean`.)
* `contDiff_solution`: the solution is of class `C¹` in the initial value, from the tangent flow `ForcedEquation.partTangent`.
* `gradient_comp_pull`: the gradient of `h(Bᵀ y)` is `B ∂h(Bᵀ y)`.

Background for paper `paper/phi44eps.tex`, lines 5673, 5747, 6137, 6512, 6592, 8136.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped NNReal Matrix Gradient

namespace Phi44Eps.Proofs.DiffusionGradient

open Reversible

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem push_drift {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (φ : X → ℝ) : push B (diffusionDrift B U φ) = -∇ (fun y => U (pull B y)) (push B φ) := by
  rw [gradient_pull B hU, diffusionDrift, map_neg, ← Matrix.mulVec_mulVec, push_transpose_mulVec hB]
  simp only [pull_push hB]

/-- The solution is the image under `Bᵀ` of the diffusion with the energy `U(Bᵀ y)`. -/
public theorem diffusion_eq_pull {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (K : ℝ) (hess : ∀ y v : EuclideanSpace ℝ X, -K * ‖v‖ ^ 2 ≤ ⟪v, Energy.hess (fun y => U (pull B y)) y v⟫_ℝ)
    {w : X → ℝ≥0 → ℝ} {G : Wiener.WienerPath X} (hG : ∀ t, G t = WithLp.toLp 2 fun x => w x t)
    {u : ℝ≥0 → X → ℝ} (hu : IsDiffusionPath B U w u) (t : ℝ≥0) :
    u t = pull B (Flow.gradientDiffusionPath (fun y => U (pull B y)) (contDiff_pull B hU) K hess (push B (u 0)) (√2 • G) t) := by
  let Ψ : EuclideanSpace ℝ X → ℝ := fun y => U (pull B y)
  let Y : C(ℝ≥0, EuclideanSpace ℝ X) := ⟨fun t => push B (u t), (push B).continuous.comp hu.continuous⟩
  have hY (t : ℝ≥0) : Y t = push B (u 0) + ((√2 • G) t - (√2 • G) 0) -
      ∫ s in (0 : ℝ)..(t : ℝ), ∇ Ψ (Y s.toNNReal) := by
    let F : ℝ → X → ℝ := fun s => diffusionDrift B U (u s.toNNReal)
    have hgrad : Continuous (∇ Ψ) :=
      (Energy.contDiff_gradient (contDiff_pull B hU) (m := 1) (by norm_num)).continuous
    have hpF (s : ℝ) : push B (F s) = -∇ Ψ (Y s.toNNReal) := push_drift hB hU _
    have hFe : F = fun s => pull B (-∇ Ψ (Y s.toNNReal)) := by
      funext s
      rw [← hpF, pull_push hB]
    have hF : IntervalIntegrable F volume 0 t := by
      rw [hFe]
      exact ((pull B).continuous.comp
        (hgrad.comp (Y.continuous.comp continuous_real_toNNReal)).neg).intervalIntegrable _ _
    have hvec : u t = u 0 + (∫ s in (0 : ℝ)..(t : ℝ), F s) +
        (√2 • (Bᵀ *ᵥ fun y => w y t) - √2 • (Bᵀ *ᵥ fun y => w y 0)) := by
      funext x
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).intervalIntegral_comp_comm hF
      simp only [ContinuousLinearMap.proj_apply] at h1
      rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, ← h1]
      exact hu.integral_eq t x
    change push B (u t) = _
    rw [hvec, map_add, map_add, map_sub, map_smul, map_smul, push_transpose_mulVec hB, push_transpose_mulVec hB,
      ← hG, ← hG, ← (push B).intervalIntegral_comp_comm hF]
    simp_rw [hpF]
    rw [intervalIntegral.integral_neg, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
    abel
  have h := (Flow.conditionalDerivativeFlow_path_existsUnique Ψ (contDiff_pull B hU) K hess (push B (u 0))
    (√2 • G)).unique hY (Flow.gradientDiffusionPath_apply Ψ (contDiff_pull B hU) K hess (push B (u 0)) (√2 • G))
  rw [← pull_push hB (u t)]
  exact congrArg (pull B) (congrArg (fun Z : C(ℝ≥0, EuclideanSpace ℝ X) => Z t) h)

private theorem contDiff_drift (B : Matrix X X ℝ) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) : ContDiff ℝ 1 (diffusionDrift B U) := by
  have hg : ContDiff ℝ 1 (spinGradient U) :=
    contDiff_pi.mpr fun x => (hU.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  refine contDiff_pi.mpr fun x => ?_
  change ContDiff ℝ 1 (fun φ => -(∑ y, (Bᵀ * B) x y * spinGradient U φ y))
  fun_prop

/-- The solution is of class `C¹` in the initial value: the tangent flow. -/
public theorem contDiff_solution {B : Matrix X X ℝ} (hB : IsUnit B.det) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hK : ∃ K : ℝ, HessianBoundedBelow (-K • (1 : Matrix X X ℝ)) U) {w : X → ℝ≥0 → ℝ} (hw : ∀ x, Continuous (w x))
    {Φ : (X → ℝ) → ℝ≥0 → X → ℝ} (hΦ : ∀ u, Φ u 0 = u ∧ IsDiffusionPath B U w (Φ u)) (t : ℝ≥0) : ContDiff ℝ 1 fun u => Φ u t := by
  have hb := contDiff_drift B hU
  have hJac : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian (fun _ => diffusionDrift B U) p.1 p.2 :=
    continuous_pi fun x => continuous_pi fun y => (continuous_apply x).comp
      (((hb.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply continuous_const)
  have hw' : Continuous (fun t x => w x t) := continuous_pi hw
  obtain ⟨J, hJ, hd, -⟩ := forcedEquationTangent X _ (diffusionPathExistsUnique X B U hB hU hK).1 (fun _ => hb.differentiable one_ne_zero) hJac
    (fun t => √2 • (Bᵀ *ᵥ fun y => w y t)) (by fun_prop) Φ hΦ
  refine contDiff_one_iff_fderiv.2 ⟨fun u => (hd u t).differentiableAt, ?_⟩
  rw [funext fun u => (hd u t).fderiv]
  refine continuous_clm_apply.2 fun v => ?_
  exact (hJ.comp (continuous_id.prodMk continuous_const)).matrix_mulVec continuous_const

omit [DecidableEq X] in
public theorem inner_toLp_toLp (a b : X → ℝ) : ⟪WithLp.toLp 2 a, (WithLp.toLp 2 b : EuclideanSpace ℝ X)⟫_ℝ = a ⬝ᵥ b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

public theorem gradient_comp_pull (B : Matrix X X ℝ) {h : (X → ℝ) → ℝ} (hh : Differentiable ℝ h) (y : EuclideanSpace ℝ X) :
    ∇ (fun y => h (pull B y)) y = WithLp.toLp 2 (B *ᵥ spinGradient h (pull B y)) := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  refine ((hh (pull B y)).hasFDerivAt.comp y (pull B).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [toDual_apply_apply]
  change fderiv ℝ h (pull B y) (pull B v) = ⟪WithLp.toLp 2 (B *ᵥ spinGradient h (pull B y)), WithLp.toLp 2 (WithLp.ofLp v)⟫_ℝ
  rw [fderiv_apply_eq_sum, inner_toLp_toLp, pull_apply B v]
  change spinGradient h (pull B y) ⬝ᵥ (Bᵀ *ᵥ WithLp.ofLp v) = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

public theorem semigroupC1b_comp_pull (B : Matrix X X ℝ) {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Flow.SemigroupC1b fun y => f (pull B y) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  refine ⟨hf.comp (pull B).contDiff, ⟨C, fun y => hC _⟩, ⟨D * ‖pull B‖, fun y => ?_⟩⟩
  have h := ((hf.differentiable one_ne_zero (pull B y)).hasFDerivAt.comp y (pull B).hasFDerivAt).fderiv
  rw [← (toDual ℝ (EuclideanSpace ℝ X)).norm_map, toDual_gradient]
  change ‖fderiv ℝ (f ∘ pull B) y‖ ≤ _
  rw [h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))

end Phi44Eps.Proofs.DiffusionGradient
