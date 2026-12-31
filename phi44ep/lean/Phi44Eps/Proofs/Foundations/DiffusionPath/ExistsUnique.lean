module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Statements.Foundations.P1b.Dynamics
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.Forced.ExistsUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Paths of finite diffusions and Langevin systems

The diffusions in the paper (lines 6137–6142, 7577, and 8104–8107) use
the inverse mobility in the one-sided drift bound. For the finite Langevin
equation (lines 362–364 and 5673), the cubic term gives the one-sided bound
in the usual scalar product, even for an arbitrary finite interaction matrix.
-/

open MeasureTheory Set Matrix Metric
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem autonomousDissipative {b : (X → ℝ) → X → ℝ} (hb : ContDiff ℝ 1 b)
    {Q : Matrix X X ℝ} (hQ : Q.PosDef) {K : ℝ}
    (hK : ∀ φ ψ, (φ - ψ) ⬝ᵥ (Q *ᵥ (b φ - b ψ)) ≤ K * ((φ - ψ) ⬝ᵥ (Q *ᵥ (φ - ψ)))) :
    IsDissipativeDrift (fun _ => b) := by
  refine ⟨hb.continuous.comp continuous_snd, ?_, ⟨Q, K, hQ, fun _ => hK⟩⟩
  intro _ r
  obtain ⟨L, hL⟩ := hb.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : X → ℝ) r) (isCompact_closedBall (0 : X → ℝ) r)
  refine ⟨L, fun _ _ φ ψ hφ hψ => ?_⟩
  simpa only [dist_eq_norm] using
    hL.dist_le_mul φ (mem_closedBall_zero_iff.mpr hφ) ψ (mem_closedBall_zero_iff.mpr hψ)

private theorem spinGradient_contDiff {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (spinGradient U) := by
  refine contDiff_pi.mpr fun x => ?_
  exact (hU.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem spinHessian_eval (U : (X → ℝ) → ℝ) (v d : X → ℝ) (y : X) :
    fderiv ℝ (fun ψ => spinGradient U ψ y) v d = ((spinHessian U v)ᵀ *ᵥ d) y := by
  let L := fderiv ℝ (fun ψ => spinGradient U ψ y) v
  have hd : (∑ x : X, d x • Pi.single x (1 : ℝ)) = d := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  change L d = _
  conv_lhs => rw [← hd]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
    spinHessian, L, mul_comm]

-- Apply the scalar mean-value argument along the segment from ψ to φ.
private theorem spinGradient_oneSided {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    {K : ℝ} (hK : HessianBoundedBelow (-K • (1 : Matrix X X ℝ)) U) (φ ψ : X → ℝ) :
    -((φ - ψ) ⬝ᵥ (spinGradient U φ - spinGradient U ψ)) ≤ K * ((φ - ψ) ⬝ᵥ (φ - ψ)) := by
  let d := φ - ψ
  let z (t : ℝ) := ψ + t • d
  let F (t : ℝ) := d ⬝ᵥ spinGradient U (z t) + (K * (d ⬝ᵥ d)) * t
  have hD (t : ℝ) : HasDerivAt F
      (d ⬝ᵥ ((spinHessian U (z t))ᵀ *ᵥ d) + K * (d ⬝ᵥ d)) t := by
    have hz : HasDerivAt z d t := by
      have he : z = (fun _ : ℝ => ψ) + (fun s => id s • d) := rfl
      rw [he]
      simpa only [zero_add, one_smul] using
        (hasDerivAt_const t ψ).add ((hasDerivAt_id t).smul_const d)
    have hgrad (y : X) : HasDerivAt (fun s => spinGradient U (z s) y)
        (((spinHessian U (z t))ᵀ *ᵥ d) y) t := by
      have hy := ((contDiff_pi.mp (spinGradient_contDiff hU) y).differentiable
        one_ne_zero (z t)).hasFDerivAt.comp_hasDerivAt t hz
      rwa [spinHessian_eval] at hy
    exact (HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => (hgrad y).const_mul (d y)).add
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (K * (d ⬝ᵥ d)))
  have hm := monotone_of_hasDerivAt_nonneg hD fun t => by
    rw [Matrix.dotProduct_transpose_mulVec]
    have h := (hK (z t)).dotProduct_mulVec_nonneg d
    change 0 ≤ d ⬝ᵥ ((spinHessian U (z t) - (-K • (1 : Matrix X X ℝ))) *ᵥ d) at h
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, neg_mul, sub_neg_eq_add] at h
    exact h
  have h := hm (show (0 : ℝ) ≤ 1 by exact zero_le_one)
  have hz0 : z 0 = ψ := by simp [z]
  have hz1 : z 1 = φ := by simp [z, d, add_comm ψ]
  simp only [F, hz0, hz1, mul_zero, add_zero, mul_one] at h
  change -(d ⬝ᵥ (spinGradient U φ - spinGradient U ψ)) ≤ _
  rw [dotProduct_sub]
  linarith only [h]

omit [DecidableEq X] in
private theorem dotProduct_self_le_card (d : X → ℝ) :
    d ⬝ᵥ d ≤ (Fintype.card X : ℝ) * ‖d‖ ^ 2 := by
  calc
    d ⬝ᵥ d ≤ ∑ _ : X, ‖d‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← pow_two, ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm d i) 2
    _ = _ := by simp

/-- Existence and uniqueness of the diffusion for each continuous forcing path. -/
public theorem diffusionPathExistsUnique : DiffusionPathExistsUnique.Stmt := by
  intro X _ _ B U hB hU ⟨K, hK⟩
  let Q := (Bᵀ * B)⁻¹
  have hM : (Bᵀ * B).PosDef :=
    (mobility_posSemidef B).posDef_iff_det_ne_zero.mpr (by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero hB.ne_zero hB.ne_zero)
  have hQ : Q.PosDef := hM.inv
  obtain ⟨c, hc, hcoercive⟩ := Forced.quad_coercive hQ
  let L := max K 0 * (Fintype.card X : ℝ)
  have hb : ContDiff ℝ 1 (diffusionDrift B U) := by
    have hg := spinGradient_contDiff hU
    refine contDiff_pi.mpr fun x => ?_
    change ContDiff ℝ 1 (fun φ => -(∑ y, (Bᵀ * B) x y * spinGradient U φ y))
    fun_prop
  have hdis : IsDissipativeDrift (fun _ => diffusionDrift B U) := by
    apply autonomousDissipative hb hQ (K := L / c)
    intro φ ψ
    let d := φ - ψ
    have hid : Q * (Bᵀ * B) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
    have hdiff : diffusionDrift B U φ - diffusionDrift B U ψ =
        -((Bᵀ * B) *ᵥ (spinGradient U φ - spinGradient U ψ)) := by
      rw [diffusionDrift, diffusionDrift, Matrix.mulVec_sub]
      abel
    rw [hdiff, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hid, Matrix.one_mulVec, dotProduct_neg]
    calc
      _ ≤ K * (d ⬝ᵥ d) := spinGradient_oneSided hU hK φ ψ
      _ ≤ max K 0 * (d ⬝ᵥ d) := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (d i))
      _ ≤ L * ‖d‖ ^ 2 := by
        change _ ≤ (max K 0 * (Fintype.card X : ℝ)) * ‖d‖ ^ 2
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (dotProduct_self_le_card d) (le_max_right _ _)
      _ = (L / c) * (c * ‖d‖ ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
      _ ≤ (L / c) * (d ⬝ᵥ (Q *ᵥ d)) :=
        mul_le_mul_of_nonneg_left (hcoercive d) (div_nonneg (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) hc.le)
  refine ⟨hdis, fun w hw u₀ => ?_⟩
  have hw' : Continuous (fun t x => w x t) := continuous_pi hw
  exact forcedEquationExistsUnique X _ hdis _ (by fun_prop) u₀

omit [DecidableEq X] in
private theorem matrix_quadratic_le (M : Matrix X X ℝ) (d : X → ℝ) :
    d ⬝ᵥ (M *ᵥ d) ≤ (∑ i, ∑ j, |M i j|) * (d ⬝ᵥ d) := by
  have hs (i : X) : d i ^ 2 ≤ d ⬝ᵥ d := by
    rw [dotProduct, pow_two]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (d j)) (Finset.mem_univ i)
  let q := d ⬝ᵥ d
  change d ⬝ᵥ (M *ᵥ d) ≤ (∑ i, ∑ j, |M i j|) * q
  simp only [Matrix.mulVec_apply_eq_sum, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc
    d i * (M i j * d j) = M i j * (d i * d j) := by ring
    _ ≤ |M i j * (d i * d j)| := le_abs_self _
    _ = |M i j| * (|d i| * |d j|) := by simp only [abs_mul]
    _ ≤ |M i j| * q := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      change _ ≤ d ⬝ᵥ d
      nlinarith only [hs i, hs j, sq_abs (d i), sq_abs (d j), sq_nonneg (|d i| - |d j|)]

/-- Existence and uniqueness for the finite Langevin equation in lines 362 and 5673. -/
public theorem finiteLangevinPathExistsUnique : FiniteLangevinPathExistsUnique.Stmt := by
  classical
  intro X _ A m g hg w hw hw0 u₀
  let b := langevinDrift A m g
  let M : Matrix X X ℝ := -Matrix.of A - Matrix.diagonal (fun _ => m)
  let cube (u : X → ℝ) : X → ℝ := fun x => u x ^ 3
  have hb (u : X → ℝ) : b u = M *ᵥ u - g • cube u := by
    ext x
    change langevinDrift A m g u x = (M *ᵥ u) x - g * u x ^ 3
    change _ = ((-Matrix.of A - Matrix.diagonal (fun _ => m)) *ᵥ u) x - g * u x ^ 3
    rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Pi.sub_apply, Pi.neg_apply,
      Matrix.mulVec_diagonal, Matrix.mulVec_apply_eq_sum]
    simp only [langevinDrift, tsum_fintype, Matrix.of_apply]
    ring
  have hC : ContDiff ℝ 1 b := by
    refine contDiff_pi.mpr fun x => ?_
    simp only [hb, Pi.sub_apply, Matrix.mulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, cube]
    fun_prop
  have hdis : IsDissipativeDrift (fun _ => b) := by
    apply autonomousDissipative hC Matrix.PosDef.one (K := ∑ i, ∑ j, |M i j|)
    intro φ ψ
    have hdiff : b φ - b ψ = M *ᵥ (φ - ψ) - g • (cube φ - cube ψ) := by
      rw [hb, hb, Matrix.mulVec_sub, smul_sub]
      abel
    rw [Matrix.one_mulVec, Matrix.one_mulVec, hdiff, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hc : 0 ≤ (φ - ψ) ⬝ᵥ (cube φ - cube ψ) := by
      apply Finset.sum_nonneg
      intro i _
      change 0 ≤ (φ i - ψ i) * (φ i ^ 3 - ψ i ^ 3)
      have hmono : Monotone (fun a : ℝ => a ^ 3) := (Odd.strictMono_pow (by decide : Odd 3)).monotone
      rcases le_total (φ i) (ψ i) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono h))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono h))
    exact (sub_le_self _ (mul_nonneg hg hc)).trans (matrix_quadratic_le M (φ - ψ))
  have hf : Continuous (fun t x => √2 * w x t) :=
    continuous_pi fun x => continuous_const.mul (hw x)
  obtain ⟨u, ⟨hu₀, hu⟩, huniq⟩ := forcedEquationExistsUnique X _ hdis _ hf u₀
  refine ⟨u, ⟨hu₀, ⟨fun x => (continuous_apply x).comp hu.continuous, ?_, ?_⟩⟩, ?_⟩
  · intro x T
    have hc (y : X) : Continuous (fun s : ℝ => A x y * u s.toNNReal y) :=
      continuous_const.mul ((continuous_apply y).comp (hu.continuous.comp continuous_real_toNNReal))
    simp_rw [tsum_fintype]
    rw [lintegral_finsetSum _ (fun y _ => (hc y).enorm.measurable)]
    exact ENNReal.sum_lt_top.mpr fun y _ =>
      ((hc y).continuousOn.integrableOn_compact isCompact_Icc).hasFiniteIntegral
  · intro t x
    simpa only [hw0 x, mul_zero, sub_zero] using hu.integral_eq t x
  · rintro v ⟨hv₀, hv⟩
    exact huniq v ⟨hv₀, isForcedPath_of_isLangevinPath hw0 hv⟩

end Phi44Eps.Proofs
