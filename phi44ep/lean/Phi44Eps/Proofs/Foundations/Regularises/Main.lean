module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Main
import Phi44Eps.Proofs.Foundations.DiffusionGradient.TimeDerivative
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Regularises.Interpolation
import Phi44Eps.Proofs.Foundations.Regularises.Tangent
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# The semigroup of a diffusion regularises

`DiffusionRegularises.Stmt` (background for paper `paper/phi44eps.tex`, e.obs.gradient and the lines after it, 6588–6606).
* The gradient bound `|B ∂P_t f| ≤ e^{Kt} P_t |B ∂f|` follows from the formula for the gradient and the bound for the tangent flow.
* For bounded `f` and a bounded `g ≥ 0` the derivative of `∫ P_a g (P_{t-a} f)² dμ` in `a` is `2 ∫ g P_a |B ∂P_{t-a} f|² dμ`. By the gradient
  bound, `P_a P_{t-a} f = P_t f` and `(P_a F)² ≤ P_a F²` it is at least `2 e^{-2Ka} ∫ g |B ∂P_t f|² dμ`. We integrate over `a ∈ [0,t]`.
* Since `g` is arbitrary, the second bound holds at every point. For unbounded `f` it is applied to `n sin(f/n)`.
-/

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped NNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace Regularises

open Reversible _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ} {K : ℝ}

/-- `|B ∂P_t f| ≤ e^{Kt} P_t |B ∂f|`. -/
private theorem gradient_bound (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hK : HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U)
    (hΦ : IsDiffusionFlow B U W Φ P) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (t : ℝ≥0) (u : X → ℝ) :
    √(gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u) ≤ Real.exp (K * t) * flowAverage Φ P t (fun v => √(gradForm B f f v)) u := by
  let D : X → ℝ := B *ᵥ spinGradient (flowAverage Φ P t f) u
  let ξ : EuclideanSpace ℝ X := WithLp.toLp 2 D
  let J : Ω → (X → ℝ) →L[ℝ] X → ℝ := fun ω => fderiv ℝ (fun v => Φ ω v t) u
  have hgrad := ((diffusionGradient X B U hB hU Ω P W Φ hΦ).2 f hf).2.1 t u
  have hi : Integrable (fun ω => √(gradForm B f f (Φ ω u t))) P :=
    integrable_flow hB hU hΦ (growth_sqrt (growth_gradForm B hf hf)) (continuous_gradForm B hf.contDiff hf.contDiff).sqrt t u
  have hsum (ω : Ω) : ∑ y, (∑ x, spinGradient f (Φ ω u t) x * J ω (Pi.single y 1) x) * pull B ξ y = spinGradient f (Φ ω u t) ⬝ᵥ J ω (pull B ξ) := by
    have hv : (∑ y : X, pull B ξ y • Pi.single y (1 : ℝ)) = pull B ξ := by
      simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
    conv_rhs => rw [← hv]
    simp only [map_sum, map_smul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hterm (y : X) := (hgrad y).1.mul_const (pull B ξ y)
  have hξ : ‖ξ‖ * ‖ξ‖ = ∫ ω, spinGradient f (Φ ω u t) ⬝ᵥ J ω (pull B ξ) ∂P := by
    have h1 : ‖ξ‖ * ‖ξ‖ = spinGradient (flowAverage Φ P t f) u ⬝ᵥ pull B ξ := by
      rw [← real_inner_self_eq_norm_mul_norm, inner_toLp_toLp, pull_apply, Matrix.dotProduct_mulVec (spinGradient _ u), Matrix.vecMul_transpose]
    rw [h1, dotProduct]
    simp only [(hgrad _).2, ← integral_mul_const]
    rw [← integral_finsetSum _ fun y _ => hterm y]
    exact integral_congr_ae (ae_of_all _ hsum)
  have hint : Integrable (fun ω => spinGradient f (Φ ω u t) ⬝ᵥ J ω (pull B ξ)) P :=
    (integrable_finsetSum _ fun y _ => hterm y).congr (ae_of_all _ hsum)
  have hle : ‖ξ‖ * ‖ξ‖ ≤ Real.exp (K * t) * flowAverage Φ P t (fun v => √(gradForm B f f v)) u * ‖ξ‖ := by
    rw [hξ, flowAverage, ← integral_const_mul, ← integral_mul_const]
    refine integral_mono_ae hint ((hi.const_mul _).mul_const _) ?_
    filter_upwards [ae_continuous_noise hΦ.noise, hΦ.solution] with ω hω hs
    exact dotProduct_tangent_le hB hU hK hω hs t u _ ξ
  change √(D ⬝ᵥ D) ≤ _
  rw [← norm_toLp_eq]
  change ‖ξ‖ ≤ _
  rcases (norm_nonneg ξ).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (Real.exp_pos _).le (flowAverage_nonneg (fun v => Real.sqrt_nonneg _) t u)
  · exact le_of_mul_le_mul_right hle h0

/-- `e^{-2Ka} |B ∂P_{a+s} f|² ≤ P_a |B ∂P_s f|²`. -/
private theorem gradient_sq_bound (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hK : HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U)
    (hΦ : IsDiffusionFlow B U W Φ P) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (a s : ℝ≥0) (u : X → ℝ) :
    Real.exp (-2 * K * a) * gradForm B (flowAverage Φ P (a + s) f) (flowAverage Φ P (a + s) f) u ≤
      flowAverage Φ P a (gradForm B (flowAverage Φ P s f) (flowAverage Φ P s f)) u := by
  have hP := isPolyC1_flowAverage hB hU hΦ hf s
  have h1 := gradient_bound hB hU hK hΦ hP a u
  rw [flowAverage_add hB hU hΦ hf] at h1
  have h2 := sq_flowAverage_le hB hU hΦ (growth_sqrt (growth_gradForm B hP hP)) (continuous_gradForm B hP.contDiff hP.contDiff).sqrt a u
  simp only [Real.sq_sqrt (gradForm_self_nonneg B _ _)] at h2
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (gradForm_self_nonneg B _ _), mul_pow] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have h5 : Real.exp (-2 * K * a) * Real.exp (K * a) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, h5, one_mul]

/-- The second bound for bounded `f`, integrated against `g`. -/
private theorem integrated_bound (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hK : HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U)
    (hΦ : IsDiffusionFlow B U W Φ P) {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hg : IsPolyC1 g) {C D : ℝ} (hgC : ∀ u, |g u| ≤ C) (hfD : ∀ u, |f u| ≤ D)
    (hg0 : ∀ u, 0 ≤ g u) (t : ℝ≥0) :
    2 * (∫ a in (0 : ℝ)..t, Real.exp (-2 * K * a)) * ∫ u, g u * gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u ∂gibbsMeasure U ≤
      ∫ u, g u * flowAverage Φ P t (fun u => f u ^ 2) u ∂gibbsMeasure U := by
  let V : ℝ := ∫ u, g u * gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u ∂gibbsMeasure U
  let φ : ℝ → ℝ := fun b => ∫ u, flowAverage Φ P b.toNNReal g u * flowAverage Φ P (t - b).toNNReal f u ^ 2 ∂gibbsMeasure U
  let I : ℝ → ℝ := fun b => ∫ a in (0 : ℝ)..b, Real.exp (-2 * K * a)
  have hexp : Continuous fun a : ℝ => Real.exp (-2 * K * a) := by fun_prop
  have hI (b : ℝ) : HasDerivAt I (Real.exp (-2 * K * b)) b := hexp.integral_hasStrictDerivAt 0 b |>.hasDerivAt
  have hφc : Continuous φ := continuous_interpolation hB hU hΦ hf hg hgC hfD t
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun b => (hI b).continuousAt
  have hmono : MonotoneOn (fun b => φ b - 2 * V * I b) (Icc 0 (t : ℝ)) := by
    have hd (b : ℝ) (hb : b ∈ interior (Icc 0 (t : ℝ))) := by
      rw [interior_Icc] at hb
      exact (hasDerivAt_interpolation hB hU hΦ hf hg hgC hfD hb.1 hb.2).sub ((hI b).const_mul (2 * V))
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hφc.sub (continuous_const.mul hIc)).continuousOn
      (fun b hb => (hd b hb).differentiableAt.differentiableWithinAt) fun b hb => ?_
    refine le_of_le_of_eq ?_ (hd b hb).deriv.symm
    rw [interior_Icc] at hb
    have hP := isPolyC1_flowAverage hB hU hΦ hf (t - b).toNNReal
    have hPt := isPolyC1_flowAverage hB hU hΦ hf t
    have hQ := growth_gradForm B hP hP
    have hQc := continuous_gradForm B hP.contDiff hP.contDiff
    have e : b.toNNReal + (t - b).toNNReal = t := by
      rw [← Real.toNNReal_add hb.1.le (sub_nonneg.2 hb.2.le), add_sub_cancel, Real.toNNReal_coe]
    rw [← integral_mul_flowAverage hB hU hΦ hQ hQc hg.growth hg.contDiff.continuous]
    have h1 : Real.exp (-2 * K * b) * V ≤ ∫ u, g u * flowAverage Φ P b.toNNReal (gradForm B (flowAverage Φ P (t - b).toNNReal f)
        (flowAverage Φ P (t - b).toNNReal f)) u ∂gibbsMeasure U := by
      rw [← integral_const_mul]
      refine integral_mono ((integrable_gibbs hU (growth_mul hg.growth (growth_gradForm B hPt hPt))
        (hg.contDiff.continuous.mul (continuous_gradForm B hPt.contDiff hPt.contDiff))).const_mul _)
        ((memLp_gibbs hU hg.growth hg.contDiff.continuous).integrable_mul (memLp_flowAverage hB hU hΦ hQ hQc _)) fun u => ?_
      have h := gradient_sq_bound hB hU hK hΦ hf b.toNNReal (t - b).toNNReal u
      rw [e, Real.coe_toNNReal b hb.1.le] at h
      have h' := mul_le_mul_of_nonneg_left h (hg0 u)
      beta_reduce
      linarith only [h']
    linarith only [h1]
  have h := hmono (left_mem_Icc.2 t.2) (right_mem_Icc.2 t.2) t.2
  have h0 : 0 ≤ φ 0 := integral_nonneg fun u => mul_nonneg (flowAverage_nonneg hg0 _ u) (sq_nonneg _)
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have h1 : φ t = ∫ u, g u * flowAverage Φ P t (fun u => f u ^ 2) u ∂gibbsMeasure U := by
    have hf2 := isPolyC1_sq hf
    rw [integral_mul_flowAverage hB hU hΦ hf2.growth hf2.contDiff.continuous hg.growth hg.contDiff.continuous]
    simp only [φ, sub_self, Real.toNNReal_zero, Real.toNNReal_coe, flowAverage_zero hΦ]
  beta_reduce at h
  rw [hI0, h1] at h
  change 2 * I t * V ≤ _
  linarith only [h, h0]

/-- A continuous function is nonnegative if its integrals against nonnegative bump functions are. -/
private theorem nonneg_of_integral (hU : IsGibbsEnergy U) {E : (X → ℝ) → ℝ} (hE : Continuous E)
    (h : ∀ g : (X → ℝ) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → (∀ u, 0 ≤ g u) → 0 ≤ ∫ u, g u * E u ∂gibbsMeasure U) (u : X → ℝ) : 0 ≤ E u := by
  have hprob := hU.isProbabilityMeasure
  have instRegularisesMainOpenPos := isOpenPosMeasure_gibbs hU.contDiff.continuous
  by_contra hu
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 (isOpen_lt hE continuous_const) u (not_le.1 hu)
  let ψ : ContDiffBump u := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hψ : ContDiff ℝ 1 (ψ : (X → ℝ) → ℝ) := ψ.contDiff
  have h0 (v : X → ℝ) : 0 ≤ ψ v * -E v := by
    by_cases hv : v ∈ Metric.ball u r
    · exact mul_nonneg ψ.nonneg (neg_nonneg.2 (le_of_lt (hrE hv)))
    · rw [ψ.zero_of_le_dist (not_lt.1 hv), zero_mul]
  have hpos : 0 < ∫ v, ψ v * -E v ∂gibbsMeasure U := by
    refine (hψ.continuous.mul hE.neg).integral_pos_of_hasCompactSupport_nonneg_nonzero ψ.hasCompactSupport.mul_right h0 (x := u) ?_
    rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le), one_mul]
    exact neg_ne_zero.2 (ne_of_lt (not_le.1 hu))
  simp only [mul_neg, integral_neg] at hpos
  linarith only [hpos, h ψ hψ ψ.hasCompactSupport fun _ => ψ.nonneg]

/-- The second bound for bounded `f`. -/
private theorem bounded_bound (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hK : HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U)
    (hΦ : IsDiffusionFlow B U W Φ P) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) {D : ℝ} (hfD : ∀ u, |f u| ≤ D) (t : ℝ≥0) (u : X → ℝ) :
    2 * (∫ a in (0 : ℝ)..t, Real.exp (-2 * K * a)) * gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u ≤
      flowAverage Φ P t (fun u => f u ^ 2) u := by
  let c : ℝ := 2 * ∫ a in (0 : ℝ)..t, Real.exp (-2 * K * a)
  have hPt := isPolyC1_flowAverage hB hU hΦ hf t
  have hP2 := isPolyC1_flowAverage hB hU hΦ (isPolyC1_sq hf) t
  have hQ := growth_gradForm B hPt hPt
  have hQc := continuous_gradForm B hPt.contDiff hPt.contDiff
  refine sub_nonneg.1 (nonneg_of_integral hU (E := fun u => flowAverage Φ P t (fun u => f u ^ 2) u - c * gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u)
    (hP2.contDiff.continuous.sub (continuous_const.mul hQc)) (fun g hg hgc hg0 => ?_) u)
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hgp := isPolyC1_of_compact hg hgc
  have h := integrated_bound hB hU hK hΦ hf hgp hC hfD hg0 t
  have i1 := integrable_gibbs hU (growth_mul hgp.growth hP2.growth) (hg.continuous.mul hP2.contDiff.continuous)
  have i2 := (integrable_gibbs hU (growth_mul hgp.growth hQ) (hg.continuous.mul hQc)).const_mul c
  have e : (fun u => g u * (flowAverage Φ P t (fun u => f u ^ 2) u - c * gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u)) = fun u =>
      g u * flowAverage Φ P t (fun u => f u ^ 2) u - c * (g u * gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u) := by
    funext u
    ring
  rw [e, integral_sub i1 i2, integral_const_mul]
  exact sub_nonneg.2 h

/-! ### Unbounded functions -/

/-- `n sin(f/n)`. -/
private noncomputable def cut (n : ℕ) (f : (X → ℝ) → ℝ) (u : X → ℝ) : ℝ := (n + 1 : ℝ) * Real.sin ((n + 1 : ℝ)⁻¹ * f u)

omit [Fintype X] [DecidableEq X] in
private theorem abs_cut_le (n : ℕ) (f : (X → ℝ) → ℝ) (u : X → ℝ) : |cut n f u| ≤ |f u| ∧ |cut n f u| ≤ n + 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [cut, abs_mul, abs_of_pos hn]
  constructor
  · refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hn.le).trans_eq ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hn), mul_inv_cancel_left₀ hn.ne']
  · exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hn.le).trans_eq (mul_one _)

private theorem spinGradient_cut (n : ℕ) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (u : X → ℝ) :
    spinGradient (cut n f) u = Real.cos ((n + 1 : ℝ)⁻¹ * f u) • spinGradient f u := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := (((hf.contDiff.differentiable one_ne_zero u).hasFDerivAt.const_mul ((n + 1 : ℝ)⁻¹)).sin).const_mul (n + 1 : ℝ)
  funext x
  simp only [spinGradient]
  rw [show cut n f = fun u => (n + 1 : ℝ) * Real.sin ((n + 1 : ℝ)⁻¹ * f u) from rfl, h.fderiv]
  change (n + 1 : ℝ) * (Real.cos ((n + 1 : ℝ)⁻¹ * f u) * ((n + 1 : ℝ)⁻¹ * fderiv ℝ f u (Pi.single x 1))) = Real.cos ((n + 1 : ℝ)⁻¹ * f u) * fderiv ℝ f u (Pi.single x 1)
  field_simp

private theorem isPolyC1_cut (n : ℕ) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) : IsPolyC1 (cut n f) := by
  refine ⟨contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hf.contDiff)), growth_mono hf.growth 1 fun u => ?_,
    growth_mono hf.growth_gradient 1 fun u => ?_⟩
  · rw [one_mul]
    exact (abs_cut_le n f u).1
  · rw [spinGradient_cut n hf, norm_smul]
    exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)

/-- `∂P_t (n sin(f/n)) → ∂P_t f` at every point. -/
private theorem tendsto_gradient_cut (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f)
    (t : ℝ≥0) (u : X → ℝ) : Tendsto (fun n => spinGradient (flowAverage Φ P t (cut n f)) u) atTop (𝓝 (spinGradient (flowAverage Φ P t f) u)) := by
  have hgrad {h : (X → ℝ) → ℝ} (hh : IsPolyC1 h) := ((diffusionGradient X B U hB hU Ω P W Φ hΦ).2 h hh).2.1 t u
  refine tendsto_pi_nhds.2 fun y => ?_
  rw [(hgrad hf y).2]
  simp only [fun n => (hgrad (isPolyC1_cut n hf) y).2]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hgrad (isPolyC1_cut n hf) y).1.aestronglyMeasurable) (hgrad hf y).1.norm
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  all_goals simp only [spinGradient_cut _ hf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := (Real.continuous_cos.tendsto _).comp (h1.mul_const (f (Φ ω u t)))
    rw [zero_mul, Real.cos_zero] at h2
    simpa only [one_mul, Function.comp_apply] using h2.mul_const (∑ x, spinGradient f (Φ ω u t) x * fderiv ℝ (fun v => Φ ω v t) u (Pi.single y 1) x)

private theorem second_bound (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hK : HessianBoundedBelow (-K • (Bᵀ * B)⁻¹) U)
    (hΦ : IsDiffusionFlow B U W Φ P) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (t : ℝ≥0) (u : X → ℝ) :
    2 * (∫ a in (0 : ℝ)..t, Real.exp (-2 * K * a)) * gradForm B (flowAverage Φ P t f) (flowAverage Φ P t f) u ≤
      flowAverage Φ P t (fun u => f u ^ 2) u := by
  have hc : Continuous fun a : X → ℝ => (B *ᵥ a) ⬝ᵥ (B *ᵥ a) :=
    (continuous_const.matrix_mulVec continuous_id).dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hlim := ((hc.tendsto _).comp (tendsto_gradient_cut hB hU hΦ hf t u)).const_mul (2 * ∫ a in (0 : ℝ)..t, Real.exp (-2 * K * a))
  refine le_of_tendsto' hlim fun n => ?_
  have hn := isPolyC1_cut n hf
  refine (bounded_bound hB hU hK hΦ hn (fun u => (abs_cut_le n f u).2) t u).trans ?_
  have i {h : (X → ℝ) → ℝ} (hh : IsPolyC1 h) := integrable_flow hB hU hΦ (isPolyC1_sq hh).growth (isPolyC1_sq hh).contDiff.continuous t u
  exact integral_mono (i hn) (i hf) fun ω => sq_le_sq.2 (abs_cut_le n f _).1

end Regularises

/-- **The semigroup regularises.** -/
public theorem diffusionRegularises : Phi44Eps.DiffusionRegularises.Stmt := by
  intro X _ _ B U K hB hU hK Ω _ P _ W Φ hΦ f hf t u
  exact ⟨Regularises.gradient_bound hB hU hK hΦ hf t u, Regularises.second_bound hB hU hK hΦ hf t u⟩

end Phi44Eps.Proofs
