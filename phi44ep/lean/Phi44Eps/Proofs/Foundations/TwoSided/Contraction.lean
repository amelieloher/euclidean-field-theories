module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two solutions with the same noise approach each other

Paper `paper/phi44eps.tex`, line 8398: "two solutions with the same Brownian motion approach each other". Let `∂²U = D⁻¹ - G` with `0 ≤ D G ≤ Pbar` and row sums of `Pbar` of at most `q < 1`. The map `F(φ) = φ - D ∂U(φ)`
has the derivative `D G(φ)`, so it is Lipschitz with the constant `q` in the maximum norm. The difference `δ` of two solutions solves `(eᵗ δ)' = eᵗ (F(u) - F(v))`, and Grönwall's inequality gives
`‖δ(t)‖ ≤ e^{-(1-q)t} ‖δ(0)‖` (`exists_contraction`). Only the increments of the noise up to the time `t` enter: this also shows that the solution at `t` does not depend on the later noise.
-/

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.TwoSided

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem hessian_symm {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (φ : X → ℝ) (x y : X) : spinHessian U φ x y = spinHessian U φ y x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ U) φ := (hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero φ
  have h (a b : X) : spinHessian U φ a b = fderiv ℝ (fderiv ℝ U) φ (Pi.single a 1) (Pi.single b 1) := by
    simp only [spinHessian, spinGradient]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hU.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem gradient_contDiff {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (y : X) : ContDiff ℝ 1 fun φ => spinGradient U φ y :=
  (hU.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)

private theorem fderiv_gradient {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (φ d : X → ℝ) (y : X) :
    fderiv ℝ (fun ψ => spinGradient U ψ y) φ d = (spinHessian U φ *ᵥ d) y := by
  let L := fderiv ℝ (fun ψ => spinGradient U ψ y) φ
  have hd : (∑ x : X, d x • Pi.single x (1 : ℝ)) = d := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  change L d = _
  conv_lhs => rw [← hd]
  rw [map_sum, Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eq_mul, hessian_symm hU φ y x, mul_comm]
  rfl

public theorem continuous_drift (B : Matrix X X ℝ) {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) : Continuous (diffusionDrift B U) := by
  have hg : Continuous (spinGradient U) := continuous_pi fun y => (gradient_contDiff hU y).continuous
  unfold diffusionDrift
  fun_prop

/-- `φ ↦ φ - D ∂U(φ)` is a contraction in the maximum norm. -/
private theorem exists_lipschitz {B D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hD : Bᵀ * B = D) (h : IsPositivePerturbation D Pbar G U) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ φ ψ, ‖(φ + diffusionDrift B U φ) - (ψ + diffusionDrift B U ψ)‖ ≤ q * ‖φ - ψ‖ := by
  obtain ⟨q₀, hq₀, hrow⟩ := h.row_sum
  have hU := h.energy.contDiff
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 h.posDef.det_pos.ne'
  refine ⟨max q₀ 0, le_max_right _ _, max_lt hq₀ one_pos, fun φ ψ => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))).2 fun x => ?_
  let F : (X → ℝ) → ℝ := fun φ => φ x - ∑ y, D x y * spinGradient U φ y
  have hF (φ : X → ℝ) : (φ + diffusionDrift B U φ) x = F φ := by
    simp only [F, diffusionDrift, hD, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_apply_eq_sum, sub_eq_add_neg]
  have hg (y : X) : Differentiable ℝ fun φ => spinGradient U φ y := (gradient_contDiff hU y).differentiable one_ne_zero
  have hd : Differentiable ℝ F := by
    simp only [F]
    fun_prop
  have hder (φ d : X → ℝ) : fderiv ℝ F φ d = ((D * G φ) *ᵥ d) x := by
    have h1 : HasFDerivAt F (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x - ∑ y, D x y • fderiv ℝ (fun ψ => spinGradient U ψ y) φ) φ :=
      (hasFDerivAt_apply x φ).sub (HasFDerivAt.fun_sum fun y _ => (hg y φ).hasFDerivAt.const_mul (D x y))
    have h2 : D * G φ = 1 - D * spinHessian U φ := by
      rw [h.hessian φ, mul_sub, Matrix.mul_nonsing_inv D hDu, sub_sub_cancel]
    rw [h1.fderiv, h2, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, _root_.sub_apply, _root_.sum_apply]
    simp only [_root_.smul_apply, fderiv_gradient hU, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
    rw [Matrix.mulVec_apply_eq_sum D]
  have hb (φ : X → ℝ) : ‖fderiv ℝ F φ‖ ≤ max q₀ 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun d => ?_
    rw [hder, Matrix.mulVec_apply_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ y, Pbar x y * ‖d‖ := Finset.sum_le_sum fun y _ => by
        rw [norm_mul, Real.norm_of_nonneg (h.nonneg φ x y)]
        exact mul_le_mul (h.le φ x y) (norm_le_pi_norm d y) (norm_nonneg _) ((h.nonneg φ x y).trans (h.le φ x y))
      _ = (∑ y, Pbar x y) * ‖d‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hrow x).trans (le_max_left _ _)) (norm_nonneg _)
  rw [Pi.sub_apply, hF, hF]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => hb z) (mem_univ ψ) (mem_univ φ)

/-- Two solutions whose noises have the same increments up to the time `T` approach each other at an exponential rate. -/
public theorem exists_contraction {B D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hD : Bᵀ * B = D) (h : IsPositivePerturbation D Pbar G U) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w₁ w₂ : X → ℝ≥0 → ℝ) (u v : ℝ≥0 → X → ℝ) (T : ℝ≥0), IsDiffusionPath B U w₁ u → IsDiffusionPath B U w₂ v →
      (∀ t ≤ T, ∀ x, w₁ x t - w₁ x 0 = w₂ x t - w₂ x 0) → ‖u T - v T‖ ≤ Real.exp (-c * T) * ‖u 0 - v 0‖ := by
  obtain ⟨q, hq0, hq1, hq⟩ := exists_lipschitz hD h
  refine ⟨1 - q, sub_pos.2 hq1, fun w₁ w₂ u v T hu hv hw => ?_⟩
  have hb := continuous_drift B h.energy.contDiff
  let gu : ℝ → X → ℝ := fun s => diffusionDrift B U (u s.toNNReal)
  let gv : ℝ → X → ℝ := fun s => diffusionDrift B U (v s.toNNReal)
  have hgu : Continuous gu := hb.comp (hu.continuous.comp continuous_real_toNNReal)
  have hgv : Continuous gv := hb.comp (hv.continuous.comp continuous_real_toNNReal)
  have hg : Continuous fun s => gu s - gv s := hgu.sub hgv
  let δ : ℝ → X → ℝ := fun r => (u 0 - v 0) + ∫ s in (0 : ℝ)..r, (gu s - gv s)
  have hδ (r : ℝ) : HasDerivAt δ (gu r - gv r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  have hδe (t : ℝ≥0) (ht : t ≤ T) : δ t = u t - v t := by
    funext x
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) 0 t)
    simp only [ContinuousLinearMap.proj_apply, Pi.sub_apply] at h1
    have hx1 : Continuous fun s => gu s x := (continuous_apply x).comp hgu
    have hx2 : Continuous fun s => gv s x := (continuous_apply x).comp hgv
    rw [intervalIntegral.integral_sub (hx1.intervalIntegrable _ _) (hx2.intervalIntegrable _ _)] at h1
    have h2 := hu.integral_eq t x
    have h3 := hv.integral_eq t x
    have h4 : (√2 • (Bᵀ *ᵥ fun y => w₁ y t)) x - (√2 • (Bᵀ *ᵥ fun y => w₁ y 0)) x = (√2 • (Bᵀ *ᵥ fun y => w₂ y t)) x - (√2 • (Bᵀ *ᵥ fun y => w₂ y 0)) x := by
      rw [← Pi.sub_apply, ← Pi.sub_apply, ← smul_sub, ← smul_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
      have h5 : (fun y => w₁ y t) - (fun y => w₁ y 0) = (fun y => w₂ y t) - fun y => w₂ y 0 := funext fun y => hw t ht y
      rw [h5]
    simp only [δ, Pi.add_apply, Pi.sub_apply]
    rw [← h1, h2, h3]
    simp only [gu, gv]
    linarith only [h4]
  let E : ℝ → X → ℝ := fun r => Real.exp r • δ r
  have hE (r : ℝ) : HasDerivAt E (Real.exp r • (gu r - gv r) + Real.exp r • δ r) r := (Real.hasDerivAt_exp r).smul (hδ r)
  have h0 : δ 0 = u 0 - v 0 := by simp [δ]
  have hmain := norm_le_gronwallBound_of_norm_deriv_right_le (f := E) (δ := ‖u 0 - v 0‖) (K := q) (ε := 0) (a := 0) (b := T)
    (fun r _ => (hE r).continuousAt.continuousWithinAt) (fun r _ => (hE r).hasDerivWithinAt) (by simp [E, h0]) (fun r hr => ?_) T ⟨T.2, le_rfl⟩
  · rw [gronwallBound_ε0, sub_zero] at hmain
    simp only [E, norm_smul, Real.norm_eq_abs, Real.abs_exp] at hmain
    rw [hδe T le_rfl] at hmain
    have e : Real.exp (-(1 - q) * T) = Real.exp (q * T) * (Real.exp T)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    calc
      _ = (Real.exp T * ‖u T - v T‖) * (Real.exp T)⁻¹ := by field_simp
      _ ≤ (‖u 0 - v 0‖ * Real.exp (q * T)) * (Real.exp T)⁻¹ := mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = _ := by ring
  · have e := hδe r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2.le)
    rw [Real.coe_toNNReal r hr.1] at e
    rw [← smul_add, add_zero]
    simp only [E, norm_smul]
    rw [e, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := hq (u r.toNNReal) (v r.toNNReal)
    have h2 : gu r - gv r + (u r.toNNReal - v r.toNNReal) = u r.toNNReal + diffusionDrift B U (u r.toNNReal) - (v r.toNNReal + diffusionDrift B U (v r.toNNReal)) := by
      simp only [gu, gv]
      abel
    rwa [h2]

end Phi44Eps.Proofs.TwoSided
