module

public import Phi44.Proofs.S7b.Transfer.Scalar
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7b.Transfer.Classical
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
A scalar maximum principle for the one-site transfer bound at paper line 3861.
Test the subsolution against the square of a cutoff times the smooth
truncation `t * expNegInvGlue t`. Completing the square bounds the
cutoff error by the derivative of the cutoff squared times `w²`.
The dilated cutoffs are adapted from `Phi44.Proofs.S7b.HsInv.Cutoff`.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs.TransferRegularity

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def centeredBump (X : Type*) [Fintype X] :
    ContDiffBump (0 : X → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def scaledBump (X : Type*) [Fintype X] (n : ℕ) (y : X → ℝ) : ℝ :=
  centeredBump X (((n : ℝ) + 1)⁻¹ • y)

omit [DecidableEq X] in
private theorem smooth_scaledBump (n : ℕ) : ContDiff ℝ ∞ (scaledBump X n) :=
  (centeredBump X).contDiff.comp (contDiff_id.const_smul _)

omit [DecidableEq X] in
private theorem compact_scaledBump (n : ℕ) : HasCompactSupport (scaledBump X n) := by
  let r : ℝ := n + 1
  have hr : r ≠ 0 := by positivity
  let e : (X → ℝ) ≃L[ℝ] (X → ℝ) := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r⁻¹ (inv_ne_zero hr))
  exact (centeredBump X).hasCompactSupport.comp_homeomorph e.toHomeomorph

private theorem scaledBump_deriv_bound :
    ∃ B : X → ℝ, (∀ x, 0 ≤ B x) ∧ ∀ n y x,
      |sitePartial x (scaledBump X n) y| ≤ ((n : ℝ) + 1)⁻¹ * B x := by
  have h (x : X) : ∃ C : ℝ, ∀ y, ‖sitePartial x (centeredBump X) y‖ ≤ C :=
    (contDiff_sitePartial x (centeredBump X).contDiff).continuous.bounded_above_of_compact_support
      (compact_sitePartial x (centeredBump X).hasCompactSupport)
  choose B hB using h
  refine ⟨B, fun x => (norm_nonneg _).trans (hB x 0), ?_⟩
  intro n y x
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  let L : (X → ℝ) →L[ℝ] (X → ℝ) := r • ContinuousLinearMap.id ℝ _
  have hr : 0 ≤ r := by positivity
  have he : sitePartial x (scaledBump X n) y = r * sitePartial x (centeredBump X) (L y) := by
    change fderiv ℝ ((centeredBump X : (X → ℝ) → ℝ) ∘ L) y (Pi.single x 1) = _
    have hb : ContDiff ℝ ∞ (centeredBump X : (X → ℝ) → ℝ) := (centeredBump X).contDiff
    rw [fderiv_comp _ (hb.differentiable (by simp) _) L.differentiableAt,
      ContinuousLinearMap.comp_apply, L.fderiv]
    change fderiv ℝ (centeredBump X : (X → ℝ) → ℝ) (L y) (r • Pi.single x 1) = _
    rw [map_smul]
    rfl
  rw [he, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hB x (L y)) hr

omit [DecidableEq X] in
private theorem scaledBump_eventually_one (z : X → ℝ) :
    ∀ᶠ n in atTop, scaledBump X n z = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (centeredBump X).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  change ((n : ℝ) + 1)⁻¹ * ‖z‖ ≤ 1
  rw [← div_eq_inv_mul, div_le_one (by positivity)]
  exact hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))

private theorem glue_le_one (t : ℝ) : expNegInvGlue t ≤ 1 := by
  by_cases ht : 0 < t
  · rw [expNegInvGlue, ite_eq_right ht.not_ge, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (inv_nonneg.mpr ht.le)
  · rw [expNegInvGlue.zero_of_nonpos (le_of_not_gt ht)]
    exact zero_le_one

private theorem mul_deriv_glue_nonneg (t : ℝ) : 0 ≤ t * deriv expNegInvGlue t := by
  by_cases ht : 0 ≤ t
  · exact mul_nonneg ht expNegInvGlue.monotone.deriv_nonneg
  · have hloc : expNegInvGlue =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge ht)] with r hr
      exact expNegInvGlue.zero_of_nonpos hr.le
    rw [hloc.deriv_eq, deriv_const, mul_zero]

private theorem partial_glue {w : (X → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (x : X) (z : X → ℝ) :
    sitePartial x (fun y => expNegInvGlue (w y)) z =
      deriv expNegInvGlue (w z) * sitePartial x w z := by
  have hglue : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hd := (hglue.differentiable (by simp) (w z)).hasDerivAt
  have he := (hd.comp_hasFDerivAt z (hw.differentiable (by simp) z).hasFDerivAt).fderiv
  unfold sitePartial
  change fderiv ℝ (expNegInvGlue ∘ w) z (Pi.single x 1) = _
  rw [he]
  rfl

/-- A square-integrable smooth subsolution with strictly positive zeroth-order
coefficient is nonpositive. -/
public theorem scalar_subsolution_nonpos {W a w : (X → ℝ) → ℝ} {c : ℝ}
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ ∞ W) (ha : Continuous a) (hc : 0 < c)
    (hac : ∀ z, c ≤ a z) (hw : ContDiff ℝ ∞ w) (hL : MemLp w 2 (gibbsLaw W))
    (hsub : ∀ z, scalarGenerator W w z + a z * w z ≤ 0) : ∀ z, w z ≤ 0 := by
  let hP := hD.isProbabilityMeasure
  let μ := gibbsLaw W
  let χ := scaledBump X
  let q (z : X → ℝ) := expNegInvGlue (w z)
  let S (z : X → ℝ) := w z ^ 2 * q z
  have hq : ContDiff ℝ ∞ q := expNegInvGlue.contDiff.comp hw
  have hq₀ (z : X → ℝ) : 0 ≤ q z := expNegInvGlue.nonneg _
  have hq₁ (z : X → ℝ) : q z ≤ 1 := glue_le_one _
  have hS₀ (z : X → ℝ) : 0 ≤ S z := mul_nonneg (sq_nonneg _) (hq₀ z)
  have hSq : Integrable (fun z => w z ^ 2) μ :=
    (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  have hS : Integrable S μ := hSq.mono' ((hw.continuous.pow 2).mul hq.continuous).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS₀ z)]
      exact mul_le_of_le_one_right (sq_nonneg _) (hq₁ z))
  obtain ⟨B, _, hB⟩ := scaledBump_deriv_bound (X := X)
  let A (n : ℕ) := ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ x, B x ^ 2
  have htest (n : ℕ) : c * (∫ z, χ n z ^ 2 * S z ∂μ) ≤ A n * ∫ z, w z ^ 2 ∂μ := by
    let ψ (z : X → ℝ) := (χ n z * χ n z) * (w z * q z)
    have hχ := smooth_scaledBump (X := X) n
    have hcχ := compact_scaledBump (X := X) n
    have hψ : ContDiff ℝ ∞ ψ := (hχ.mul hχ).mul (hw.mul hq)
    have hcψ : HasCompactSupport ψ := hcχ.mul_right.mul_right
    have hψ₀ (z : X → ℝ) : 0 ≤ ψ z := by
      by_cases hz : 0 ≤ w z
      · exact mul_nonneg (mul_self_nonneg _) (mul_nonneg hz (hq₀ z))
      · simp only [ψ, q, expNegInvGlue.zero_of_nonpos (le_of_not_ge hz), mul_zero, le_refl]
    have hDψ (x : X) (z : X → ℝ) : sitePartial x ψ z =
        (sitePartial x (χ n) z * χ n z + χ n z * sitePartial x (χ n) z) * (w z * q z) +
          (χ n z * χ n z) *
            (sitePartial x w z * q z + w z * (deriv expNegInvGlue (w z) * sitePartial x w z)) := by
      dsimp only [ψ]
      have hq' : sitePartial x q z = deriv expNegInvGlue (w z) * sitePartial x w z :=
        partial_glue hw x z
      rw [hs_sitePartial_mul (hχ.mul hχ) (hw.mul hq) x, hs_sitePartial_mul hχ hχ x,
        hs_sitePartial_mul hw hq x]
      dsimp only
      rw [hq']
    let E (z : X → ℝ) := (∑ x, sitePartial x w z * sitePartial x ψ z) + a z * w z * ψ z
    have hE₁ : Integrable (fun z => ∑ x, sitePartial x w z * sitePartial x ψ z) μ :=
      integrable_finsetSum _ fun x _ =>
        ((contDiff_sitePartial x hw).continuous.mul (contDiff_sitePartial x hψ).continuous)
          |>.integrable_of_hasCompactSupport (compact_sitePartial x hcψ).mul_left
    have hE₂ : Integrable (fun z => a z * w z * ψ z) μ :=
      ((ha.mul hw.continuous).mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left
    have hP₁ : Integrable (fun z => ψ z * scalarGenerator W w z) μ :=
      (hψ.continuous.mul (scalarGenerator_continuous hW hw))
        |>.integrable_of_hasCompactSupport hcψ.mul_right
    have hE : Integrable E μ := hE₁.add hE₂
    have hE₀ : (∫ z, E z ∂μ) ≤ 0 := by
      dsimp only [E]
      rw [integral_add hE₁ hE₂, ← scalarGenerator_pair hP hW hw hψ hcψ,
        ← integral_add hP₁ hE₂]
      apply integral_nonpos
      intro z
      calc
        _ = ψ z * (scalarGenerator W w z + a z * w z) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hψ₀ z) (hsub z)
    have hpoint (z : X → ℝ) (x : X) :
        -(sitePartial x (χ n) z ^ 2 * w z ^ 2) ≤ sitePartial x w z * sitePartial x ψ z := by
      rw [hDψ]
      have h₁ := mul_nonneg (hq₀ z)
        (sq_nonneg (χ n z * sitePartial x w z + sitePartial x (χ n) z * w z))
      have h₂ := mul_nonneg (mul_deriv_glue_nonneg (w z))
        (sq_nonneg (χ n z * sitePartial x w z))
      have h₃ := mul_nonneg (sub_nonneg.mpr (hq₁ z))
        (sq_nonneg (sitePartial x (χ n) z * w z))
      nlinarith only [h₁, h₂, h₃]
    have hpot (z : X → ℝ) : c * (χ n z ^ 2 * S z) ≤ a z * w z * ψ z := by
      have hh := mul_le_mul_of_nonneg_right (hac z) (mul_nonneg (sq_nonneg (χ n z)) (hS₀ z))
      calc
        _ ≤ a z * (χ n z ^ 2 * S z) := hh
        _ = _ := by dsimp only [S, ψ]; ring
    have hbound (z : X → ℝ) (x : X) :
        sitePartial x (χ n) z ^ 2 * w z ^ 2 ≤
          (((n : ℝ) + 1)⁻¹ ^ 2 * B x ^ 2) * w z ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← mul_pow, ← sq_abs (sitePartial x (χ n) z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB n z x) 2
    have hlower (z : X → ℝ) : c * (χ n z ^ 2 * S z) - A n * w z ^ 2 ≤ E z := by
      have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint z x)
      have hb := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hbound z x)
      have hform : (∑ x, (((n : ℝ) + 1)⁻¹ ^ 2 * B x ^ 2) * w z ^ 2) =
          A n * w z ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hform] at hb
      rw [Finset.sum_neg_distrib] at hs
      dsimp only [E]
      have hp := hpot z
      linarith only [hs, hb, hp]
    have hχS : Integrable (fun z => χ n z ^ 2 * S z) μ := by
      have hχ₂ : HasCompactSupport (fun z => χ n z ^ 2) :=
        hcχ.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
      exact ((hχ.continuous.pow 2).mul ((hw.continuous.pow 2).mul hq.continuous))
        |>.integrable_of_hasCompactSupport hχ₂.mul_right
    have hi := (integral_mono ((hχS.const_mul c).sub (hSq.const_mul (A n))) hE hlower).trans hE₀
    change (∫ z, c * (χ n z ^ 2 * S z) - A n * w z ^ 2 ∂μ) ≤ 0 at hi
    rw [integral_sub (hχS.const_mul c) (hSq.const_mul (A n)),
      integral_const_mul, integral_const_mul] at hi
    exact sub_nonpos.mp hi
  have ht : Tendsto (fun n => ∫ z, χ n z ^ 2 * S z ∂μ) atTop (𝓝 (∫ z, S z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence S
    · exact fun n => (((smooth_scaledBump n).continuous.pow 2).aestronglyMeasurable.mul
          hS.aestronglyMeasurable)
    · exact hS
    · intro n
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hS₀ z))]
      exact mul_le_of_le_one_left (hS₀ z)
        (pow_le_one₀ ((centeredBump X).nonneg) ((centeredBump X).le_one))
    · exact ae_of_all _ fun z => tendsto_const_nhds.congr'
        ((scaledBump_eventually_one z).mono fun n hn => by simp [χ, hn])
  have hA : Tendsto A atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [A, Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      ((tendsto_inv_atTop_zero.comp hn).pow 2).mul_const (∑ x, B x ^ 2)
  have hz : Tendsto (fun n => A n * ∫ z, w z ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [zero_mul] using hA.mul_const (∫ z, w z ^ 2 ∂μ)
  have hle : c * (∫ z, S z ∂μ) ≤ 0 :=
    le_of_tendsto_of_tendsto (ht.const_mul c) hz (Eventually.of_forall htest)
  have hzero : (∫ z, S z ∂μ) = 0 :=
    (nonpos_of_mul_nonpos_right hle hc).antisymm (integral_nonneg hS₀)
  have hAE : S =ᵐ[μ] fun _ => 0 := (integral_eq_zero_iff_of_nonneg hS₀ hS).mp hzero
  have he := gibbs_continuous_eq hD ((hw.continuous.pow 2).mul hq.continuous) continuous_const hAE
  intro z
  by_contra! hz'
  have hp : 0 < S z := mul_pos (sq_pos_of_pos hz') (expNegInvGlue.pos_of_pos hz')
  exact hp.ne' (congrFun he z)

end Phi44.Proofs.TransferRegularity
