module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S12.OneLink.Bounded
import Phi44.Proofs.S7b.SmoothCont.Moments
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The coarse field produces a linear tilt in e.transport (paper line
1547), with exponential moments controlled over the whole coarse space. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothCont

variable (b N : ℕ) [NeZero b] [NeZero N]

/-- Bilinear form coupling the coarse field to a fine field. -/
@[expose] public noncomputable def conditionalTilt :
    TorusField (b * N) →L[ℝ] TorusField N →L[ℝ] ℝ :=
  ∑ y : TorusSite N, ((ContinuousLinearMap.smulRightL ℝ (TorusField N) ℝ
    (ContinuousLinearMap.proj y)).comp (calcBlockCoordinate b N y))

private theorem conditionalTilt_apply (s : TorusField N) (z : TorusField (b * N)) :
    conditionalTilt b N z s = ∑ y, s y * calcBlockCoordinate b N y z := by
  simp only [conditionalTilt, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- The measure obtained by tilting the zero-coarse-field conditional law. -/
public theorem conditionalTilt_law {V : TorusField (b * N) → ℝ}
    (hD : ∀ s, HasGibbsDensity (conditionalPotential b V s)) (s : TorusField N) :
    (conditionalLaw b V 0).tilted (fun z => conditionalTilt b N z s) = conditionalLaw b V s := by
  simp_rw [conditionalTilt_apply]
  exact calcConditional_tilt V s hD

/-- All exponential moments of the conditional law grow at most
exponentially in the coarse field. -/
public theorem conditional_moments (hGibbs : GibbsLaw.ExpMoments.Stmt)
    {V : TorusField (b * N) → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : HasBoundedHigherDerivs V) (hH : ∀ s, HessianGE c (conditionalPotential b V s))
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ s,
      Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖)) (conditionalLaw b V s) ∧
        (∫ z, Real.exp (a * ‖z‖) ∂conditionalLaw b V s) ≤ B * Real.exp (A * ‖s‖) := by
  let W := conditionalPotential b V
  let L := conditionalTilt b N
  have hW (s : TorusField N) : ContDiff ℝ 2 (W s) := calcPotential_smooth V hV s
  have he (s : TorusField N) : W s = fun z => W 0 z - L.flip s z + calcQuadratic s := by
    funext z
    rw [ContinuousLinearMap.flip_apply, conditionalTilt_apply]
    exact calcConditional_expand V s z
  have hder (s : TorusField N) : fderiv ℝ (W s) = fun z => fderiv ℝ (W 0) z - L.flip s := by
    funext z
    rw [he s, fderiv_add_const, fderiv_fun_sub ((hW 0).differentiable (by norm_num) z)
      (L.flip s).differentiableAt, ContinuousLinearMap.fderiv]
  have hdder (s : TorusField N) (z : TorusField (b * N)) :
      fderiv ℝ (fderiv ℝ (W s)) z = fderiv ℝ (fderiv ℝ (W 0)) z := by
    rw [hder, fderiv_sub_const]
  obtain ⟨M, hM⟩ := (oneLink_cond_bounded hV (0 : TorusField N)).bounded 2 (by decide)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hMd (z : TorusField (b * N)) : ‖fderiv ℝ (fderiv ℝ (W 0)) z‖ ≤ M + 1 := by
    have hh := hM z
    change ‖iteratedFDeriv ℝ 2 (W 0) z‖ ≤ M at hh
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hh
    exact hh.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨B, hB, hmb⟩ := gibbs_moment_bound (X := TorusSite (b * N)) hGibbs hc (M + 1) a
    (by positivity) ha
  have hA : 0 ≤ 2 * a / c := by positivity
  refine ⟨B * Real.exp ((2 * a / c) * ‖fderiv ℝ (W 0) 0‖), (2 * a / c) * ‖L.flip‖,
    by positivity, by positivity, fun s => ⟨?_, ?_⟩⟩
  · exact (hGibbs (TorusSite (b * N)) (W s) c hc (hW s) (hH s)).2.2 a
  · have hb := hmb (W s) (hW s) (hH s) (fun z => hdder s z ▸ hMd z)
    refine hb.trans ?_
    have hl : ‖fderiv ℝ (W s) 0‖ ≤ ‖fderiv ℝ (W 0) 0‖ + ‖L.flip‖ * ‖s‖ := by
      rw [hder]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (L.flip.le_opNorm s))
    calc
      _ ≤ B * Real.exp ((2 * a / c) * (‖fderiv ℝ (W 0) 0‖ + ‖L.flip‖ * ‖s‖)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hA)) hB
      _ = _ := by rw [mul_add, Real.exp_add, mul_assoc, mul_assoc (2 * a / c)]

end Phi44.Proofs.SmoothCont
