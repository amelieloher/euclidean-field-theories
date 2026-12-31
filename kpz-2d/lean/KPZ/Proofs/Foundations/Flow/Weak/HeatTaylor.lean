module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import KPZ.Proofs.Foundations.Flow.Weak.Gaussian
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Taylor estimate for a Gaussian heat step

The first moment vanishes and the second moment yields the Laplacian.
The absolute third Gaussian moment controls the integrated Taylor remainder.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Laplacian Set
open scoped ENNReal ContDiff

namespace KPZ.Foundations

private theorem iteratedDeriv_line {f : Plane → ℝ} (hf : ContDiff ℝ 3 f)
    (x z : Plane) (u : ℝ) (i : ℕ) (hi : i ≤ 3) :
    iteratedDeriv i (fun v : ℝ => f (x + v • z)) u =
      iteratedFDeriv ℝ i f (x + u • z) (fun _ => z) := by
  let L : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  let g : Plane → ℝ := fun y => f (x + y)
  have hg : ContDiff ℝ 3 g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv i (g ∘ L) u = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hg u (by exact_mod_cast hi)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    g, iteratedFDeriv_comp_add_left]

private theorem line_third_order {f : Plane → ℝ} (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) (x z : Plane) {u : ℝ} (hu : 0 < u) :
    ‖f (x + u • z) - f x - u * fderiv ℝ f x z -
      u ^ 2 / 2 * iteratedFDeriv ℝ 2 f x ![z, z]‖ ≤ M * ‖z‖ ^ 3 * u ^ 3 / 2 := by
  let F (v : ℝ) := f (x + v • z)
  have hF : ContDiff ℝ 3 F := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (v : ℝ) (hv : v ∈ Icc 0 u) :
      ‖iteratedDerivWithin (2 + 1) F (Icc 0 u) v‖ ≤ M * ‖z‖ ^ 3 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu) hF.contDiffAt hv,
      iteratedDeriv_line hf x z v 3 le_rfl]
    refine ((iteratedFDeriv ℝ 3 f (x + v • z)).le_opNorm _).trans ?_
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (hM (x + v • z)) (pow_nonneg (norm_nonneg z) 3)
  have ht := taylor_mean_remainder_bound (n := 2) (f := F) hu.le
    hF.contDiffOn (right_mem_Icc.mpr hu.le) hd
  have h1 : iteratedDerivWithin 1 F (Icc 0 u) 0 = fderiv ℝ f x z := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
      ((hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffAt) (left_mem_Icc.mpr hu.le),
      iteratedDeriv_line hf x z 0 1 (by decide), zero_smul, add_zero, iteratedFDeriv_one_apply]
  have h2 : iteratedDerivWithin 2 F (Icc 0 u) 0 = iteratedFDeriv ℝ 2 f x ![z, z] := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
      ((hF.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt) (left_mem_Icc.mpr hu.le),
      iteratedDeriv_line hf x z 0 2 (by decide), zero_smul, add_zero]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [taylorWithinEval_succ F 1, taylorWithinEval_succ F 0, taylor_within_zero_eval, h1, h2] at ht
  norm_num [smul_eq_mul] at ht
  convert ht using 1
  dsimp only [F]
  rw [zero_smul, add_zero]
  congr 1
  ring

/-- With bounded third derivative the Gaussian heat average has cubic remainder in the
spatial scale `u`. -/
public theorem flowWeak_heat_taylor {f : Plane → ℝ} (hf : ContDiff ℝ 3 f)
    {F₀ M : ℝ} (hf₀ : ∀ x, ‖f x‖ ≤ F₀) (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    (x : Plane) {u : ℝ} (hu : 0 < u) :
    let m₃ := ∫ z : Plane, ‖z‖ ^ 3 ∂stdGaussian Plane
    ‖(∫ z, f (x + u • z) ∂stdGaussian Plane) - f x - u ^ 2 / 2 * Δ f x‖ ≤
      M * m₃ * u ^ 3 / 2 := by
  dsimp only
  let P := stdGaussian Plane
  let U (z : Plane) := f (x + u • z)
  let L := fderiv ℝ f x
  let A := iteratedFDeriv ℝ 2 f x
  let H (z : Plane) := A ![z, z]
  have hUi : Integrable U P :=
    Integrable.of_bound ((hf.continuous.comp (by fun_prop)).aestronglyMeasurable) F₀
      (Eventually.of_forall fun z => hf₀ (x + u • z))
  have hLi : Integrable (fun z => L z) P :=
    (L.comp_memLp' (IsGaussian.memLp_id _ 2 (by norm_num))).integrable (by norm_num)
  have hHi : Integrable H P := by
    refine ((flowWeak_gaussian_moment 2).const_mul ‖A‖).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hcont : Continuous (fun z : Plane => ![z, z]) :=
        continuous_pi fun i => by fin_cases i <;> exact continuous_id
      exact ((map_continuous A).comp hcont).aestronglyMeasurable
    · simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, pow_two]
        using A.le_opNorm ![z, z]
  have hR : Integrable (fun z => U z - f x - u * L z - u ^ 2 / 2 * H z) P :=
    ((hUi.sub (integrable_const _)).sub (hLi.const_mul _)).sub (hHi.const_mul _)
  have hc : (∫ z, U z - f x - u * L z - u ^ 2 / 2 * H z ∂P) =
      (∫ z, U z ∂P) - f x - u ^ 2 / 2 * Δ f x := by
    have hlin : (∫ z, L z ∂P) = 0 := integral_strongDual_stdGaussian L
    have hquad : (∫ z, H z ∂P) = Δ f x := flowWeak_gaussian_hessian f x
    have hsub₁ := integral_sub hUi (integrable_const (f x))
    have hsub₂ := integral_sub (hUi.sub (integrable_const (f x))) (hLi.const_mul u)
    have hsub₃ := integral_sub ((hUi.sub (integrable_const (f x))).sub (hLi.const_mul u))
      (hHi.const_mul (u ^ 2 / 2))
    simp only [Pi.sub_apply] at hsub₂ hsub₃
    rw [hsub₃, hsub₂, hsub₁, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hlin, hquad, mul_zero, sub_zero]
  change ‖(∫ z, U z ∂P) - f x - u ^ 2 / 2 * Δ f x‖ ≤ _
  rw [← hc]
  have hi := (((flowWeak_gaussian_moment 3).const_mul M).mul_const (u ^ 3)).div_const 2
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hR.norm hi (fun z => ?_)).trans_eq ?_)
  · exact line_third_order hf hM x z hu
  · rw [integral_div, integral_mul_const, integral_const_mul]

end KPZ.Foundations
