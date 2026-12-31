module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Directional Taylor formulas used for the heat generator, P2:L2616.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.EuclidHeatTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalar_mean_value {f : E → ℝ} (hf : Differentiable ℝ f) (x y : E) :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      f y - f x = fderiv ℝ f (x + a • (y-x)) (y-x) := by
  let g (a : ℝ) := f (x+a • (y-x))
  have hd a : HasDerivAt g (fderiv ℝ f (x+a • (y-x)) (y-x)) a :=
    (hf _).hasFDerivAt.comp_hasDerivAt a (by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id a).smul_const (y-x)).const_add x)
  obtain ⟨a,ha,h⟩ := exists_deriv_eq_slope g zero_lt_one
    (continuous_iff_continuousAt.mpr fun a => (hd a).continuousAt).continuousOn
    (fun a _ => (hd a).differentiableAt.differentiableWithinAt)
  rw [(hd a).deriv] at h
  refine ⟨a,ha,?_⟩
  simpa [g, sub_eq_add_neg, add_comm x, add_left_comm x, add_assoc] using h.symm

private theorem line_deriv {f : E → ℝ} (hf : Differentiable ℝ f) (x v : E) (a : ℝ) :
    HasDerivAt (fun s => f (x+s • v)) (fderiv ℝ f (x+a • v) v) a :=
  (hf _).hasFDerivAt.comp_hasDerivAt a (by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id a).smul_const v).const_add x)

theorem line_second_deriv {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (a : ℝ) :
    iteratedDeriv 2 (fun s => f (x+s • v)) a =
      fderiv ℝ (fderiv ℝ f) (x+a • v) v v := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (fun s => f (x+s • v)) =
      fun s => fderiv ℝ f (x+s • v) v := funext fun s =>
    (line_deriv (hf.differentiable (by norm_num)) x v s).deriv
  rw [he]
  have h := ((hD.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt a
    (by simpa only [id_eq, one_smul] using ((hasDerivAt_id a).smul_const v).const_add x)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt a h).deriv

/-- The second-order directional remainder at a positive step is the Hessian
quadratic form at a point of the segment, with the Taylor factor one half. -/
theorem second_slope_formula {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E)
    {a : ℝ} (ha : 0 < a) :
    ∃ c ∈ Ioo 0 a, (f (x+a • v) - f x - a * fderiv ℝ f x v) / a^2 =
      (fderiv ℝ (fderiv ℝ f) (x+c • v) v v) / 2 := by
  let g (s : ℝ) := f (x+s • v)
  have hg : ContDiff ℝ 2 g := hf.comp (by fun_prop)
  obtain ⟨c,hc,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (n := 1) (x := a) (x₀ := 0) ha.ne hg.contDiffOn
  rw [uIoo_of_le ha.le] at hc
  refine ⟨c,hc,?_⟩
  have hu : UniqueDiffWithinAt ℝ (uIcc (0 : ℝ) a) 0 :=
    (uniqueDiffOn_uIcc ha.ne) _ (left_mem_uIcc)
  have hder := (line_deriv (hf.differentiable (by norm_num)) x v 0).hasDerivWithinAt
    (s := uIcc (0 : ℝ) a)
  have hTaylor : taylorWithinEval g 1 (uIcc (0 : ℝ) a) 0 a =
      f x + a * fderiv ℝ f x v := by
    rw [taylorWithinEval_succ]
    simp [g, iteratedDerivWithin_one, hder.derivWithin hu, smul_eq_mul]
  rw [hTaylor, line_second_deriv hf x v] at h
  dsimp [g] at h
  norm_num at h
  rw [div_eq_iff (pow_ne_zero _ ha.ne')]
  linarith

end SigmaModel.EuclidHeatTools
