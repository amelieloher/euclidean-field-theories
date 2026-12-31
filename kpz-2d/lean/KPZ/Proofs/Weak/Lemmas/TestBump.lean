module

public import KPZ.Statements.Weak.Lemmas.TestBump
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Paper 1: the bump `ψ = η_{1/4}` and `ψ * ψ = ρ_{1/4}`

`KPZ.Weak.testBump η` is `η_{1/4}` as a `KPZ.MatrixBump`; `KPZ.Weak.testBump_spec` proves
`KPZ.Weak.TestBump.Stmt` (`paper-weak/sections/03-results.tex:47`).
-/

open MeasureTheory
open scoped Convolution Laplacian

namespace KPZ.Weak

private theorem rescale_quarter (f : Plane → ℝ) (x : Plane) :
    rescale (1 / 4) f x = 16 * f ((4 : ℝ) • x) := by
  unfold rescale
  norm_num

public theorem quarter_support (η : Mollifier) :
    Function.support (rescale (1 / 4) η) ⊆ Metric.closedBall 0 (1 / 32) := by
  intro x hx
  rw [Function.mem_support, rescale_quarter] at hx
  have h4 : (4 : ℝ) • x ∈ Metric.closedBall (0 : Plane) (1 / 8) :=
    η.support_subset (Function.mem_support.mpr (right_ne_zero_of_mul hx))
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)] at h4
  rw [mem_closedBall_zero_iff]
  linarith

/-- The mollifier `η_{1/4}`, `x ↦ 16 η(4x)`. -/
@[expose] public noncomputable def quarterMollifier (η : Mollifier) : Mollifier where
  toFun := rescale (1 / 4) η
  contDiff := by
    have h : (rescale (1 / 4) η : Plane → ℝ) = fun x => 16 * η ((4 : ℝ) • x) :=
      funext (rescale_quarter η)
    rw [h]
    exact contDiff_const.mul (η.contDiff.comp (contDiff_const_smul 4))
  radial x y h := by
    simp only [rescale_quarter]
    rw [η.radial ((4 : ℝ) • x) ((4 : ℝ) • y) (by rw [norm_smul, norm_smul, h])]
  nonneg x := by
    rw [rescale_quarter]
    exact mul_nonneg (by norm_num) (η.nonneg _)
  integral_eq_one := by
    simp only [rescale_quarter]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => η x) 4,
      finrank_euclideanSpace_fin]
    change 16 * (|((4 : ℝ) ^ 2)⁻¹| * ∫ x, η.toFun x) = 1
    rw [η.integral_eq_one]
    norm_num
  support_subset := (quarter_support η).trans (Metric.closedBall_subset_closedBall (by norm_num))

/-- The bump `ψ = η_{1/4}` of paper 1, as a `KPZ.MatrixBump`. -/
@[expose] public noncomputable def testBump (η : Mollifier) : MatrixBump :=
  ⟨quarterMollifier η, quarter_support η⟩

public theorem testBump_apply (η : Mollifier) :
    ((testBump η).val : Plane → ℝ) = rescale (1 / 4) η := rfl

/-- `η_{1/4} * η_{1/4} = ρ_{1/4}`. -/
public theorem quarter_conv (η : Mollifier) :
    ((rescale (1 / 4) η : Plane → ℝ) ⋆ (rescale (1 / 4) η : Plane → ℝ)) =
      rescale (1 / 4) η.autocorr := by
  funext x
  simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, rescale_quarter]
  have hfun : (fun t : Plane => 16 * η ((4 : ℝ) • t) * (16 * η ((4 : ℝ) • (x - t)))) =
      fun t => 256 * (η ((4 : ℝ) • t) * η ((4 : ℝ) • x - (4 : ℝ) • t)) := by
    funext t
    rw [smul_sub]
    ring
  have hcv := Measure.integral_comp_smul (volume : Measure Plane)
    (fun s : Plane => 256 * (η s * η ((4 : ℝ) • x - s))) 4
  beta_reduce at hcv
  rw [hfun, hcv, finrank_euclideanSpace_fin, integral_const_mul]
  unfold Mollifier.autocorr
  simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hrad (s : Plane) : η (-((4 : ℝ) • x - s)) = η ((4 : ℝ) • x - s) :=
    η.radial _ _ (norm_neg _)
  simp only [hrad]
  norm_num
  ring

/-- `KPZ.Weak.TestBump.Stmt`: the paper-1 test function `f = -Δρ_{1/4}` is the original paper's test of
the bump `η_{1/4}`. -/
public theorem testBump_spec : TestBump.Stmt := by
  intro η
  refine ⟨⟨testBump η, rfl⟩, ?_⟩
  intro ψ hψ
  have hconv : ((ψ.val : Plane → ℝ) ⋆ (ψ.val : Plane → ℝ)) = rescale (1 / 4) η.autocorr := by
    rw [hψ]
    exact quarter_conv η
  funext x
  simp only [radialTestNumerator, hconv]

end KPZ.Weak
