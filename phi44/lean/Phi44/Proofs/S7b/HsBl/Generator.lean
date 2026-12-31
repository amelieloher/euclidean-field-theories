module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Directional derivatives and the scalar diffusion generator on a finite-dimensional
real inner product space. These identities are used in the proof of the Helffer–Sjöstrand
formula cited at paper line 1267. -/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped Gradient ContDiff Laplacian

namespace Phi44.Proofs.HsBl

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `f` in the direction `v`. -/
@[expose] def dd (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

/-- The generator `L = Δ - ∇V · ∇`, acting on functions with values in a vector space.
On fields it is the operator `L ⊗ 1`. -/
@[expose] def generator (V : E → ℝ) (f : E → F) (x : E) : F := Δ f x - fderiv ℝ f x (∇ V x)

/-- Directional differentiation on the differentiability domain. -/
@[expose] def dd_src (v : E) (f : E → F) (x : E) (_hf : DifferentiableAt ℝ f x) : F :=
  dd v f x

omit [FiniteDimensional ℝ E] in
theorem contDiff_dd {n m : ℕ∞ω} {f : E → F} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (dd v f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
theorem compact_dd {f : E → F} (hf : HasCompactSupport f) (v : E) : HasCompactSupport (dd v f) :=
  hf.fderiv_apply (𝕜 := ℝ) v

theorem inner_gradient_dd (f : E → ℝ) (x v : E) : ⟪∇ f x, v⟫_ℝ = dd v f x := inner_gradient_left

section Basis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

private theorem laplacian_eq_sum_dd {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    Δ f x = ∑ i, dd (b i) (dd (b i) f) x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, dd]
  change _ = fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i)
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

private theorem fderiv_gradient_eq_sum (V : E → ℝ) (f : E → F) (x : E) :
    fderiv ℝ f x (∇ V x) = ∑ i, dd (b i) V x • dd (b i) f x := by
  conv_lhs => rw [← b.sum_repr' (∇ V x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_comm, inner_gradient_dd]
  rfl

theorem generator_eq_sum (V : E → ℝ) {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    generator V f x = ∑ i, (dd (b i) (dd (b i) f) x - dd (b i) V x • dd (b i) f x) := by
  rw [generator, laplacian_eq_sum_dd b hf, fderiv_gradient_eq_sum b, Finset.sum_sub_distrib]

end Basis

variable [MeasurableSpace E] [BorelSpace E]

/-- A compactly supported `C¹` function has derivatives of zero integral. -/
theorem integral_dd_eq_zero {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : E) :
    ∫ x, dd v φ x = 0 := by
  have hd : Integrable (dd v φ) :=
    (contDiff_dd hφ (m := 0) (by norm_num) v).continuous.integrable_of_hasCompactSupport
      (compact_dd hc v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ : E => (1 : ℝ)) (g := φ) (v := v) (by simp)
    (by simp only [one_mul]; exact hd)
    (by simpa only [one_mul] using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by norm_num) x)
  simpa [dd] using h

end Phi44.Proofs.HsBl
