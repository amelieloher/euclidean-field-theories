module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Laplacian identities for the two-contact equation

The product rule is applied in a planar slice. The affine change of variables
rescales each slice by the same radius.
-/

open Filter InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First directional derivative along an affine line through a smooth point. -/
public theorem contact_line_deriv {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (v : E) : HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 := by
  have ha (s : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v s := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const v).const_add x
  have hh : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact hh.comp_hasDerivAt 0 (ha 0)

/-- Second directional derivative along an affine line through a smooth point. -/
public theorem contact_line_second {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (v : E) : deriv (deriv (fun s : ℝ => f (x + s • v))) 0 =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  let a := fun s : ℝ => x + s • v
  have ha0 : a 0 = x := by simp [a]
  have ha (s : ℝ) : HasDerivAt a v s := by
    simpa only [a, one_smul, id_eq] using ((hasDerivAt_id s).smul_const v).const_add x
  have ht : Tendsto a (𝓝 0) (𝓝 x) := ha0 ▸ (ha 0).continuousAt
  have hh : deriv (f ∘ a) =ᶠ[𝓝 0] fun s => fderiv ℝ f (a s) v := by
    have hn := (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
    filter_upwards [ht.eventually hn] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (ha s)).deriv
  change deriv (deriv (f ∘ a)) 0 = _
  rw [hh.deriv_eq, iteratedFDeriv_two_apply]
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd' : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) (a 0) :=
    ha0 ▸ hfd.clm_apply (differentiableAt_const v)
  change deriv ((fun y => (fderiv ℝ f y) v) ∘ a) 0 = _
  rw [(hfd'.hasFDerivAt.comp_hasDerivAt 0 (ha 0)).deriv, ha0,
    fderiv_clm_apply hfd (differentiableAt_const v)]
  simp

private theorem directional_second_mul {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : E) :
    iteratedFDeriv ℝ 2 (fun y => f y * g y) x ![v, v] =
      iteratedFDeriv ℝ 2 f x ![v, v] * g x +
      2 * fderiv ℝ f x v * fderiv ℝ g x v +
      f x * iteratedFDeriv ℝ 2 g x ![v, v] := by
  let a := fun s : ℝ => x + s • v
  let F := f ∘ a
  let G := g ∘ a
  have ha : ContDiffAt ℝ 2 a 0 := by dsimp [a]; fun_prop
  have ha0 : a 0 = x := by simp [a]
  have hF : ContDiffAt ℝ 2 F 0 := by
    have hh : ContDiffAt ℝ 2 f (a 0) := ha0 ▸ hf
    exact hh.comp 0 ha
  have hG : ContDiffAt ℝ 2 G 0 := by
    have hh : ContDiffAt ℝ 2 g (a 0) := ha0 ▸ hg
    exact hh.comp 0 ha
  have hF₁ := hF.differentiableAt (by norm_num)
  have hG₁ := hG.differentiableAt (by norm_num)
  have hFd : DifferentiableAt ℝ (deriv F) 0 :=
    (hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hGd : DifferentiableAt ℝ (deriv G) 0 :=
    (hG.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder : deriv (fun s => F s * G s) =ᶠ[𝓝 0]
      fun s => deriv F s * G s + F s * deriv G s := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with s hfs hgs
    exact ((hfs.differentiableAt (by norm_num)).hasDerivAt.mul
      (hgs.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [← contact_line_second (hf.mul hg), ← contact_line_second hf, ← contact_line_second hg,
    ← (contact_line_deriv (hf.differentiableAt (by norm_num)) v).deriv,
    ← (contact_line_deriv (hg.differentiableAt (by norm_num)) v).deriv]
  change deriv (deriv (fun s => F s * G s)) 0 = _
  rw [hder.deriv_eq]
  have h := ((hFd.hasDerivAt.mul hG₁.hasDerivAt).add
    (hF₁.hasDerivAt.mul hGd.hasDerivAt)).deriv
  change deriv (fun s => deriv F s * G s + F s * deriv G s) 0 = _ at h
  rw [h]
  change _ = deriv (deriv F) 0 * g x + 2 * deriv F 0 * deriv G 0 +
    f x * deriv (deriv G) 0
  have hFx : F 0 = f x := congrArg f ha0
  have hGx : G 0 = g x := congrArg g ha0
  rw [hFx, hGx]
  ring

/-- Laplacian product rule on a finite-dimensional real inner product space. -/
public theorem contact_laplacian_mul [FiniteDimensional ℝ E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y * g y) x =
      Δ f x * g x + 2 * ⟪gradient f x, gradient g x⟫ + f x * Δ g x := by
  classical
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, directional_second_mul hf hg,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 2
  let b := stdOrthonormalBasis ℝ E
  have h : ∑ i, ⟪gradient f x, b i⟫ * ⟪gradient g x, b i⟫ =
      ⟪gradient f x, gradient g x⟫ := by
    conv_rhs => rw [← b.sum_repr' (gradient g x), inner_sum]
    simp only [inner_smul_right, real_inner_comm (gradient g x), mul_comm]
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← toDual_gradient, toDual_apply_apply, b, mul_assoc]

/-- The diagonal second derivative of an affine pullback. -/
private theorem affine_second {f : E → ℝ} {a x : E} (c : ℝ)
    (hf : ContDiffAt ℝ 2 f (a + c • x)) (v : E) :
    iteratedFDeriv ℝ 2 (fun y => f (a + c • y)) x ![v, v] =
      c ^ 2 * iteratedFDeriv ℝ 2 f (a + c • x) ![v, v] := by
  have ha : ContDiffAt ℝ 2 (fun y : E => a + c • y) x := by fun_prop
  have hh : ContDiffAt ℝ 2 (fun y => f (a + c • y)) x := hf.comp x ha
  rw [← contact_line_second hh]
  have he (s : ℝ) : a + c • (x + s • v) = (a + c • x) + s • (c • v) := by
    rw [smul_add, add_assoc, smul_comm c s]
  simp_rw [he]
  rw [contact_line_second hf, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp only [map_smul, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring

/-- Translations preserve the Laplacian and a dilation gives the squared scale factor. -/
public theorem contact_laplacian_affine [FiniteDimensional ℝ E] {f : E → ℝ} {a x : E} (c : ℝ)
    (hf : ContDiffAt ℝ 2 f (a + c • x)) :
    Δ (fun y => f (a + c • y)) x = c ^ 2 * Δ f (a + c • x) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, affine_second c hf, Finset.mul_sum]

/-- At every point the gradient of squared norm is twice the position. -/
public theorem contact_gradient_norm_sq [CompleteSpace E] (x : E) :
    gradient (fun y : E => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  apply (toDual ℝ E).injective
  simp only [toDual_gradient, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, map_smul]
  rw [two_nsmul, ← two_smul ℝ]
  rfl

/-- The Laplacian of squared norm is twice the dimension. -/
public theorem contact_laplacian_norm_sq [FiniteDimensional ℝ E] (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * Module.finrank ℝ E := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h (e : E) : iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ 2) x ![e, e] = 2 * ‖e‖ ^ 2 := by
    have hg : fderiv ℝ (fun y : E => ‖y‖ ^ 2) = fun y => (2 : ℝ) • innerSL ℝ y := by
      funext y
      rw [← toDual_gradient, contact_gradient_norm_sq y, map_smul]
      rfl
    rw [iteratedFDeriv_two_apply, hg]
    have hfd : fderiv ℝ (fun y : E => (2 : ℝ) • innerSL ℝ y) x = (2 : ℝ) • innerSL ℝ := by
      change fderiv ℝ ((2 : ℝ) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x = _
      exact (ContinuousLinearMap.hasFDerivAt _).fderiv
    rw [hfd]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul]
    change 2 * ⟪e, e⟫ = _
    rw [real_inner_self_eq_norm_sq]
  simp only [h, (stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, one_mul]

end KPZ.Contacts
