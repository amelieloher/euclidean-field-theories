module

public import KPZ.Proofs.Sec05.Gauss.DivergenceIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
Product and integration identities for the Laplacian in the Gaussian form.
-/

open Filter MeasureTheory Laplacian
open scoped RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A twice continuously differentiable real function has a continuously differentiable gradient. -/
public theorem gauss_contDiff_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  let L : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp
      (show ContDiff ℝ (1 + 1) f by convert hf using 1; norm_num)).2.2
  exact L.contDiff.comp hd

/-- The Laplacian is the divergence of the Euclidean gradient. -/
public theorem gauss_laplacian_eq_divergence {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    Δ f x = gaussDivergence (gradient f) x := by
  let b := stdOrthonormalBasis ℝ E
  let L : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv.mp
      (show ContDiff ℝ (1 + 1) f by convert hf using 1; norm_num)).2.2).differentiable one_ne_zero
  have he : fderiv ℝ (gradient f) x = L.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  unfold gaussDivergence
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b,
    LinearMap.trace_eq_sum_inner _ b, he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]
  change ((fderiv ℝ (fderiv ℝ f) x) (b i)) (b i) =
    inner ℝ (b i) (L ((fderiv ℝ (fderiv ℝ f) x) (b i)))
  rw [real_inner_comm]
  change _ = (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ (fderiv ℝ f) x) (b i)))) (b i)
  rw [LinearIsometryEquiv.apply_symm_apply]

public theorem gauss_gradient_mul {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      f x • gradient g x + g x • gradient f x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [toDual_gradient, map_add, map_smul]
  exact fderiv_fun_mul hf hg

omit [FiniteDimensional ℝ E] in
private theorem gauss_divergence_add {B C : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x) :
    gaussDivergence (fun y => B y + C y) x = gaussDivergence B x + gaussDivergence C x := by
  unfold gaussDivergence
  rw [fderiv_fun_add hB hC]
  change LinearMap.trace ℝ E ((fderiv ℝ B x).toLinearMap + (fderiv ℝ C x).toLinearMap) = _
  rw [map_add]

/-- The product rule for the Laplacian of two real functions. -/
public theorem gauss_laplacian_mul {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (fun y => f y * g y) x =
      f x * Δ g x + g x * Δ f x + 2 * inner ℝ (gradient f x) (gradient g x) := by
  have hdf := hf.differentiable (by norm_num)
  have hdg := hg.differentiable (by norm_num)
  have hgf := (gauss_contDiff_gradient hf).differentiable one_ne_zero
  have hgg := (gauss_contDiff_gradient hg).differentiable one_ne_zero
  rw [gauss_laplacian_eq_divergence (hf.mul hg)]
  simp_rw [show gradient (fun y => f y * g y) =
      fun y => f y • gradient g y + g y • gradient f y from
      funext (fun y => gauss_gradient_mul (hdf y) (hdg y))]
  have h₁ : DifferentiableAt ℝ (fun y => f y • gradient g y) x := (hdf x).smul (hgg x)
  have h₂ : DifferentiableAt ℝ (fun y => g y • gradient f y) x := (hdg x).smul (hgf x)
  rw [gauss_divergence_add h₁ h₂,
    gauss_divergence_smul (hgg x) (hdf x), gauss_divergence_smul (hgf x) (hdg x),
    ← gauss_laplacian_eq_divergence hf, ← gauss_laplacian_eq_divergence hg,
    ← inner_gradient_left, ← inner_gradient_left, real_inner_comm (gradient g x)]
  ring

private theorem gauss_second_directional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ 2 f) (x v : V) :
    iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv.mp
      (show ContDiff ℝ (1 + 1) f by convert hf using 1; norm_num)).2.2).differentiable one_ne_zero
  have H := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp x (hd x).hasFDerivAt
  have he : fderiv ℝ (fun y => fderiv ℝ f y v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x) := H.fderiv
  change _ = (fderiv ℝ (fun y => fderiv ℝ f y v) x) v
  rw [he]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem gauss_second_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ 2 f) (D : E →L[ℝ] V) (c : V) (x v : E) :
    iteratedFDeriv ℝ 2 (fun y => f (D y - c)) x ![v, v] =
      iteratedFDeriv ℝ 2 f (D x - c) ![D v, D v] := by
  have hdf := hf.differentiable (by norm_num)
  have hfc : ContDiff ℝ 2 (fun y => f (D y - c)) :=
    hf.comp (D.contDiff.sub contDiff_const)
  rw [gauss_second_directional hfc, gauss_second_directional hf]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv.mp
      (show ContDiff ℝ (1 + 1) f by convert hf using 1; norm_num)).2.2).differentiable one_ne_zero
  have he (y : E) : fderiv ℝ (fun z => f (D z - c)) y v = fderiv ℝ f (D y - c) (D v) := by
    have H := (hdf (D y - c)).hasFDerivAt.comp y (D.hasFDerivAt.sub_const c)
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) H.fderiv
  simp_rw [he]
  have hD : DifferentiableAt ℝ (fun y => fderiv ℝ f y (D v)) (D x - c) :=
    ((ContinuousLinearMap.apply ℝ ℝ (D v)).differentiable.comp hd) (D x - c)
  have H := hD.hasFDerivAt.comp x (D.hasFDerivAt.sub_const c)
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) H.fderiv

/-- A function of one relative coordinate receives two identical contributions
to its configuration-space Laplacian. -/
public theorem gauss_laplacian_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) {f : Plane → ℝ}
    (hf : ContDiff ℝ 2 f) (c : Plane) (x : GaussianConfigSpace n) :
    Δ (fun y => f (gaussPairDisplacement i j y - c)) x =
      2 * Δ f (gaussPairDisplacement i j x - c) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let B := Pi.orthonormalBasis (fun _ : Fin n => b)
  let D := gaussPairDisplacement i j
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  dsimp only
  rw [Fintype.sum_sigma]
  let T := iteratedFDeriv ℝ 2 f (D x - c)
  have hterm (k : Fin n) (p : Fin 2) :
      iteratedFDeriv ℝ 2 (fun y => f (D y - c)) x ![B ⟨k, p⟩, B ⟨k, p⟩] =
        (if k = i then T ![b p, b p] else 0) +
          (if k = j then T ![b p, b p] else 0) := by
    rw [gauss_second_affine hf D c]
    change T ![D (B ⟨k, p⟩), D (B ⟨k, p⟩)] = _
    have hB : B ⟨k, p⟩ = PiLp.single 2 k (b p) := Pi.orthonormalBasis_apply _ _
    rw [hB]
    change T ![gaussPairDisplacement i j _ , gaussPairDisplacement i j _] = _
    simp only [gaussPairDisplacement_apply, PiLp.single_apply]
    by_cases hki : k = i
    · subst k
      simp only [hij.symm, ite_false, ite_true, sub_zero, add_zero, hij]
    · by_cases hkj : k = j
      · subst k
        simp only [hij, ite_false, ite_true, zero_sub, zero_add, hij.symm]
        have hargs : ![-b p, -b p] = fun q : Fin 2 => (-1 : ℝ) • (![b p, b p] : Fin 2 → Plane) q := by
          funext q
          fin_cases q <;> simp
        rw [hargs, T.map_smul_univ]
        norm_num [Fin.prod_univ_two]
      · simp only [hki, Ne.symm hki, hkj, Ne.symm hkj, ite_false, sub_zero, add_zero]
        exact T.map_coord_zero 0 rfl
  change (∑ k : Fin n, ∑ p : Fin 2,
    iteratedFDeriv ℝ 2 (fun y => f (D y - c)) x ![B ⟨k, p⟩, B ⟨k, p⟩]) =
      2 * ∑ p : Fin 2, T ![b p, b p]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← two_mul,
    Finset.mul_sum]

variable [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts for the product of a smooth gradient with a compactly
supported scalar test. -/
public theorem gauss_integral_laplacian_mul {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ x, g x * Δ f x) = -(∫ x, inner ℝ (gradient f x) (gradient g x)) := by
  let B : E → E := fun x => g x • gradient f x
  have hG := gauss_contDiff_gradient hf
  have hB : ContDiff ℝ 1 B := hg.smul hG
  have hBc : HasCompactSupport B := hgc.smul_right
  have hd (x : E) : gaussDivergence B x = g x * Δ f x +
      inner ℝ (gradient f x) (gradient g x) := by
    unfold B
    rw [gauss_divergence_smul (hG.differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x), ← gauss_laplacian_eq_divergence hf,
      ← inner_gradient_left, real_inner_comm]
  have hΔ : Continuous (Δ f) := by
    let b := stdOrthonormalBasis ℝ E
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_eval_const ![b i, b i]).comp
        (hf.continuous_iteratedFDeriv (by norm_num))
  have hi₀ : Integrable (fun x => g x * Δ f x) := (hg.continuous.mul hΔ).integrable_of_hasCompactSupport hgc.mul_right
  let L : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgradg : Continuous (gradient g) :=
    L.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hc : HasCompactSupport (gradient g) := (hgc.fderiv ℝ).comp_left (map_zero L)
  have hc' : HasCompactSupport (fun x => inner ℝ (gradient f x) (gradient g x)) := by
    refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    by_contra hn
    apply hx
    change inner ℝ (gradient f x) (gradient g x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, inner_zero_right]
  have hi₁ : Integrable (fun x => inner ℝ (gradient f x) (gradient g x)) := (hG.continuous.inner hgradg).integrable_of_hasCompactSupport hc'
  have H := gauss_integral_divergence_zero hB hBc
  simp_rw [hd] at H
  rw [integral_add hi₀ hi₁] at H
  exact eq_neg_of_add_eq_zero_left H

end KPZ
