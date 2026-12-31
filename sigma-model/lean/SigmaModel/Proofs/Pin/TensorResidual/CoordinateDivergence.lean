module

public import SigmaModel.Statements.Bg.Gauss2.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Coordinate divergence identities for PinTensorResidual (L4489–L4493).
Contracting an alternating tensor against a gradient, then taking divergence, leaves
only the tensor divergence. This is the coordinate version of the cancellation of
the exterior Hessian. -/

public section

open scoped Matrix
open ContinuousLinearMap
namespace SigmaModel.PinTensorResidual

open Bg
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem coordDeriv_comm {f : (I → ℝ) → ℝ} {z : I → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (a b : I) :
    coordDeriv a (coordDeriv b f) z = coordDeriv b (coordDeriv a f) z := by
  let L (i : I) : ((I → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hs : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ENat))).differentiableAt one_ne_zero
  have hd (i j : I) : coordDeriv i (coordDeriv j f) z =
      fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := by
    change fderiv ℝ (L j ∘ fderiv ℝ f) z (Pi.single i 1) = _
    rw [fderiv_comp z (L j).differentiableAt hs, (L j).fderiv]
    rfl
  rw [hd, hd]
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

private theorem coordDeriv_product {f g : (I → ℝ) → ℝ} {z : I → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : I) :
    coordDeriv i (fun z => f z * g z) z =
      coordDeriv i f z * g z + f z * coordDeriv i g z := by
  simp only [coordDeriv, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem derivative_gradient {f : (I → ℝ) → ℝ} {z : I → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (i : I) : DifferentiableAt ℝ (coordDeriv i f) z := by
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : I → ℝ)
  exact L.differentiableAt.comp z
    ((hf.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ENat))).differentiableAt one_ne_zero)

omit [DecidableEq I] in
private theorem sum_skew (A : I → I → ℝ) (hA : ∀ i j, A i j = -A j i) :
    ∑ i, ∑ j, A i j = 0 := by
  have h : ∑ i, ∑ j, A i j = -(∑ i, ∑ j, A i j) := calc
    _ = ∑ i, ∑ j, A j i := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hA j i
  linarith

/-- Pairing a weighted coordinate divergence of a two-vector with a gradient
is the divergence of the corresponding contracted vector. -/
theorem div_gradient_contract (s : (I → ℝ) → I → ℝ)
    (C : (I → ℝ) → I → I → ℝ) (f : (I → ℝ) → ℝ) (z : I → ℝ)
    (hC : ∀ i j, DifferentiableAt ℝ (fun y => C y i j) z)
    (hskew : ∀ i j, C z i j = -C z j i)
    (hf : ContDiffAt ℝ 2 f z) :
    coordDiv s (fun y i => ∑ j, C y i j * coordDeriv j f y) z =
      ∑ j, coordDivTwo s C z j * coordDeriv j f z := by
  have hprod i j := coordDeriv_product (hC i j) (derivative_gradient hf j) i
  have hsum i : coordDeriv i (fun y => ∑ j, C y i j * coordDeriv j f y) z =
      ∑ j, (coordDeriv i (fun y => C y i j) z * coordDeriv j f z +
        C z i j * coordDeriv i (coordDeriv j f) z) := by
    have hdiff (j : I) : DifferentiableAt ℝ
        (fun y => C y i j * coordDeriv j f y) z :=
      (hC i j).mul (derivative_gradient hf j)
    calc
      _ = ∑ j, coordDeriv i (fun y => C y i j * coordDeriv j f y) z := by
        simp only [coordDeriv] at hdiff ⊢
        rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => hdiff j), sum_apply]
      _ = _ := Finset.sum_congr rfl fun j _ => hprod i j
  have hcancel : ∑ i, ∑ j, C z i j * coordDeriv i (coordDeriv j f) z = 0 := by
    apply sum_skew
    intro i j
    rw [hskew i j, coordDeriv_comm hf i j]
    ring
  unfold coordDivTwo coordDiv
  simp only [hsum, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sub_mul]
  have h₁ : ∑ i, ∑ j, s z i * (C z i j * coordDeriv j f z) =
      ∑ j, ∑ i, s z i * C z i j * coordDeriv j f z := by
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  have h₂ : ∑ i, ∑ j, coordDeriv i (fun y => C y i j) z * coordDeriv j f z =
      ∑ j, ∑ i, coordDeriv i (fun y => C y i j) z * coordDeriv j f z := Finset.sum_comm
  rw [h₁, h₂, hcancel]
  ring

/-- Projection in the value leaves divergence unchanged if the score is projected
and the field is constant along the discarded directions. -/
theorem div_project_value (T : Matrix I I ℝ) (ht : Tᵀ = T)
    (s w : (I → ℝ) → I → ℝ) (z : I → ℝ)
    (hs : T *ᵥ s z = s z) (hz : T *ᵥ z = z)
    (hw : DifferentiableAt ℝ w z) (harg : ∀ y, w (T *ᵥ y) = w y) :
    coordDiv s (fun y => T *ᵥ w y) z = coordDiv s w z := by
  classical
  let L := T.mulVecLin.toContinuousLinearMap
  let K := fderiv ℝ w z
  have hL (v : I → ℝ) : L v = T *ᵥ v := rfl
  have he : w ∘ L = w := funext harg
  have hK : K.comp L = K := by
    have h₀ : HasFDerivAt w K (L z) := by simpa only [hL, hz] using hw.hasFDerivAt
    have h := h₀.comp z L.hasFDerivAt
    rw [he] at h
    exact h.unique hw.hasFDerivAt
  have hscore : ∑ i, s z i * (T *ᵥ w z) i = ∑ i, s z i * w z i := by
    change s z ⬝ᵥ (T *ᵥ w z) = s z ⬝ᵥ w z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, hs]
  have hd (i : I) : coordDeriv i (fun y => (T *ᵥ w y) i) z =
      (L (K (Pi.single i 1))) i := by
    let Q := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).comp L
    have hh := Q.hasFDerivAt.comp z hw.hasFDerivAt
    exact congrArg (fun A : (I → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) hh.fderiv
  have htrace : ∑ i, (L (K (Pi.single i 1))) i = ∑ i, K (Pi.single i 1) i := by
    simp only [hL, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hv : L (Pi.single j 1) = ∑ i, T i j • (Pi.single i 1 : I → ℝ) := by
      ext i
      simp [hL, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    have hh := congrArg (fun M : (I → ℝ) →L[ℝ] (I → ℝ) => M (Pi.single j 1) j) hK
    simp only [comp_apply, hv, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hh
    simpa only [show ∀ i, T j i = T i j from fun i => congrFun (congrFun ht i) j] using hh
  have hd' (i : I) : coordDeriv i (fun y => w y i) z = K (Pi.single i 1) i := by
    have hh := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z hw.hasFDerivAt
    exact congrArg (fun A : (I → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) hh.fderiv
  unfold coordDiv
  simp only [Finset.sum_sub_distrib, hd, hd', htrace, hscore]

end
end SigmaModel.PinTensorResidual

