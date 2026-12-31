module

public import SigmaModel.Proofs.Euclid.Radius.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Coordinate derivative identities for radius and penalty tests
P2:L2543–2546 and P2:L2552–2557.
-/

public section

open Finset
open SigmaModel.Bg

namespace SigmaModel.EuclidRadius

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {f g : (I → ℝ) → ℝ}

theorem coord_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (c : I) (z : I → ℝ) :
    coordDeriv c (fun z => f z * g z) z =
      f z * coordDeriv c g z + g z * coordDeriv c f z := by
  simp [coordDeriv, fderiv_fun_mul (hf z) (hg z), smul_eq_mul]

theorem coord_pow (hf : Differentiable ℝ f) (k : ℕ) (c : I) (z : I → ℝ) :
    coordDeriv c (fun z => f z ^ k) z = (k : ℝ) * f z ^ (k-1) * coordDeriv c f z := by
  unfold coordDeriv
  change fderiv ℝ (f ^ k) z _ = _
  rw [fderiv_pow k (hf z)]
  simp [nsmul_eq_mul, smul_eq_mul]

theorem coord_shift (c e : I) (z z0 : I → ℝ) :
    coordDeriv c (fun z => z e - z0 e) z = if e = c then 1 else 0 := by
  unfold coordDeriv
  rw [fderiv_sub_const]
  change fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) e)) z _ = _
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

theorem coord_const_mul (hf : Differentiable ℝ f) (a : ℝ) (c : I) (z : I → ℝ) :
    coordDeriv c (fun z => a * f z) z = a * coordDeriv c f z := by
  simp [coordDeriv, fderiv_const_mul (hf z), smul_eq_mul]

theorem coord_const_add (a : ℝ) (c : I) (z : I → ℝ) :
    coordDeriv c (fun z => a + f z) z = coordDeriv c f z := by
  simp [coordDeriv, fderiv_const_add]

theorem coord_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (c : I) (z : I → ℝ) :
    coordDeriv c (fun z => f z - g z) z = coordDeriv c f z - coordDeriv c g z := by
  simp [coordDeriv, fderiv_fun_sub (hf z) (hg z)]

theorem fderiv_apply_coords (f : (I → ℝ) → ℝ) (z v : I → ℝ) :
    fderiv ℝ f z v = ∑ e, v e * coordDeriv e f z := by
  have hv : v = ∑ e, v e • Pi.single e (1 : ℝ) := by
    ext c
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [hv]
  simp [map_sum, coordDeriv, smul_eq_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem coord_radius (m : ι → ℝ) (z z0 : EuclidCoords ι d) (c : EuclidCoord ι d) :
    coordDeriv c (fun z => euclidRadiusSq m z z0) z = 2 * m c.1 * (z c - z0 c) := by
  have hshift (e : EuclidCoord ι d) :
      Differentiable ℝ (fun z : EuclidCoords ι d => z e - z0 e) :=
    (Homotopy.jets_sub (Homotopy.jets_proj e) (Homotopy.jets_const (z0 e))).1.differentiable
      (by simp)
  simp only [radius_eq, coordDeriv]
  have hd (e : EuclidCoord ι d) :
      DifferentiableAt ℝ (fun z : EuclidCoords ι d => m e.1 * (z e - z0 e)^2) z :=
    ((hshift e).pow 2).const_mul (m e.1) z
  rw [fderiv_fun_sum (fun e _ => hd e), _root_.sum_apply]
  change (∑ e, coordDeriv c (fun z => m e.1 * (z e - z0 e)^2) z) = _
  have he (e : EuclidCoord ι d) :
      coordDeriv c (fun z => m e.1 * (z e - z0 e)^2) z =
        m e.1 * (2 * (z e - z0 e) * (if e = c then 1 else 0)) := by
    have hp : Differentiable ℝ (fun z : EuclidCoords ι d => (z e - z0 e)^2) :=
      (hshift e).pow 2
    rw [coord_const_mul hp, coord_pow (hshift e), coord_shift]
    norm_num
  simp_rw [he, mul_ite, mul_one, mul_zero]
  simp
  ring

end SigmaModel.EuclidRadius
