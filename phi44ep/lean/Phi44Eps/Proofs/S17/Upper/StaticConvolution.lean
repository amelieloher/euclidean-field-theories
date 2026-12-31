module

public import Phi44Eps.Proofs.S17.Upper.KernelMass

/-! # The weighted mass of the second static term

The crude range estimate in line 7469 can be used in weighted mass form.
Together with the small entry estimate of line 7467, interpolation gives
the desired small squared convolution norm.
-/

public section

open Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {M : ObsModel}

private theorem mass_abs_triangle {A B : M.Mat} (a : ℝ) :
    mass a (fun x y => |(A + B) x y|) ≤ mass a (fun x y => |A x y|) + mass a (fun x y => |B x y|) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change Real.exp (a * torusNorm x) * |(A + B) x 0| ≤ _
  rw [Matrix.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le

private theorem mass_abs_sub_triangle {A B : M.Mat} (a : ℝ) :
    mass a (fun x y => |(A - B) x y|) ≤ mass a (fun x y => |A x y|) + mass a (fun x y => |B x y|) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change Real.exp (a * torusNorm x) * |(A - B) x 0| ≤ _
  rw [Matrix.sub_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le

private theorem mass_abs_nonneg (a : ℝ) (A : M.Mat) : 0 ≤ mass a (fun x y => |A x y|) :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-- The crude exponential mass of `X_s K_R^{1/2}` (line 7469). The four
input mass estimates are the row bound and heat and window estimates. -/
theorem covariance_error_mass (ha : M.IsAdmissible) {s R a C : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) (ha0 : 0 ≤ a) (hC : 1 ≤ C)
    (hGs : mass a (fun x y => |M.cov (.ofReal s) x y|) ≤ C * s ^ M.α)
    (hGR : mass a (fun x y => |M.cov (.ofReal R) x y|) ≤ C * R ^ M.α)
    (hD : mass a (fun x y => |M.window s (.ofReal R) x y|) ≤ C * s ^ (-M.α))
    (hK : mass a (fun x y => |M.smooth R x y|) ≤ C) :
    let X := M.cov (.ofReal s) * (1 + M.window s (.ofReal R) * M.cov (.ofReal R)) - M.cov (.ofReal R)
    mass a (fun x y => |(X * M.smooth R) x y|) ≤ (2 * C ^ 2 + C ^ 4) * R ^ M.α := by
  dsimp only
  let G := M.cov (.ofReal s)
  let GR := M.cov (.ofReal R)
  let D := M.window s (.ofReal R)
  let X := G * (1 + D * GR) - GR
  let K := M.smooth R
  change mass a (fun x y => |(X * K) x y|) ≤ _
  have hR := hs.trans_le hsR
  have hα : 0 ≤ M.α := by unfold ObsModel.α alphaExp; linarith only [ha.ε_nonneg]
  have hGc := isConv_cov M (.ofReal s)
  have hGRc := isConv_cov M (.ofReal R)
  have hDc := isConv_window M s (.ofReal R)
  have hXc : IsConv X := (hGc.mul (IsConv.one.add (hDc.mul hGRc))).sub hGRc
  have hKc := isConv_heat (N := M.N) (R ^ 2 / 2)
  have hC0 := zero_le_one.trans hC
  have hGsD : mass a (fun x y => |(G * D) x y|) ≤ C ^ 2 := by
    refine (mass_abs_mul (A := G) (B := D) hGc hDc ha0).trans ?_
    calc _ ≤ (C * s ^ M.α) * (C * s ^ (-M.α)) := mul_le_mul hGs hD (mass_abs_nonneg _ _) (by positivity)
      _ = C ^ 2 := by rw [Real.rpow_neg hs.le]; field_simp [Real.rpow_pos_of_pos hs M.α |>.ne']
  have hGDGR : mass a (fun x y => |(G * D * GR) x y|) ≤ C ^ 3 * R ^ M.α := by
    refine (mass_abs_mul (A := G * D) (B := GR) (hGc.mul hDc) hGRc ha0).trans ?_
    exact (mul_le_mul hGsD hGR (mass_abs_nonneg _ _) (sq_nonneg _)).trans_eq (by ring)
  have hXe : X = G + G * D * GR - GR := by dsimp [X]; rw [mul_add, mul_one, ← mul_assoc]
  have hX : mass a (fun x y => |X x y|) ≤ (2 * C + C ^ 3) * R ^ M.α := by
    rw [hXe]
    calc _ ≤ mass a (fun x y => |(G + G * D * GR) x y|) + mass a (fun x y => |GR x y|) := mass_abs_sub_triangle (A := G + G * D * GR) (B := GR) a
      _ ≤ mass a (fun x y => |G x y|) + mass a (fun x y => |(G * D * GR) x y|) + mass a (fun x y => |GR x y|) :=
        add_le_add_left (mass_abs_triangle (A := G) (B := G * D * GR) a) _
      _ ≤ C * R ^ M.α + C ^ 3 * R ^ M.α + C * R ^ M.α := add_le_add (add_le_add (hGs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hsR hα) hC0)) hGDGR) hGR
      _ = _ := by ring
  refine (mass_abs_mul (A := X) (B := K) hXc hKc ha0).trans ?_
  exact (mul_le_mul hX hK (mass_abs_nonneg _ _) (by positivity)).trans_eq (by ring)

/-- The small squared convolution norm in line 7469 follows from the
pointwise estimate in line 7467 and the exponential mass estimate. -/
theorem covariance_error_kernel {c R U V : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 1 ≤ R) (hU : 0 ≤ U)
    (A : M.Mat) (hpoint : ∀ x, |A x 0| ≤ U) (hmass : mass (2 * c / R) (fun x y => |A x y|) ≤ V) :
    kernelNorm c R (fun x => |A x 0|) ^ 2 ≤ V * U * (512 * (6 / c) ^ 3) * R ^ 3 := by
  refine kernel_interpolate hc hc1 hR hU (fun x => |A x 0|) (fun _ => abs_nonneg _) hpoint ?_
  unfold mass at hmass
  simpa only [div_mul_eq_mul_div] using hmass

end Phi44Eps.Proofs.Upper
