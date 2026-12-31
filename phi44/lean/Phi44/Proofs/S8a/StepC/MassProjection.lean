module

public import Phi44.Defs.S8a.Coords
import Mathlib.Tactic.Ring

/-! # The mass projection in the quadratic remainder after one step -/

open Finset Matrix

namespace Phi44.Proofs

/-- Subtracting a trial mass before projecting onto zero total gives the same
quadratic remainder as subtracting the fitted mass (paper lines 2090–2094). -/
public theorem stepC_mass_projection {b m N : ℕ} [NeZero b] [NeZero N]
    {θ t : ℝ} {H : TorusField N → ℝ} {ν r g : ℝ}
    (hc : IsCoords b m N θ t H ν r g)
    (ht : matrixTotal (refInvDerivT b m N ν t) ≠ 0) (u : ℝ) :
    let T := refInvDerivT b m N ν t
    let B := coordB b m N t H ν - u • T
    coordF2 b m N t H ν r = B - (matrixTotal B / matrixTotal T) • T := by
  intro T B
  have hm : matrixTotal B = matrixTotal (coordB b m N t H ν) - u * matrixTotal T := by
    simp only [B, matrixTotal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
  have hr : ν * r * matrixTotal T = matrixTotal (coordB b m N t H ν) :=
    hc.2.2.2.2.2.1
  have hu : matrixTotal B / matrixTotal T = ν * r - u := by
    rw [hm, ← hr]
    exact (div_eq_iff ht).2 (by ring)
  ext x y
  rw [hu]
  simp only [B, coordF2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change _ - (ν * r) * T x y = _ - u * T x y - (ν * r - u) * T x y
  ring

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {t ν ν' u : ℝ} {H : TorusField N → ℝ}

/-- The exact correction to the centered Hessian on changing stiffness.
The last two differences have total zero when the reference totals agree. -/
public theorem stepC_move_mass_projection
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hF : coordB b m N t H ν - u • refInvDerivT b m N ν t = F) :
    coordB b m N t H ν' - u • refInvDerivT b m N ν' t =
      F + (refAvgHessian b m N ν' t H - refAvgHessian b m N ν t H) -
        ((refCov b m N ν' t)⁻¹ - (refCov b m N ν t)⁻¹) -
        u • (refInvDerivT b m N ν' t - refInvDerivT b m N ν t) := by
  rw [← hF]
  ext x y
  simp only [coordB, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- At the level of totals only the change in the averaged Hessian survives
when the reference inverse and its mass derivative have stiffness-independent
totals (paper lines 2084–2086). -/
public theorem stepC_move_mass_total
    (hC : matrixTotal (refCov b m N ν' t)⁻¹ = matrixTotal (refCov b m N ν t)⁻¹)
    (hT : matrixTotal (refInvDerivT b m N ν' t) = matrixTotal (refInvDerivT b m N ν t)) :
    matrixTotal (coordB b m N t H ν' - u • refInvDerivT b m N ν' t) =
      matrixTotal (coordB b m N t H ν - u • refInvDerivT b m N ν t) +
        matrixTotal (refAvgHessian b m N ν' t H - refAvgHessian b m N ν t H) := by
  simp only [matrixTotal, coordB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hC hT ⊢
  rw [hC, hT]
  ring

/-- Contracting a translation invariant zero-total matrix with a map sending
constant fields to constant fields preserves its zero total (paper line 2059). -/
public theorem stepC_contract_zero_total {N P : ℕ} [NeZero N] [NeZero P]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (J : Matrix (TorusSite N) (TorusSite P) ℝ)
    (hF : MatrixTranslationInvariant F) (ht : matrixTotal F = 0)
    (u : ℝ) (hJ : J *ᵥ (fun _ => 1) = fun _ => u) :
    matrixTotal (Jᵀ * F * J) = 0 := by
  have hrow (x : TorusSite N) : (F *ᵥ (fun _ => 1)) x = 0 := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [← Equiv.sum_comp (Equiv.addRight x) (F x)]
    calc
      _ = ∑ i, F 0 i := sum_congr rfl fun i _ => by
        simpa only [Equiv.coe_addRight, zero_add] using hF x 0 i
      _ = 0 := ht
  have hFu : F *ᵥ (fun _ => u) = (fun _ => 0) := by
    ext x
    have hz := hrow x
    simp only [Matrix.mulVec, dotProduct, mul_one] at hz
    simp only [Matrix.mulVec, dotProduct, ← sum_mul, hz, zero_mul]
  have hzero : (Jᵀ * F * J) *ᵥ (fun _ => 1) = fun _ => 0 := by
    rw [← Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec, hFu]
    ext y
    simp only [Matrix.mulVec, dotProduct, mul_zero, sum_const_zero]
  simpa only [matrixTotal, Matrix.mulVec, dotProduct, mul_one] using congrFun hzero 0

end Phi44.Proofs
