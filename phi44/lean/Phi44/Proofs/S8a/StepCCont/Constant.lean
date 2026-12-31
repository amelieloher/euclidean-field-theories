module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S7b.Mix.Reference
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete

/-! # The constant mode of the one-link conditional mean -/

open Finset Matrix

namespace Phi44.Proofs

/-- The conditional mean maps constants to constants, preserving zero total
in the transported quadratic remainder (paper line 2059). -/
public theorem stepCCont_refJ_constant {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}
    (ho : Odd b) (hC : (refCov b m (b * N) ν t).PosDef)
    (htotal : 0 ≤ matrixTotal (refCov b m (b * N) ν t)⁻¹) :
    ∃ c : ℝ, refJ b m N ν t *ᵥ (fun _ => 1) = fun _ => c := by
  let T := blockAvg b N
  let P := (refCov b m (b * N) ν t)⁻¹
  let A := P + Tᵀ * T
  let f : TorusField (b * N) := fun _ => 1
  let d := matrixTotal P
  let q := d + (b : ℝ) * ((b : ℝ)^3)⁻¹
  let hp := gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave
  have hAdj : Tᵀ *ᵥ (fun _ => 1) = ((b : ℝ)^3)⁻¹ • f := by
    simpa only [T, f, Pi.smul_def, smul_eq_mul, mul_one] using blockAvg_transpose_const hp b N ho
  have hT : T *ᵥ f = (b : ℝ) • (fun _ => 1) := by
    simpa only [T, f, Pi.smul_def, smul_eq_mul, mul_one] using blockAvg_const hp b N ho
  have hP : P *ᵥ f = d • f := by
    funext x
    change (∑ y, P x y * 1) = d * 1
    simp only [mul_one, d, matrixTotal]
    rw [← Equiv.sum_comp (Equiv.addRight x) (P x)]
    exact sum_congr rfl fun y _ => by
      simpa only [P, Equiv.coe_addRight, zero_add] using
        mix_refPrecision_isConvolution b m ν t x 0 y
  have hAf : A *ᵥ f = q • f := by
    dsimp only [A, q]
    rw [add_mulVec, hP, ← mulVec_mulVec, hT, mulVec_smul, hAdj, smul_smul, add_smul]
  have hq : 0 < q := by
    have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    exact add_pos_of_nonneg_of_pos htotal (by positivity)
  have hA : A.PosDef :=
    hC.inv.add_posSemidef (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self T)
  have hAf' := congrArg (A⁻¹ *ᵥ ·) hAf
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA.isUnit),
    one_mulVec, mulVec_smul] at hAf'
  have hf : A⁻¹ *ᵥ f = q⁻¹ • f := by
    conv_rhs => rw [hAf', smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
  refine ⟨((b : ℝ)^3)⁻¹ * q⁻¹, ?_⟩
  change (A⁻¹ * Tᵀ) *ᵥ (fun _ => 1) = _
  rw [← mulVec_mulVec, hAdj, mulVec_smul, hf, smul_smul]
  funext x
  exact mul_one _

end Phi44.Proofs
