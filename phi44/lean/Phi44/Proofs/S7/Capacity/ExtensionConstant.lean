module

public import Phi44.Proofs.S7.Capacity.GridKernel
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.Capacity.Perturbation
import Phi44.Proofs.S7.Coercive.Forms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant mode of the extension

Paper lines 1062–1064. The extension maps constants to constants. The
deviation from the identity after scaling by the block side is
controlled by the rescaled zero-momentum eigenvalue of the precision.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- The extension of a constant field is constant, with the factor in
paper line 1064. -/
public theorem capacity_extension_constant_of (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b)
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (hS : IsConvolution S)
    (hInv : IsUnit (S + (blockAvg b N)ᵀ * blockAvg b N).det) (h : ℝ) :
    capacityExtensionMatrix S *ᵥ (fun _ => h) =
      fun _ => h / ((b : ℝ) * (1 + (b : ℝ) ^ 2 * ∑ z, S 0 z)) := by
  let T := blockAvg b N
  let A := S + Tᵀ * T
  let e : TorusField (b * N) := fun _ => 1
  let e' : TorusField N := fun _ => 1
  let a := ∑ z, S 0 z
  have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hT1 : T *ᵥ e = (b : ℝ) • e' := by
    funext y
    have hh := hT b hb N 0 0 y
    have hw : wavePhase (0 : TorusSite N) y = 0 := by simp [wavePhase, ZMod.val_zero]
    have hf : aliasF b (torusMomentum (0 : TorusSite N)) 0 = 1 := by
      simp [aliasF, aliasMomentum, aliasFactor, torusMomentum, ZMod.val_zero]
    simp [hw, hf, ZMod.val_zero] at hh
    simpa only [T, e, e', Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.ofReal_re, Complex.natCast_re] using congrArg Complex.re hh
  have hG1 : (Tᵀ * T) *ᵥ e = ((b : ℝ) ^ 2)⁻¹ • e := by
    funext x
    simpa only [T, e, Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] using
      blockAvg_gram_row_sum hT b N hb x
  have hTt1 : Tᵀ *ᵥ e' = ((b : ℝ) ^ 3)⁻¹ • e := by
    rw [← Matrix.mulVec_mulVec, hT1, Matrix.mulVec_smul] at hG1
    funext x
    have hGx := congrFun hG1 x
    simp only [Pi.smul_apply, smul_eq_mul, e, mul_one] at hGx ⊢
    apply (mul_left_cancel₀ hb₀)
    rw [hGx]
    field_simp [hb₀]
  have hS1 : S *ᵥ e = a • e := by
    funext x
    simp only [Matrix.mulVec, dotProduct, e, Pi.smul_apply, smul_eq_mul, mul_one, a]
    rw [← Equiv.sum_comp (Equiv.addRight x) (S x)]
    exact sum_congr rfl fun z _ => by simpa only [zero_add, Equiv.coe_addRight] using hS x 0 z
  have hA1 : A *ᵥ e = (a + ((b : ℝ) ^ 2)⁻¹) • e := by
    rw [show A = S + Tᵀ * T by rfl, add_mulVec, hS1, hG1, add_smul]
  have hsolve : A⁻¹ *ᵥ (A *ᵥ e) = e := by
    rw [Matrix.mulVec_mulVec, nonsing_inv_mul A hInv, one_mulVec]
  have ha : a + ((b : ℝ) ^ 2)⁻¹ ≠ 0 := by
    intro hz
    rw [hA1, hz, zero_smul, mulVec_zero] at hsolve
    exact zero_ne_one (congrFun hsolve 0)
  rw [hA1, Matrix.mulVec_smul] at hsolve
  have ha1 : 1 + (b : ℝ) ^ 2 * a ≠ 0 := by
    have he : 1 + (b : ℝ) ^ 2 * a = (b : ℝ) ^ 2 * (a + ((b : ℝ) ^ 2)⁻¹) := by
      field_simp [hb₀]
      ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hb₀) ha
  have hAe : A⁻¹ *ᵥ e = (a + ((b : ℝ) ^ 2)⁻¹)⁻¹ • e := by
    calc
      _ = (a + ((b : ℝ) ^ 2)⁻¹)⁻¹ • ((a + ((b : ℝ) ^ 2)⁻¹) • (A⁻¹ *ᵥ e)) := by
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = _ := congrArg _ hsolve
  have hh : (fun _ : TorusSite N => h) = h • e' := by
    funext x
    simp only [e', Pi.smul_apply, smul_eq_mul, mul_one]
  rw [hh]
  change (A⁻¹ * Tᵀ) *ᵥ (h • e') = _
  simp only [← mulVec_mulVec, Matrix.mulVec_smul, hTt1, hAe]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, e, mul_one]
  field_simp [hb₀, ha, ha1]
  ring

end Phi44.Proofs
