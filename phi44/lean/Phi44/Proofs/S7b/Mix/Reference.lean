module

public import Phi44.Defs.S7.Reference
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-!
# Symmetry and translation invariance of the reference precision

Translations at level `m` act at level zero by their images under `scaleSite (b ^ m)`.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem mix_scaleSite_add {N : ℕ} [NeZero N] (s : ℕ) (x y : TorusSite N) :
    scaleSite s (x + y) = scaleSite s x + scaleSite s y := by
  ext i
  change (((x i + y i).val * s : ℕ) : ZMod (s * N)) =
    (((x i).val * s : ℕ) : ZMod (s * N)) + (((y i).val * s : ℕ) : ZMod (s * N))
  rw [← Nat.cast_add, ← Nat.add_mul, ZMod.val_add, ZMod.natCast_eq_natCast_iff]
  change ((x i).val + (y i).val) % N * s % (s * N) =
    ((x i).val + (y i).val) * s % (s * N)
  rw [Nat.mul_comm s N, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]

private theorem mix_blockAvg_submatrix {N : ℕ} [NeZero N] (s : ℕ) (a : TorusSite N) :
    (blockAvg s N).submatrix (Equiv.addRight a) (Equiv.addRight (scaleSite s a)) =
      blockAvg s N := by
  ext y x
  have hd : torusDistInf (x + scaleSite s a) (scaleSite s (y + a)) =
      torusDistInf x (scaleSite s y) := by
    rw [mix_scaleSite_add]
    simp only [torusDistInf, cdist, Pi.add_apply, add_sub_add_right_eq_sub]
  simp only [submatrix_apply, Equiv.coe_addRight, blockAvg, of_apply, inBlock, hd]

private theorem mix_laplacian_submatrix {N : ℕ} [NeZero N] (a : TorusSite N) :
    (laplacian N).submatrix (Equiv.addRight a) (Equiv.addRight a) = laplacian N := by
  ext x y
  have hplus (k : Fin 4) : y + a = x + a + unitSite k ↔ y = x + unitSite k := by
    rw [add_right_comm, add_right_cancel_iff]
  have hminus (k : Fin 4) : y + a = x + a - unitSite k ↔ y = x - unitSite k := by
    rw [add_sub_right_comm, add_right_cancel_iff]
  simp only [submatrix_apply, Equiv.coe_addRight, laplacian, of_apply, hplus, hminus,
    add_right_cancel_iff]

private theorem mix_refEnergy_submatrix {N : ℕ} [NeZero N] (b : ℕ) [NeZero b]
    (m : ℕ) (ν t : ℝ) (a : TorusSite (b ^ m * N)) :
    (refEnergy b m N ν t).submatrix (Equiv.addRight a) (Equiv.addRight a) =
      refEnergy b m N ν t := by
  let e := Equiv.addRight a
  have hl : (laplacian (b ^ m * N)).submatrix e e = laplacian (b ^ m * N) :=
    mix_laplacian_submatrix a
  have hs : (smoothing (b ^ m * N)).submatrix e e = smoothing (b ^ m * N) := by
    unfold smoothing
    change (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ).submatrix e e +
      (64 : ℝ)⁻¹ • (laplacian (b ^ m * N)).submatrix e e = _
    rw [submatrix_one_equiv, hl]
  unfold refEnergy
  change ν • ((-laplacian (b ^ m * N) * (smoothing (b ^ m * N))⁻¹).submatrix e e) +
    (t / ((b : ℝ) ^ m) ^ 2) • (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ).submatrix e e = _
  rw [← submatrix_mul_equiv _ _ e e e, ← inv_submatrix_equiv, submatrix_one_equiv, hs]
  change ν • (-(laplacian (b ^ m * N)).submatrix e e * (smoothing (b ^ m * N))⁻¹) + _ = _
  rw [hl]

public theorem mix_refPrecision_isConvolution {N : ℕ} [NeZero N] (b : ℕ) [NeZero b]
    (m : ℕ) (ν t : ℝ) : IsConvolution ((refCov b m N ν t)⁻¹) := by
  intro a x y
  let e := Equiv.addRight a
  let e₀ := Equiv.addRight (scaleSite (b ^ m) a)
  let T := blockAvg (b ^ m) N
  let A := refEnergy b m N ν t
  have hT : T.submatrix e e₀ = T := mix_blockAvg_submatrix _ a
  have hTt : Tᵀ.submatrix e₀ e = Tᵀ := congrArg transpose hT
  have hA : A.submatrix e₀ e₀ = A := mix_refEnergy_submatrix b m ν t (scaleSite (b ^ m) a)
  have hc : (refCov b m N ν t).submatrix e e = refCov b m N ν t := by
    change (T * A⁻¹ * Tᵀ).submatrix e e + tau b m •
      (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix e e = _
    rw [← submatrix_mul_equiv _ _ e e₀ e, ← submatrix_mul_equiv _ _ e e₀ e₀,
      ← inv_submatrix_equiv, hA, hT, hTt, submatrix_one_equiv]
    rfl
  have hinv : ((refCov b m N ν t)⁻¹).submatrix e e = (refCov b m N ν t)⁻¹ := by
    rw [← inv_submatrix_equiv, hc]
  exact congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => M x y) hinv

public theorem mix_refPrecision_isSymm {N : ℕ} [NeZero N] (b : ℕ) [NeZero b]
    (m : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) : ((refCov b m N ν t)⁻¹).IsSymm :=
  (Matrix.isHermitian_iff_isSymm.mp ((referenceMatricesPosDef N).2 b m ν t hν ht).2.isHermitian).inv

end Phi44.Proofs
