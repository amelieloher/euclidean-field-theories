module

public import SigmaModel.Proofs.Drift.OneStep.SchurLineBounds
public import SigmaModel.Proofs.Drift.OneStep.CoordinateScalars
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth scalar Schur matrix in affine coordinates

L2348 and L2418. The localized scalar directions have absolute
folds, hence finite precision depends affinely on the coordinates.
Invertibility at a point gives joint differentiability there.
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

@[expose] def scalarFamily {J : Type} [Fintype J] (k : Lattice → ℝ)
    (v : J → Lattice → ℝ) (u : J → ℝ) : Lattice → ℝ :=
  k + ∑ j, u j • v j

theorem scalarFamily_line {J : Type} [Fintype J] (k : Lattice → ℝ)
    (v : J → Lattice → ℝ) (u w : J → ℝ) (t : ℝ) :
    scalarFamily k v (u + t • w) = scalarFamily k v u + t • (∑ j, w j • v j) := by
  funext x
  simp only [scalarFamily, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem fold_conv_family {J X : Type} [Fintype J] [AddCommGroup X]
    (P : Periods X) (k : Lattice → ℝ) (v : J → Lattice → ℝ)
    (hk : Summable (fun x => |k x|)) (hv : ∀ j, Summable (fun x => |v j x|))
    (u : J → ℝ) (x y : X) :
    foldKernel P.lift P.proj (convKer (scalarFamily k v u)) x y =
      foldKernel P.lift P.proj (convKer k) x y +
        ∑ j, u j * foldKernel P.lift P.proj (convKer (v j)) x y := by
  let Z := {z : Lattice // P.proj z = y}
  have hi : Function.Injective (fun z : Z => z.val - P.lift x) :=
    fun a b h => Subtype.ext (sub_left_inj.mp h)
  have hs : Summable (fun z : Z => k (z.val - P.lift x)) := hk.of_abs.comp_injective hi
  have hs' (j : J) : Summable (fun z : Z => u j * v j (z.val - P.lift x)) :=
    ((hv j).of_abs.comp_injective hi).mul_left (u j)
  simp only [foldKernel, convKer, scalarFamily, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Summable.tsum_add hs (summable_sum (s := Finset.univ) fun j _ => hs' j),
    Summable.tsum_finsetSum
    (fun j _ => hs' j)]
  exact congrArg (fun r => (∑' z : Z, k (z.val - P.lift x)) + r)
    (Finset.sum_congr rfl fun j _ => tsum_mul_left)

theorem square_schur_family_smooth {J : Type} [Fintype J]
    {φ : ℝ → ℝ} {L : ℕ} [NeZero L] (s : ℕ)
    (k : Lattice → ℝ) (v : J → Lattice → ℝ)
    (hk : Summable (fun x => |k x|)) (hv : ∀ j, Summable (fun x => |v j x|))
    (u : J → ℝ) (x y : Site (s+3) (s+3)) (n : ℕ) :
    let P := Periods.square (L * (s+3)) (L * (s+3))
    let V := DriftWard.squarePeriods s
    let Q := driftAverageMatrix (ordinaryGrid φ L) P V
    IsUnit (Matrix.of (foldKernel P.lift P.proj (convKer (scalarFamily k v u))) + Qᵀ * Q) →
    ContDiffAt ℝ n (fun w => squareSchur φ L s (scalarFamily k v w) x y) u := by
  intro P V Q hu
  let H (w : J → ℝ) : Matrix (Site (L * (s+3)) (L * (s+3)))
      (Site (L * (s+3)) (L * (s+3))) ℝ :=
    Matrix.of (foldKernel P.lift P.proj (convKer k)) +
      (∑ j, w j • Matrix.of (foldKernel P.lift P.proj (convKer (v j)))) + Qᵀ * Q
  have hH (w : J → ℝ) : H w =
      Matrix.of (foldKernel P.lift P.proj (convKer (scalarFamily k v w))) + Qᵀ * Q := by
    ext a b
    simp [H, Matrix.sum_apply, fold_conv_family P k v hk hv w a b]
  have hS : ContDiffAt ℝ n H u := by
    exact (contDiffAt_const.add (ContDiffAt.sum fun j _ =>
      ((ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).smul
        contDiffAt_const)).add contDiffAt_const
  have hU : IsUnit (H u) := hH u ▸ hu
  have hInv : ContDiffAt ℝ n (fun w => (H w)⁻¹) u := by
    obtain ⟨U, hU⟩ := hU
    have h : ContDiffAt ℝ n (Ring.inverse : Matrix _ _ ℝ → Matrix _ _ ℝ) (H u) :=
      hU ▸ contDiffAt_ringInverse ℝ U
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact h.comp u hS
  have hEntry (a b) : ContDiffAt ℝ n (fun w => (H w)⁻¹ a b) u :=
    (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.contDiff.contDiffAt.comp u hInv
  have he : (fun w => squareSchur φ L s (scalarFamily k v w) x y) =
      fun w => (1 : Matrix (Site (s+3) (s+3)) (Site (s+3) (s+3)) ℝ) x y -
        ∑ z, ∑ a, Q x a * (H w)⁻¹ a z * Q y z := by
    funext w
    simp [squareSchur, P, V, Q, hH, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [he]
  exact contDiffAt_const.sub (ContDiffAt.sum fun z _ => ContDiffAt.sum fun a _ =>
    (contDiffAt_const.mul (hEntry a z)).mul contDiffAt_const)

end SigmaModel.DriftMapOneStepBounds
