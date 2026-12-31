module

public import SigmaModel.Proofs.Drift.OneStep.FiniteInsertions
public import SigmaModel.Proofs.Drift.OneStep.SchurFamily

/-!
# Schur directions as finite insertions

L2406–L2408. The affine input fold is a matrix affine line, so
the inverse differentiation formula applies to its second derivative.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

theorem fold_conv_add_smul {X : Type} [AddCommGroup X] (P : Periods X)
    (k v : Lattice → ℝ) (hk : Summable (fun x => |k x|))
    (hv : Summable (fun x => |v x|)) (t : ℝ) :
    foldKernel P.lift P.proj (convKer (k+t • v)) =
      foldKernel P.lift P.proj (convKer k) + t • foldKernel P.lift P.proj (convKer v) := by
  funext x y
  have he : scalarFamily k (fun _ : Unit => v) (fun _ => t) = k+t • v := by
    simp [scalarFamily]
  rw [← he, fold_conv_family P k (fun _ : Unit => v) hk (fun _ => hv)]
  simp

theorem square_schur_affine_line {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    (s : ℕ) (k v : Lattice → ℝ) (hk : Summable (fun x => |k x|))
    (hv : Summable (fun x => |v x|)) (t : ℝ) :
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let Q := driftAverageMatrix (ordinaryGrid φ L) P (squarePeriods s)
    let K := Matrix.of (foldKernel P.lift P.proj (convKer k))
    let B := Matrix.of (foldKernel P.lift P.proj (convKer v))
    squareSchur φ L s (k+t • v) = 1-Q*(K+Qᵀ*Q+t • B)⁻¹*Qᵀ := by
  intro P Q K B
  have hFold : Matrix.of (foldKernel P.lift P.proj (convKer (k+t • v))) + Qᵀ*Q =
      K+Qᵀ*Q+t • B := by
    rw [fold_conv_add_smul P k v hk hv t]
    change K+t • B+Qᵀ*Q = K+Qᵀ*Q+t • B
    abel
  change 1-Q*(Matrix.of (foldKernel P.lift P.proj (convKer (k+t • v))) + Qᵀ*Q)⁻¹*Qᵀ = _
  rw [hFold]

theorem square_schur_second_insertion {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    (s : ℕ) (k v : Lattice → ℝ) (hk : Summable (fun x => |k x|))
    (hv : Summable (fun x => |v x|)) (x : Site (s+3) (s+3)) :
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let Q := driftAverageMatrix (ordinaryGrid φ L) P (squarePeriods s)
    let K := Matrix.of (foldKernel P.lift P.proj (convKer k))
    let B := Matrix.of (foldKernel P.lift P.proj (convKer v))
    let H := K+Qᵀ*Q
    IsUnit H →
    let C := H⁻¹
    squareSchurDirection φ L s k v 2 x / 2 = -(Q*(C*B*C*B*C)*Qᵀ) 0 x := by
  intro P Q K B H hH C
  have he : (fun t : ℝ => squareSchur φ L s (k+t • v) 0 x) =
      fun t => (1-Q*(H+t • B)⁻¹*Qᵀ : Matrix (Site (s+3) (s+3)) _ ℝ) 0 x := by
    funext t
    exact congrFun (congrFun (square_schur_affine_line (φ := φ) (L := L) s k v hk hv t) 0) x
  have h := (scalar_line_insertions Q K B hH 0 x).2
  change iteratedDeriv 2 (fun t : ℝ => (1-Q*(H+t • B)⁻¹*Qᵀ : Matrix (Site (s+3) (s+3)) _ ℝ) 0 x) 0 =
    -2*(Q*(C*B*C*B*C)*Qᵀ) 0 x at h
  change iteratedDeriv 2 (fun t : ℝ => squareSchur φ L s (k+t • v) 0 x) 0 / 2 = _
  rw [he,h]
  ring

end SigmaModel.DriftMapOneStepBounds
