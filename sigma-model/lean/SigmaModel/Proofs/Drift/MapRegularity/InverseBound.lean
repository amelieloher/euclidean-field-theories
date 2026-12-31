module

public import SigmaModel.Proofs.Drift.MapRegularity.Inverse
public import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weighted inverse entry bounds for `DriftMapRegularity`

Each inverse derivative at L2348 is a product of localized kernels.
The row and column bounds multiply at the same exponential rate.
-/

public section

open scoped Matrix.Norms.Operator

namespace SigmaModel.DriftMapRegularity

private theorem matrix_mul_bound {X : Type} [Fintype X] {d : X → X → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    {C D : Matrix X X ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hC : Bg.KernelBound d a C r r) (hD : Bg.KernelBound d a D s s) :
    Bg.KernelBound d a (C * D) (r * s) (r * s) := by
  have h := (Bg.KernelProduct.proof X X X ℝ d d d a C D r r s s
    ha hr hr hs hs hd hd ht hC hD).2
  have hm : (fun x z => ∑' y, C x y * D y z) = (C * D : Matrix X X ℝ) := by
    funext x z
    exact tsum_fintype _
  rwa [hm] at h

private theorem matrix_insertions_bound {X : Type} [Fintype X] [DecidableEq X]
    {d : X → X → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    {C B : Matrix X X ℝ} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hC : Bg.KernelBound d a C M M) (hB : Bg.KernelBound d a B D D) (j : ℕ) :
    Bg.KernelBound d a ((C * B) ^ j * C) (M * (M * D) ^ j) (M * (M * D) ^ j) := by
  induction j with
  | zero => simpa only [pow_zero, one_mul, mul_one] using hC
  | succ j ih =>
    rw [pow_succ', Matrix.mul_assoc]
    have h := matrix_mul_bound ha hd ht (mul_nonneg hM hD) (by positivity)
      (matrix_mul_bound ha hd ht hM hD hC hB) ih
    convert h using 1 <;> rw [pow_succ'] <;> ring

theorem inverse_entry_bound {X : Type} [Fintype X] [DecidableEq X] {d : X → X → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (A B : Matrix X X ℝ) (u : ℝ) (hA : IsUnit (A + u • B)) {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hC : Bg.KernelBound d a ((A + u • B)⁻¹ : Matrix X X ℝ) M M)
    (hB : Bg.KernelBound d a B D D)
    (j : ℕ) (x y : X) :
    Real.exp (a * d x y) *
      |iteratedDeriv j (fun v : ℝ => (A + v • B)⁻¹ x y) u| ≤
        (j.factorial : ℝ) * M ^ (j + 1) * D ^ j := by
  let C := (A + u • B)⁻¹
  let ev := (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap
  have hj := iteratedDeriv_inverse_line ev A B u hA j
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at hj
  change iteratedDeriv j (fun v : ℝ => (A + v • B)⁻¹ x y) u =
    (j.factorial : ℝ) * ((-1 : ℝ) ^ j * ((C * B) ^ j * C) x y) at hj
  change Bg.KernelBound d a C M M at hC
  have hi := matrix_insertions_bound ha hd ht hM hD hC hB j
  have hw : Real.exp (a * d x y) * |((C * B) ^ j * C) x y| ≤ M * (M * D) ^ j := by
    rw [← Real.norm_eq_abs]
    exact ((hi.1 x).1.le_tsum y (fun z _ => by positivity)).trans (hi.1 x).2
  rw [hj, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans_eq ?_
  rw [pow_succ', mul_pow]
  ring

end SigmaModel.DriftMapRegularity
