module

public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S7.Entry.Jets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Derivatives of the quadratic and quartic terms in the expansion -/

open Finset Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g : ℝ}

private noncomputable def rowMap (x : TorusSite (b ^ m * N)) :
    TorusField N →L[ℝ] ℝ :=
  ∑ y, condMean b 0 m N ν t x y • ContinuousLinearMap.proj y

private theorem rowMap_apply (x : TorusSite (b ^ m * N)) (z : TorusField N) :
    rowMap (b := b) (ν := ν) (t := t) x z = (condMean b 0 m N ν t *ᵥ z) x := by
  simp [rowMap, Matrix.mulVec, dotProduct, smul_eq_mul]

/-- The quartic Wick term is smooth at every order. -/
public theorem stepCCont_quartic_smooth :
    ContDiff ℝ ∞ (quarticPart b m N ν t g) := by
  unfold quarticPart
  simp_rw [← rowMap_apply (ν := ν) (t := t)]
  exact contDiff_const.mul (ContDiff.sum fun x _ =>
    ((rowMap x).contDiff.pow 4).sub (contDiff_const.mul ((rowMap x).contDiff.pow 2)))

private theorem iteratedFDeriv_row_pow {k j : ℕ} (hj : j < k)
    (x : TorusSite (b ^ m * N)) (z : TorusField N) :
    iteratedFDeriv ℝ k (fun y => (rowMap (b := b) (ν := ν) (t := t) x y)^j) z = 0 := by
  let L := rowMap (b := b) (ν := ν) (t := t) x
  have hs : ContDiff ℝ k (fun y : ℝ => y^j) := contDiff_id.pow _
  rw [show (fun y => (rowMap (b := b) (ν := ν) (t := t) x y)^j) = (fun y : ℝ => y^j) ∘ L from rfl,
    L.iteratedFDeriv_comp_right hs (i := k) (x := z) le_rfl]
  ext v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow]
  simp [hj]

/-- At every order above four, the quartic term contributes zero. -/
public theorem stepCCont_quartic_deriv_zero {k : ℕ} (hk : 4 < k) (z : TorusField N) :
    iteratedFDeriv ℝ k (quarticPart b m N ν t g) z = 0 := by
  unfold quarticPart
  simp_rw [← rowMap_apply (ν := ν) (t := t)]
  have hs (x : TorusSite (b ^ m * N)) (j : ℕ) :
      ContDiff ℝ k (fun y => (rowMap (b := b) (ν := ν) (t := t) x y)^j) :=
    ((rowMap x).contDiff.pow _)
  have he (x : TorusSite (b ^ m * N)) :
      iteratedFDeriv ℝ k (fun y => (rowMap (b := b) (ν := ν) (t := t) x y)^4 -
        (6 * levelZeroCov b m N ν t x x) * (rowMap (b := b) (ν := ν) (t := t) x y)^2) z = 0 := by
    change iteratedFDeriv ℝ k (fun y => (rowMap (b := b) (ν := ν) (t := t) x y)^4 -
        (6 * levelZeroCov b m N ν t x x) • (rowMap (b := b) (ν := ν) (t := t) x y)^2) z = 0
    rw [fun_iteratedFDeriv_sub_apply (hs x 4).contDiffAt ((hs x 2).const_smul _).contDiffAt,
      iteratedFDeriv_row_pow hk, iteratedFDeriv_const_smul_apply' (hs x 2).contDiffAt,
      iteratedFDeriv_row_pow (show 2 < k by omega), smul_zero, sub_zero]
  let a := ν ^ 2 * g / 4
  change iteratedFDeriv ℝ k (fun y => a • ∑ x, ((rowMap (b := b) (ν := ν) (t := t) x y)^4 -
        (6 * levelZeroCov b m N ν t x x) * (rowMap (b := b) (ν := ν) (t := t) x y)^2)) z = 0
  have hsum : ContDiff ℝ k (fun y => ∑ x, ((rowMap (b := b) (ν := ν) (t := t) x y)^4 -
        (6 * levelZeroCov b m N ν t x x) * (rowMap (b := b) (ν := ν) (t := t) x y)^2)) :=
    ContDiff.sum fun x _ => (hs x 4).sub (contDiff_const.mul (hs x 2))
  rw [iteratedFDeriv_const_smul_apply' hsum.contDiffAt, iteratedFDeriv_fun_sum_apply]
  · simp only [he, sum_const_zero, smul_zero]
  · exact fun x _ => ((hs x 4).sub (contDiff_const.mul (hs x 2))).contDiffAt

/-- At every order above two, a quadratic energy contributes zero. -/
public theorem stepCCont_quad_deriv_zero {k : ℕ} (hk : 3 ≤ k)
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (z : TorusField N) :
    iteratedFDeriv ℝ k (fun y : TorusField N => 1 / 2 * (y ⬝ᵥ (A *ᵥ y))) z = 0 := by
  have he : (fun y : TorusField N => 1 / 2 * (y ⬝ᵥ (A *ᵥ y))) =
      Entry.siteEnergy A (fun _ => 0) := by
    funext y
    simp [Entry.siteEnergy, div_eq_mul_inv, mul_comm]
  rw [he]
  ext v
  rw [Entry.siteEnergy_iteratedFDeriv A contDiff_const hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [iteratedDeriv_fun_const_zero, zero_mul, sum_const_zero, _root_.zero_apply]

end Phi44.Proofs
