module

public import SigmaModel.Defs.Obs.Edges
public import SigmaModel.Proofs.Obs.Window.Decay

/-! A principal inverse compared to the full inverse, for LowKernelRows (L2040–L2048). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical ObsWindow
open scoped Matrix

/-- Residual of a column of the full inverse on a principal restriction.
Only the perturbation of the precision and the omitted covariance tail enter the bound. -/
theorem restricted_residual {V : Type} {A D C : V → V → ℝ} {B U t τ : ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hA : ∀ i, Summable (fun j => |A i j|) ∧ ∑' j, |A i j| ≤ B)
    (hC : ∀ j, Summable (fun i => |C i j|) ∧ ∑' i, |C i j| ≤ U)
    (hAC : kerMul A C = kerOne)
    (hAD : ∀ i j, |D i j - A i j| ≤ t)
    (S : Finset V) (x y : S) (hTail : ∀ j ∉ S, |C j x| ≤ τ) :
    |(∑ j : S, D y j * C j x) - kerOne (y : V) (x : V)| ≤ t * U + B * τ := by
  let f (j : V) := A y j * C j x
  let g (j : V) := if j ∈ S then D y j * C j x else 0
  have hCentry (j : V) : |C j x| ≤ U :=
    ((hC x).1.le_tsum j (fun _ _ => abs_nonneg _)).trans (hC x).2
  have hf : Summable (fun j => |f j|) :=
    ((hA y).1.mul_right U).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
      rw [show f j = _ from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCentry j) (abs_nonneg _)
  have hg : Summable g := summable_of_ne_finset_zero (s := S) (fun j hj => by simp [g, hj])
  have hfg (j : V) : |g j - f j| ≤ t * |C j x| + |A y j| * τ := by
    by_cases hj : j ∈ S
    · simp only [g, f, hj, ite_true, ← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hAD y j) (abs_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [g, f, hj, ite_false, zero_sub, abs_neg, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hTail j hj) (abs_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
  have hmajor := ((hC x).1.mul_left t).add ((hA y).1.mul_right τ)
  have hd := hmajor.of_nonneg_of_le (fun _ => abs_nonneg _) hfg
  have he : (∑ j : S, D y j * C j x) = ∑' j, g j := by
    rw [tsum_eq_sum (s := S) (fun j hj => by simp [g, hj]),
      sum_sites S (fun j => D y j * C j x)]
    exact Finset.sum_congr rfl fun j hj => by simp [g, hj]
  have he' : (∑' j, f j) = kerOne (y : V) (x : V) := congrFun (congrFun hAC y) x
  rw [he, ← he', ← hg.tsum_sub (hf.of_norm_bounded fun _ => (Real.norm_eq_abs _).le)]
  calc
    _ ≤ ∑' j, |g j - f j| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (by simpa only [Real.norm_eq_abs] using hd :
          Summable fun j => ‖g j - f j‖)
    _ ≤ ∑' j, (t * |C j x| + |A y j| * τ) := hd.tsum_le_tsum hfg hmajor
    _ = t * (∑' j, |C j x|) + (∑' j, |A y j|) * τ := by
      rw [((hC x).1.mul_left t).tsum_add ((hA y).1.mul_right τ), tsum_mul_left,
        tsum_mul_right]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hC x).2 ht)
      (mul_le_mul_of_nonneg_right (hA y).2 hτ)

/-- Multiplication by the inverse transfers a bounded principal residual to an entry error. -/
theorem principal_inverse_error {V : Type} [DecidableEq V] {A d C : V → V → ℝ}
    {cs Cs a r N t : ℝ} (hA : IsWindowPrecision A d cs Cs a r) (hcs : 0 < cs)
    (S : Finset V) (x : S) (ht : 0 ≤ t)
    (hInv : ∀ y : S, ∑ j : S, |(precision A S 0)⁻¹ y j| ≤ N)
    (hR : ∀ y : S, |(∑ j : S, A y j * C j x) - kerOne (y : V) (x : V)| ≤ t)
    (y : S) :
    |(precision A S 0)⁻¹ y x - C y x| ≤ N * t := by
  let P := precision A S 0
  let Q : Matrix S S ℝ := Matrix.of fun i j => C i j
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (precision_posDef hA hcs S 0 le_rfl).isUnit
  have he : P⁻¹ - Q = P⁻¹ * (1 - P * Q) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← mul_assoc, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mul]
  have hr (i : S) : |(1 - P * Q) i x| ≤ t := by
    rw [Matrix.sub_apply, abs_sub_comm, Matrix.mul_apply]
    by_cases hx : (i : V) = x
    · simpa only [P, Q, precision_apply, ite_self, add_zero, kerOne, Matrix.one_apply,
        Matrix.of_apply, Subtype.ext_iff, hx, ite_true] using hR i
    · simpa only [P, Q, precision_apply, ite_self, add_zero, kerOne, Matrix.one_apply,
        Matrix.of_apply, Subtype.ext_iff, hx, ite_false] using hR i
  change |P⁻¹ y x - Q y x| ≤ _
  rw [← Matrix.sub_apply, he, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : S, |P⁻¹ y i| * t := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
    _ = (∑ i : S, |P⁻¹ y i|) * t := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hInv y) ht

end SigmaModel.LowKernelEstimates
