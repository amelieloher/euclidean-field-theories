module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute weighted sums of rows
For LiftRowCancellation, L4184–L4188.
-/

public section

namespace SigmaModel.LiftRowCancellation

/-- Summable bounds on finite weighted row sums give absolute summability
on the product of the two index sets. -/
theorem weighted_family_summable {I J : Type*} {F : I → J → ℝ} {w : J → ℝ}
    (hw : ∀ y, 0 ≤ w y) {M : I → ℝ} (hM : Summable M)
    (hF : ∀ x (S : Finset J), ∑ y ∈ S, w y * |F x y| ≤ M x) :
    Summable (fun p : I × J => w p.2 * |F p.1 p.2|) := by
  have h0 (x : I) (y : J) : 0 ≤ w y * |F x y| :=
    mul_nonneg (hw y) (abs_nonneg _)
  have hs (x : I) := summable_of_sum_le (h0 x) (hF x)
  exact (summable_prod_of_nonneg (fun p => h0 p.1 p.2)).2
    ⟨hs, hM.of_nonneg_of_le (fun x => tsum_nonneg (h0 x))
      (fun x => (hs x).tsum_le_of_sum_le (hF x))⟩

/-- The weighted norm of a sum of absolutely bounded rows. -/
theorem weighted_family_bound {I J : Type*} {F : I → J → ℝ} {w : J → ℝ}
    (hw : ∀ y, 0 < w y) {M : I → ℝ} (hM : Summable M)
    (hF : ∀ x (S : Finset J), ∑ y ∈ S, w y * |F x y| ≤ M x)
    (S : Finset J) :
    ∑ y ∈ S, w y * |∑' x, F x y| ≤ ∑' x, M x := by
  have hs := weighted_family_summable (fun y => (hw y).le) hM hF
  have hc (y : J) : Summable (fun x => |F x y|) :=
    (summable_mul_left_iff (hw y).ne').mp (hs.prod_symm.prod_factor y)
  have hle (y : J) : w y * |∑' x, F x y| ≤ ∑' x, w y * |F x y| := by
    rw [tsum_mul_left]
    have hnorm : Summable (fun x => ‖F x y‖) := by
      simpa only [Real.norm_eq_abs] using hc y
    have h := norm_tsum_le_tsum_norm hnorm
    rw [Real.norm_eq_abs] at h
    simp only [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_left h (hw y).le
  calc
    _ ≤ ∑ y ∈ S, ∑' x, w y * |F x y| := Finset.sum_le_sum fun y _ => hle y
    _ ≤ ∑' y, ∑' x, w y * |F x y| :=
      hs.prod_symm.prod.sum_le_tsum S fun y _ => tsum_nonneg fun x =>
        mul_nonneg (hw y).le (abs_nonneg _)
    _ = ∑' x, ∑' y, w y * |F x y| := hs.tsum_comm
    _ ≤ ∑' x, M x := hs.prod.tsum_le_tsum
      (fun x => (hs.prod_factor x).tsum_le_of_sum_le (hF x)) hM

/-- A test dominated by the row weight can be summed after or before the row sum. -/
theorem weighted_family_hasSum {I J : Type*} {F : I → J → ℝ} {w v : J → ℝ}
    (hs : Summable (fun p : I × J => w p.2 * |F p.1 p.2|))
    (hv : ∀ y, |v y| ≤ w y) {a : I → ℝ} {b : ℝ}
    (ha : ∀ x, HasSum (fun y => F x y * v y) (a x)) (hb : HasSum a b) :
    HasSum (fun y => (∑' x, F x y) * v y) b := by
  have h : Summable (fun p : I × J => F p.1 p.2 * v p.2) :=
    Summable.of_norm_bounded hs fun p => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm (w p.2)]
      exact mul_le_mul_of_nonneg_left (hv p.2) (abs_nonneg _)
  have he : (∑' y, ∑' x, F x y * v y) = b := by
    rw [h.tsum_comm]
    simp only [fun x => (ha x).tsum_eq, hb.tsum_eq]
  have hsum : HasSum (fun y => ∑' x, F x y * v y) (∑' y, ∑' x, F x y * v y) :=
    h.prod_symm.prod.hasSum
  rw [he] at hsum
  simpa only [tsum_mul_right] using hsum

end SigmaModel.LiftRowCancellation
