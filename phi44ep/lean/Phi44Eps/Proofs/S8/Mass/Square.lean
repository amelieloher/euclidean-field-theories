module

public import Phi44Eps.Defs.Core.Kernels
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The square of a kernel with a power tail

Paper `paper/phi44eps.tex`, line 2427, for general kernels `J, D ≥ 0`. Let `J(m) ≤ C (J + D)(x)` if `|x| ≤ 2|m|`, `x ≠ 0`, and let `M` be a bound of the sum of `J`. Of two sites with the sum `x` one has at least half of the
length of `x`, so `(J J)(x) ≤ 2CM (J + D)(x)` for `x ≠ 0`, and `(J J)(0) ≤ M²` (`conv_le`). Hence the sum of `(J J) T`, `T ≥ 0`, is at most a constant times `T(0) + ∑ J T + ∑ D T` (`double_le`).
-/

public section

namespace Phi44Eps.Proofs.InsertionMass

variable {J D T : Site → ℝ} {M C B : ℝ}

private theorem siteNorm_le_split (x m : Site) : siteNorm x ≤ siteNorm (x - m) + siteNorm m := by
  have h : siteToSpace x = siteToSpace (x - m) + siteToSpace m := by ext k; simp [siteToSpace]
  rw [siteNorm, h]
  exact norm_add_le _ _

private theorem pointwise_le (hJ0 : ∀ m, 0 ≤ J m) (hD0 : ∀ m, 0 ≤ D m) (hC : 0 ≤ C) (hfar : ∀ x m : Site, x ≠ 0 → siteNorm x ≤ 2 * siteNorm m → J m ≤ C * (J x + D x))
    {x : Site} (hx : x ≠ 0) (m : Site) : J (x - m) * J m ≤ C * (J x + D x) * (J (x - m) + J m) := by
  have h2 := siteNorm_le_split x m
  have h3 := mul_nonneg hC (add_nonneg (hJ0 x) (hD0 x))
  rw [mul_add]
  rcases le_total (siteNorm m) (siteNorm (x - m)) with h | h
  · exact (mul_le_mul_of_nonneg_right (hfar x (x - m) hx (by linarith only [h, h2])) (hJ0 m)).trans (le_add_of_nonneg_left (mul_nonneg h3 (hJ0 _)))
  · refine (mul_le_mul_of_nonneg_left (hfar x m hx (by linarith only [h, h2])) (hJ0 (x - m))).trans ?_
    rw [mul_comm (J (x - m))]
    exact le_add_of_nonneg_right (mul_nonneg h3 (hJ0 _))

theorem conv_le (hJ0 : ∀ m, 0 ≤ J m) (hJs : Summable J) (hsum : ∑' m, J m ≤ M) (hD0 : ∀ m, 0 ≤ D m) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hfar : ∀ x m : Site, x ≠ 0 → siteNorm x ≤ 2 * siteNorm m → J m ≤ C * (J x + D x)) (x : Site) :
    Summable (fun m => J (x - m) * J m) ∧ ∑' m, J (x - m) * J m ≤ (2 * C * M + M * M) * (J x + D x) + if x = 0 then 2 * C * M + M * M else 0 := by
  have hJM (m : Site) : J m ≤ M := (hJs.le_tsum m fun y _ => hJ0 y).trans hsum
  have hJx : HasSum (fun m => J (x - m)) (∑' m, J m) := (Equiv.subLeft x).hasSum_iff.2 hJs.hasSum
  have hle (m : Site) : J (x - m) * J m ≤ M * J m := mul_le_mul_of_nonneg_right (hJM _) (hJ0 m)
  have hs : Summable fun m => J (x - m) * J m := .of_nonneg_of_le (fun m => mul_nonneg (hJ0 _) (hJ0 _)) hle (hJs.mul_left M)
  have hB : 0 ≤ J x + D x := add_nonneg (hJ0 x) (hD0 x)
  have h2 : 0 ≤ C * M := mul_nonneg hC hM
  have h3 : 0 ≤ M * M := mul_nonneg hM hM
  refine ⟨hs, ?_⟩
  by_cases hx : x = 0
  · have h1 : ∑' m, J (x - m) * J m ≤ M * M := by
      refine (hs.tsum_le_tsum hle (hJs.mul_left M)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hsum hM
    have h4 : 0 ≤ (2 * C * M + M * M) * (J x + D x) := mul_nonneg (by linarith only [h2, h3]) hB
    rw [ite_eq_left hx]
    linarith only [h1, h2, h4]
  · rw [ite_eq_right hx, add_zero]
    refine (hs.tsum_le_tsum (pointwise_le hJ0 hD0 hC hfar hx) ((hJx.summable.add hJs).mul_left _)).trans ?_
    rw [tsum_mul_left, hJx.summable.tsum_add hJs, hJx.tsum_eq]
    have h6 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hB)
    have h7 := mul_nonneg h3 hB
    linarith only [h6, h7]

/-- The change of variables `k = i - m`, `m' = -m`. -/
private def shear : Site × Site ≃ Site × Site where
  toFun p := (p.1 - p.2, -p.2)
  invFun p := (p.1 - p.2, -p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem shear_term (p : Site × Site) : J (shear p).1 * (J (0 - (shear p).2) * T ((shear p).1 - (shear p).2)) = J (p.1 - p.2) * J p.2 * T p.1 := by
  change J (p.1 - p.2) * (J (0 - -p.2) * T (p.1 - p.2 - -p.2)) = _
  rw [zero_sub, neg_neg, sub_neg_eq_add, sub_add_cancel, mul_assoc]

private theorem double_eq (hJ0 : ∀ m, 0 ≤ J m) (hJs : Summable J) (hT : ∀ x, 0 ≤ T x) (hB : ∀ x, T x ≤ B) :
    Summable (fun i => J i * ∑' m, J (0 - m) * T (i - m)) ∧ Summable (fun k => (∑' m, J (k - m) * J m) * T k) ∧
      ∑' i, J i * ∑' m, J (0 - m) * T (i - m) = ∑' k, (∑' m, J (k - m) * J m) * T k := by
  have hJn : Summable fun m => J (0 - m) := (Equiv.subLeft (0 : Site)).summable_iff.2 hJs
  have hF : Summable fun p : Site × Site => J p.1 * (J (0 - p.2) * T (p.1 - p.2)) := by
    refine .of_nonneg_of_le (fun p => mul_nonneg (hJ0 _) (mul_nonneg (hJ0 _) (hT _))) (fun p => ?_) ((hJs.mul_of_nonneg hJn hJ0 fun _ => hJ0 _).mul_right B)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (hJ0 _)) (hJ0 _)
  have hG : Summable fun p : Site × Site => J (p.1 - p.2) * J p.2 * T p.1 := (shear.summable_iff.2 hF).congr fun p => shear_term p
  refine ⟨hF.prod.congr fun i => tsum_mul_left (f := fun m => J (0 - m) * T (i - m)) (a := J i), hG.prod.congr fun k => tsum_mul_right (f := fun m => J (k - m) * J m) (a := T k), ?_⟩
  calc _ = ∑' p : Site × Site, J p.1 * (J (0 - p.2) * T (p.1 - p.2)) := by
        rw [hF.tsum_prod]
        exact tsum_congr fun i => tsum_mul_left.symm
    _ = ∑' p : Site × Site, J (p.1 - p.2) * J p.2 * T p.1 := by
        rw [← shear.tsum_eq]
        exact tsum_congr shear_term
    _ = _ := by
        rw [hG.tsum_prod]
        exact tsum_congr fun k => tsum_mul_right (f := fun m => J (k - m) * J m) (a := T k)

theorem double_le (hJ0 : ∀ m, 0 ≤ J m) (hJs : Summable J) (hsum : ∑' m, J m ≤ M) (hD0 : ∀ m, 0 ≤ D m) (hDs : Summable D) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hfar : ∀ x m : Site, x ≠ 0 → siteNorm x ≤ 2 * siteNorm m → J m ≤ C * (J x + D x)) (hT : ∀ x, 0 ≤ T x) (hB : ∀ x, T x ≤ B) :
    Summable (fun i => J i * ∑' m, J (0 - m) * T (i - m)) ∧
      ∑' i, J i * ∑' m, J (0 - m) * T (i - m) ≤ (2 * C * M + M * M) * (T 0 + ∑' i, J i * T i + ∑' i, D i * T i) := by
  obtain ⟨h1, h2, h3⟩ := double_eq hJ0 hJs hT hB
  refine ⟨h1, ?_⟩
  rw [h3]
  have hJT : Summable fun i => J i * T i := .of_nonneg_of_le (fun i => mul_nonneg (hJ0 i) (hT i)) (fun i => mul_le_mul_of_nonneg_left (hB i) (hJ0 i)) (hJs.mul_right B)
  have hDT : Summable fun i => D i * T i := .of_nonneg_of_le (fun i => mul_nonneg (hD0 i) (hT i)) (fun i => mul_le_mul_of_nonneg_left (hB i) (hD0 i)) (hDs.mul_right B)
  have hconv := conv_le hJ0 hJs hsum hD0 hC hM hfar
  generalize 2 * C * M + M * M = A at hconv ⊢
  have h4 := ((hJT.hasSum.add hDT.hasSum).mul_left A).add (hasSum_ite_eq (0 : Site) (A * T 0))
  refine (h2.tsum_le_tsum (fun k => ?_) h4.summable).trans (h4.tsum_eq.trans_le (le_of_eq (by ring)))
  refine (mul_le_mul_of_nonneg_right (hconv k).2 (hT k)).trans (le_of_eq ?_)
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, hk]
    ring
  · rw [ite_eq_right hk, ite_eq_right hk]
    ring

end Phi44Eps.Proofs.InsertionMass
