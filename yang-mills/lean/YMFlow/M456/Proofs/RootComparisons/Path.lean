module

public import YMFlow.M456.Proofs.RootComparisons.Basic
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: products along paths

The links of a straight segment (`segLink`), the perturbation bound
`‖W'[o,o+d] - W[o,o+d]‖ ≤ Σ ‖W'_l - W_l‖` over the links of the path.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {R : Type} [CommRing R]

theorem norm_mul_sub_mul (a b a' b' : SU N) :
    ‖Lib.SUChart.mat (a * b) - Lib.SUChart.mat (a' * b')‖ ≤ ‖Lib.SUChart.mat a - Lib.SUChart.mat a'‖ + ‖Lib.SUChart.mat b - Lib.SUChart.mat b'‖ := by
  have h : Lib.SUChart.mat (a * b) - Lib.SUChart.mat (a' * b') = Lib.SUChart.mat a * (Lib.SUChart.mat b - Lib.SUChart.mat b') + (Lib.SUChart.mat a - Lib.SUChart.mat a') * Lib.SUChart.mat b' := by
    simp only [Lib.Resolvent.mat_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul_left, norm_mul_right, add_comm]

theorem norm_inv_sub_inv (a a' : SU N) : ‖Lib.SUChart.mat a⁻¹ - Lib.SUChart.mat a'⁻¹‖ = ‖Lib.SUChart.mat a - Lib.SUChart.mat a'‖ := by
  rw [Lib.Resolvent.mat_inv, Lib.Resolvent.mat_inv, ← star_sub]
  exact Matrix.frobenius_norm_conjTranspose _

/-- The `s`-th link of the straight path from `p` with `t` steps in the direction `i`. -/
@[expose] def segLink (p : Pt R) (i : Dir) (t : ℤ) (s : ℕ) : Link R :=
  if 0 ≤ t then (p + (s : R) • unit i, i) else (p - ((s + 1 : ℕ) : R) • unit i, i)

theorem norm_segPos_sub (W W' : Link R → SU N) (p : Pt R) (i : Dir) (k : ℕ) :
    ‖Lib.SUChart.mat (segPos W' p i k) - Lib.SUChart.mat (segPos W p i k)‖ ≤
      ∑ s ∈ Finset.range k, ‖Lib.SUChart.mat (W' (p + (s : R) • unit i, i)) - Lib.SUChart.mat (W (p + (s : R) • unit i, i))‖ := by
  induction k with
  | zero => simp [segPos]
  | succ k ih =>
    simp only [segPos, Finset.sum_range_succ]
    exact (norm_mul_sub_mul _ _ _ _).trans (by linarith)

theorem norm_segNeg_sub (W W' : Link R → SU N) (p : Pt R) (i : Dir) (k : ℕ) :
    ‖Lib.SUChart.mat (segNeg W' p i k) - Lib.SUChart.mat (segNeg W p i k)‖ ≤
      ∑ s ∈ Finset.range k, ‖Lib.SUChart.mat (W' (p - ((s + 1 : ℕ) : R) • unit i, i)) -
                     Lib.SUChart.mat (W (p - ((s + 1 : ℕ) : R) • unit i, i))‖ := by
  induction k with
  | zero => simp [segNeg]
  | succ k ih =>
    simp only [segNeg, Finset.sum_range_succ]
    refine (norm_mul_sub_mul _ _ _ _).trans ?_
    rw [norm_inv_sub_inv]
    linarith

theorem norm_segProd_sub (W W' : Link R → SU N) (p : Pt R) (i : Dir) (t : ℤ) :
    ‖Lib.SUChart.mat (segProd W' p i t) - Lib.SUChart.mat (segProd W p i t)‖ ≤
      ∑ s ∈ Finset.range t.natAbs, ‖Lib.SUChart.mat (W' (segLink p i t s)) - Lib.SUChart.mat (W (segLink p i t s))‖ := by
  unfold segProd segLink
  by_cases ht : 0 ≤ t
  · simp only [if_pos ht]
    have e : t.toNat = t.natAbs := by omega
    rw [e]
    exact norm_segPos_sub W W' p i _
  · simp only [if_neg ht]
    have e : (-t).toNat = t.natAbs := by omega
    rw [e]
    exact norm_segNeg_sub W W' p i _

/-- The perturbation bound along the path of `pathProd`. -/
theorem norm_pathProd_sub (W W' : Link R → SU N) (o : Pt R) (d : Pt ℤ) :
    ‖Lib.SUChart.mat (pathProd W' o d) - Lib.SUChart.mat (pathProd W o d)‖ ≤
      ∑ k : Dir, ∑ s ∈ Finset.range (d k).natAbs,
                     ‖Lib.SUChart.mat (W' (segLink (pathPt o d k) k (d k) s)) - Lib.SUChart.mat (W (segLink (pathPt o d k) k (d k) s))‖ := by
  unfold pathProd
  rw [Fin.sum_univ_four]
  set S0 := pathPt o d 0
  set S1 := pathPt o d 1
  set S2 := pathPt o d 2
  set S3 := pathPt o d 3
  have h0 := norm_segProd_sub W W' S0 0 (d 0)
  have h1 := norm_segProd_sub W W' S1 1 (d 1)
  have h2 := norm_segProd_sub W W' S2 2 (d 2)
  have h3 := norm_segProd_sub W W' S3 3 (d 3)
  have m1 := norm_mul_sub_mul (segProd W' S0 0 (d 0) * segProd W' S1 1 (d 1) * segProd W' S2 2 (d 2))
    (segProd W' S3 3 (d 3)) (segProd W S0 0 (d 0) * segProd W S1 1 (d 1) * segProd W S2 2 (d 2))
    (segProd W S3 3 (d 3))
  have m2 := norm_mul_sub_mul (segProd W' S0 0 (d 0) * segProd W' S1 1 (d 1)) (segProd W' S2 2 (d 2))
    (segProd W S0 0 (d 0) * segProd W S1 1 (d 1)) (segProd W S2 2 (d 2))
  have m3 := norm_mul_sub_mul (segProd W' S0 0 (d 0)) (segProd W' S1 1 (d 1))
    (segProd W S0 0 (d 0)) (segProd W S1 1 (d 1))
  refine m1.trans ?_
  refine (add_le_add m2 le_rfl).trans ?_
  refine (add_le_add (add_le_add m3 le_rfl) le_rfl).trans ?_
  exact add_le_add (add_le_add (add_le_add h0 h1) h2) h3

end YMFlow.M456.Proofs.RootComparisons
