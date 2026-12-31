module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Telescoping the partition sum

Paper lines 1345–1352. Each difference of partition products is bounded by
the sum of terms with one block moment replaced by its covariance error.
-/

open Finset MeasureTheory

namespace Phi44.Proofs.Split

private theorem abs_prod_difference {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b w : ι → ℝ) {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, |a i| ≤ K * w i)
    (hb : ∀ i, |b i| ≤ K * w i) (hd : ∀ i, |a i - b i| ≤ K * e * w i) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * K ^ s.card * e * ∏ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj, prod_insert hj, prod_insert hj, prod_insert hj]
    let A := ∏ i ∈ s, a i
    let B := ∏ i ∈ s, b i
    let W := ∏ i ∈ s, w i
    have hW : 0 ≤ W := prod_nonneg fun i _ => hw i
    have hA : |A| ≤ K ^ s.card * W := by
      rw [← prod_const, ← prod_mul_distrib]
      simp only [A, abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ha i)
    calc
      _ = |(a j - b j) * A + b j * (A - B)| := by
        congr 1
        ring
      _ ≤ |a j - b j| * |A| + |b j| * |A - B| := by
        simpa only [abs_mul] using abs_add_le ((a j - b j) * A) (b j * (A - B))
      _ ≤ (K * e * w j) * (K ^ s.card * W) +
          (K * w j) * ((s.card : ℝ) * K ^ s.card * e * W) :=
        add_le_add (mul_le_mul (hd j) hA (abs_nonneg _) (by positivity [hw j]))
          (mul_le_mul (hb j) ih (abs_nonneg _) (by positivity [hw j]))
      _ = _ := by push_cast; ring

/-- The factor left after summing the telescoping bound over all partitions.
It depends on the number of indices and the scalar bound on each block. -/
public noncomputable def partitionSplitConstant (l : ℕ) (K : ℝ) : ℝ :=
  ∑ π : Finpartition (univ : Finset (Fin l)),
    |(-1 : ℝ) ^ (π.parts.card - 1) * (π.parts.card - 1).factorial| *
      ((π.parts.card : ℝ) * K ^ π.parts.card)

public theorem partitionSplitConstant_nonneg (l : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ partitionSplitConstant l K :=
  sum_nonneg fun _ _ => by positivity

/-- Telescoping at line 1349, with the size of each index used exactly once. -/
public theorem partition_difference_bound {l : ℕ} (a b : Finset (Fin l) → ℝ)
    (v : Fin l → ℝ) {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e)
    (hv : ∀ i, 0 ≤ v i)
    (ha : ∀ Q, |a Q| ≤ K * ∏ i ∈ Q, v i) (hb : ∀ Q, |b Q| ≤ K * ∏ i ∈ Q, v i)
    (hd : ∀ Q, |a Q - b Q| ≤ K * e * ∏ i ∈ Q, v i) :
    |partitionCumulant a - partitionCumulant b| ≤
      partitionSplitConstant l K * e * ∏ i, v i := by
  classical
  let c (π : Finpartition (univ : Finset (Fin l))) : ℝ :=
    (-1 : ℝ) ^ (π.parts.card - 1) * (π.parts.card - 1).factorial
  let w (Q : Finset (Fin l)) := ∏ i ∈ Q, v i
  have hw (Q) : 0 ≤ w Q := prod_nonneg fun i _ => hv i
  have hpart (π : Finpartition (univ : Finset (Fin l))) :
      ∏ Q ∈ π.parts, w Q = ∏ i, v i := by
    calc
      _ = ∏ i ∈ π.parts.biUnion id, v i := (prod_biUnion π.disjoint).symm
      _ = _ := congrArg (fun t => ∏ i ∈ t, v i) π.biUnion_parts
  change |(∑ π, c π * ∏ Q ∈ π.parts, a Q) -
    ∑ π, c π * ∏ Q ∈ π.parts, b Q| ≤ _
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold partitionSplitConstant
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun π _ => ?_
  rw [abs_mul]
  have h := abs_prod_difference π.parts a b w hK he hw ha hb hd
  rw [hpart] at h
  convert mul_le_mul_of_nonneg_left h (abs_nonneg (c π)) using 1
  dsimp only [c]
  ring

end Phi44.Proofs.Split
