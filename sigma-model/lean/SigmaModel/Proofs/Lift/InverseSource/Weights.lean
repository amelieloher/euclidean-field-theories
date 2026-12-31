module

public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Lift.CopySupport.Geometry
public import SigmaModel.Proofs.Lift.GaussianBounds.Covariance

/-!
# Weighted Gaussian coefficient transport

L4042 uses the spatially weighted rows of the flat mean and covariance.
The anchor weights are the distances already used in `LiftStepData.polyWeight`.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftInverseSource

/-- Uniform ball count for a finite coordinate multiplicity over a lattice quotient. -/
theorem coord_ball_count {X : Type} [AddCommGroup X] [Fintype X] (T : Periods X)
    (n : ℕ) (i : X × Fin n) (r : ℕ) :
    (Nat.card {j : X × Fin n // T.dist i.1 j.1 ≤ (r : ℝ)} : ℝ) ≤
      (16 * (n : ℝ)) * (1 + r) ^ 2 := by
  classical
  let S := Finset.univ.filter fun y : X => T.graphDist i.1 y ≤ 2 * r
  let e : {j : X × Fin n // T.dist i.1 j.1 ≤ (r : ℝ)} → S × Fin n :=
    fun j => (⟨j.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := Tools.graphDist_le_two_dist T i.1 j.val.1
      exact_mod_cast (show (T.graphDist i.1 j.val.1 : ℝ) ≤ (2 * r : ℕ) from by
        push_cast; linarith [j.property])⟩⟩, j.val.2)
  have he : Function.Injective e := by
    intro j k h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x : S × Fin n => x.2) h)
  have hc := Nat.card_le_card_of_injective e he
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin] at hc
  have hs := Tools.graphBall_card_le T i.1 (2 * r)
  change S.card ≤ _ at hs
  calc
    _ ≤ (S.card : ℝ) * n := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast hc
    _ ≤ ((2 * (2 * r) + 1 : ℕ) : ℝ) ^ 2 * n := by
      gcongr
      exact_mod_cast hs
    _ ≤ _ := by
      push_cast
      have h : (2 * (2 * (r : ℝ)) + 1) ≤ 4 * (1 + r) := by linarith
      calc
        _ ≤ (4 * (1 + (r : ℝ))) ^ 2 * (n : ℝ) := by gcongr
        _ = _ := by ring

/-- A weighted kernel column controls the absolute coefficient sum at any
nonnegative anchor whose weight satisfies the distance triangle bound. -/
theorem anchor_column {I : Type*} [Fintype I] (P : Matrix I I ℝ) (d : I → I → ℝ)
    (a K : ℝ) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (htri : ∀ i j, u i ≤ Real.exp (a * d i j) * u j)
    (hP : KernelLe d a P K K) (j : I) :
    ∑ i, u i * |P i j| ≤ K * u j := by
  have hcol := (hP.2 j).2
  rw [tsum_fintype] at hcol
  simp only [Real.norm_eq_abs] at hcol
  calc
    _ ≤ ∑ i, (Real.exp (a * d i j) * |P i j|) * u j := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ (Real.exp (a * d i j) * u j) * |P i j| :=
          mul_le_mul_of_nonneg_right (htri i j) (abs_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact hu j

/-- The corresponding row estimate for an anchor weight. -/
theorem anchor_row {I : Type*} [Fintype I] (P : Matrix I I ℝ) (d : I → I → ℝ)
    (a K : ℝ) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (htri : ∀ i j, u j ≤ Real.exp (a * d i j) * u i)
    (hP : KernelLe d a P K K) (i : I) :
    ∑ j, |P i j| * u j ≤ K * u i := by
  have hrow := (hP.1 i).2
  rw [tsum_fintype] at hrow
  simp only [Real.norm_eq_abs] at hrow
  calc
    _ ≤ ∑ j, (Real.exp (a * d i j) * |P i j|) * u i := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        _ ≤ |P i j| * (Real.exp (a * d i j) * u i) :=
          mul_le_mul_of_nonneg_left (htri i j) (abs_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact hu i

/-- Anchored absolute row budgets multiply under matrix multiplication. -/
theorem anchor_row_mul {I J H : Type*} [Fintype J] [Fintype H]
    (P : Matrix I J ℝ) (M : Matrix J H ℝ)
    (u : I → ℝ) (v : J → ℝ) (w : H → ℝ) (A B : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hB : 0 ≤ B)
    (hP : ∀ i, ∑ j, |P i j| * v j ≤ A * u i)
    (hM : ∀ j, ∑ k, |M j k| * w k ≤ B * v j) (i : I) :
    ∑ k, |(P * M) i k| * w k ≤ (A * B) * u i := by
  calc
    _ ≤ ∑ k, (∑ j, |P i j| * |M j k|) * w k := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_right _ (hw k)
      rw [Matrix.mul_apply]
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_sum_le Finset.univ (fun j => P i j * M j k)
    _ = ∑ j, |P i j| * ∑ k, |M j k| * w k := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, |P i j| * (B * v j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = (∑ j, |P i j| * v j) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      calc
        _ ≤ (A * u i) * B := mul_le_mul_of_nonneg_right (hP i) hB
        _ = _ := by ring

end SigmaModel.LiftInverseSource
