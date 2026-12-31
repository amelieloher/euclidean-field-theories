module

public import YMFlow.Paper.Defs.HS
public import YMFlow.Lib.Misc.Misc08

/-!
# Theorem D: the operator norm of matrices indexed by links (entries, Schur's test, continuity)
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.TheoremD

open YMFlow Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An entry is at most the operator norm. -/
theorem abs_entry_le_matOpNorm (M : Matrix ι ι ℝ) (i j : ι) : |M i j| ≤ matOpNorm M := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M
  have h1 : T (EuclideanSpace.single j 1) = WithLp.toLp 2 (M *ᵥ Pi.single j 1) := by
    rw [show EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Pi.single j 1) from rfl]
    exact toEuclideanCLM_toLp _ _
  have h2 : (M *ᵥ Pi.single j 1) i = M i j := by simp [Matrix.mulVec_single]
  have h3 : ‖(T (EuclideanSpace.single j 1)) i‖ ≤ ‖T (EuclideanSpace.single j 1)‖ :=
    PiLp.norm_apply_le _ i
  have h4 : ‖T (EuclideanSpace.single j 1)‖ ≤ ‖T‖ := by
    have := T.le_opNorm (EuclideanSpace.single j 1)
    simpa [PiLp.norm_single] using this
  rw [h1] at h3
  simp only [h2, Real.norm_eq_abs] at h3
  exact h3.trans h4

/-- **Schur's test**: if every row and every column has absolute sum at most `R`, the operator norm is at
most `R`. -/
theorem matOpNorm_le_of_sums {M : Matrix ι ι ℝ} {R : ℝ} (hR : 0 ≤ R) (hrow : ∀ i, ∑ j, |M i j| ≤ R)
    (hcol : ∀ j, ∑ i, |M i j| ≤ R) : matOpNorm M ≤ R := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x => ?_
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M
  have hTx : ∀ i, (T x) i = ∑ j, M i j * x j := fun i => by
    simp [T, Matrix.mulVec, dotProduct]
  have hsq : ‖T x‖ ^ 2 ≤ (R * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    have hs := YMFlow.Lib.Misc.schur_sq M (fun j => |x j|) hR hrow hcol
    calc ∑ i, ‖(T x) i‖ ^ 2 ≤ ∑ i, (∑ j, |M i j| * |x j|) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hTx, Real.norm_eq_abs, sq_abs]
          refine sq_le_sq' ?_ ?_
          · have := Finset.abs_sum_le_sum_abs (fun j => M i j * x j) Finset.univ
            rw [abs_le] at *
            simp only [abs_mul] at this
            linarith [this.1, neg_abs_le (∑ j, M i j * x j), le_abs_self (∑ j, M i j * x j)]
          · have := Finset.abs_sum_le_sum_abs (fun j => M i j * x j) Finset.univ
            simp only [abs_mul] at this
            exact (le_abs_self _).trans this
      _ ≤ R * R * ∑ j, |x j| ^ 2 := hs
      _ = R ^ 2 * ∑ j, ‖x j‖ ^ 2 := by simp [sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _)) two_ne_zero).1 hsq

end YMFlow.M456.Proofs.TheoremD
