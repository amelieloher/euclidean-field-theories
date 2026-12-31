module

public import SigmaModel.Proofs.Drift.FoldedJets.CommonPhase
public import SigmaModel.Proofs.Drift.FoldedJets.ExactInput

/-!
# The common tangent Gaussian has the scalar prediction C Qᵀ and
the d-coordinate marginal, L2257–2258.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d)

theorem lift_tail_read (u : Amb d) : readTail (liftTail u) = u := by
  ext i
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem common_mean_read (x : X) :
    readTail (commonMean I v x) =
      ∑ y, (Matrix.of I.ops.cov * (Matrix.of I.ops.avg)ᵀ) x y • v y := by
  unfold commonMean tangentMean commonRef commonOffset
  simp only [SigmaModel.FormalInput.full, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, smul_zero, Finset.sum_const_zero, zero_add,
    neg_smul]
  simp only [Finset.sum_neg_distrib]
  change readTail (-tang (pole d) (∑ y, I.ops.cov x y •
      tang (pole d) (-∑ z, I.ops.avg z y • liftTail (v z)))) = _
  have ht (u : Amb (d+1)) :
      tang (pole d) u = liftTail (readTail u) := tang_pole_tail u
  simp_rw [ht]
  ext a
  simp only [readTail, liftTail, WithLp.ofLp_toLp, WithLp.ofLp_neg, Pi.neg_apply,
    Fin.cons_succ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp only [Finset.sum_neg_distrib,mul_neg,neg_neg,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

omit [DecidableEq Y] in
theorem common_sample_read (Z : X × Fin (d+1) → ℝ) (x : X) :
    readTail ((commonLin (X := X) Z + commonMean I v) x) =
      (∑ y, (Matrix.of I.ops.cov * (Matrix.of I.ops.avg)ᵀ) x y • v y) +
        (WithLp.toLp 2 fun i => Z (x,i.succ)) := by
  rw [← common_mean_read I v x]
  have h (a b : Amb (d+1)) : readTail (a+b) = readTail a + readTail b := by ext i; rfl
  rw [Pi.add_apply,h,commonLin,sample_lin_apply,tang_pole_tail,lift_tail_read,add_comm]
  rfl

end

end SigmaModel.DriftFoldedJets
