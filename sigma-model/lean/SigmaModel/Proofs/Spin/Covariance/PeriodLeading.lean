module

public import SigmaModel.Proofs.Spin.Covariance.Spatial
public import SigmaModel.Proofs.Obs.TorusStep.Periodisation
public import SigmaModel.Proofs.Spin.Source.CovarianceWeights
public import SigmaModel.Statements.Spin.Variance
public import SigmaModel.Proofs.Mob.Radial.Translation

/-! L3668 and L3688–L3691. Folding the mixed planar covariance commutes
with its three kernel factors. -/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus ObsFold SpinSource

/-- A period quotient fold can be evaluated on any representative of the
input label when the planar kernel is invariant. -/
theorem period_fold_representative {Γ G H : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ Lattice G) (Q : PeriodQuotient Γ Lattice H)
    (K : Lattice → Lattice → ℝ) (hK : P.Invariant Q K) (x : Lattice) (y : H) :
    P.fold Q K (P.proj x) y = ∑' z : {z // Q.proj z = y}, K x z.1 := by
  obtain ⟨a,ha⟩ := (P.orbit (P.lift (P.proj x)) x).mp (P.proj_lift _)
  let e : {z // Q.proj z = y} ≃ {z // Q.proj z = y} :=
    { toFun := fun z => ⟨Q.shift a z.1,(Q.proj_shift a z.1).trans z.2⟩
      invFun := fun z => ⟨Q.shift (-a) z.1,(Q.proj_shift (-a) z.1).trans z.2⟩
      left_inv := fun z => Subtype.ext (by
        change Q.shift (-a) (Q.shift a z.1) = z.1
        rw [← Q.add_shift,neg_add_cancel,Q.zero_shift])
      right_inv := fun z => Subtype.ext (by
        change Q.shift a (Q.shift (-a) z.1) = z.1
        rw [← Q.add_shift,add_neg_cancel,Q.zero_shift]) }
  unfold PeriodQuotient.fold foldKernel
  rw [← e.symm.tsum_eq (fun z => K (P.lift (P.proj x)) z.1)]
  apply tsum_congr
  intro z
  change K (P.lift (P.proj x)) (Q.shift (-a) z.1) = K x z.1
  have H := hK a (P.lift (P.proj x)) (Q.shift (-a) z.1)
  rw [ha,← Q.add_shift,add_neg_cancel,Q.zero_shift] at H
  exact H.symm

/-- The three-factor fold is the mixed covariance of the two folded rows. -/
theorem period_bilinear_form {Γ G H : Type} [AddGroup Γ] [Fintype H]
    (P : PeriodQuotient Γ Lattice G) (Q : PeriodQuotient Γ Lattice H)
    (R C : Lattice → Lattice → ℝ) (hR : AbsBound R) (hC : AbsBound C)
    (hRi : P.Invariant Q R) (hCi : Q.Invariant Q C) (x y : G) :
    P.fold P (kerMul (kerMul R C) (kerT R)) x y =
      ∑ u : H, ∑ v : H, P.fold Q R x u * Q.fold Q C u v * P.fold Q R y v := by
  rw [PeriodQuotient.fold_mul P Q P (hR.mul hC).2 hR.transpose hRi.transpose,
    PeriodQuotient.fold_mul P Q Q hR hC hCi,PeriodQuotient.fold_transpose P Q hRi]
  unfold kerMul kerT
  simp only [tsum_fintype,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

end SigmaModel.SpinCovarianceProof
