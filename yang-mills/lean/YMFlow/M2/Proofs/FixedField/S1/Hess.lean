module

public import YMFlow.M2.Proofs.FixedField.S1.Crit
public import YMFlow.Lib.Laplace.RQ17

/-!
# l.fixedfield, Step 1: the Taylor coefficients `T¹F0 = 0` and `T²F0 = ½ zᵀ critHessT z`

`ιz = Σ_{(f,α)} z_{f,α} (lieBasis α at f)`; `T^k F0(σ)(z) = D^kΨ_σ(0)[ιz,…]/k!` for `k ≥ 1`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.SUChart (coordE_apply)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem iotaF_eq_sum (z : FE K Lc) :
    iotaF K Lc z = ∑ p : FreeT K.b (K.fineSide Lc) × LieIdx N, z p • atLink p.1.1 (lieBasis N p.2) := by
  funext e
  rw [Finset.sum_apply]
  by_cases he : inTreeT K.b e
  · rw [iotaF_tree K Lc z he]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    have hne : e ≠ p.1.1 := fun h => p.1.2 (h ▸ he)
    simp [atLink, hne]
  · rw [iotaF_free K Lc z ⟨e, he⟩, coordE_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single (⟨e, he⟩ : FreeT K.b (K.fineSide Lc))]
    · simp [atLink]
    · intro f _ hf
      have hne : e ≠ f.1 := fun h => hf (Subtype.ext h.symm)
      simp [atLink, hne]
    · simp

/-- The free coordinates of the matrices and of `FE`. -/
def eqvF (K : Construction N ε) (Lc : ℕ+) :
    FreeLinkT K.b (K.fineSide Lc) N ≃ FreeT K.b (K.fineSide Lc) × LieIdx N where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem SigOK.fderiv_iota (h : SigOK K W Ustar B H δ C r r' cH σ) (z : FE K Lc) :
    fderiv ℝ (PsiS K W Ustar B σ) 0 (iotaF K Lc z) = 0 := by
  rw [iotaF_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, h.fderiv_atLink p.1.2, smul_zero]

theorem SigOK.critHessT_eq (h : SigOK K W Ustar B H δ C r r' cH σ) (p p' : FreeLinkT K.b (K.fineSide Lc) N) :
    critHessT K (W 0) (Vs B σ) (U0 K Ustar B σ) p p' =
      fderiv ℝ (fderiv ℝ (PsiS K W Ustar B σ)) 0 (atLink p.1.1 (lieBasis N p.1.2))
        (atLink p'.1.1 (lieBasis N p'.1.2)) := by
  have hc : ContDiffAt ℝ 2
      (fun A => torusPhi K (W 0) (expMul A (U0 K Ustar B σ)) (Vs B σ)) 0 :=
    (h.smooth.of_le (by norm_num)).congr_of_eventuallyEq h.eventuallyEq
  rw [critHessT, YMFlow.Lib.Laplace.dirDeriv_two _ _ hc, h.eventuallyEq.fderiv.fderiv_eq]

theorem SigOK.hess_iota (h : SigOK K W Ustar B H δ C r r' cH σ) (z : FE K Lc) :
    fderiv ℝ (fderiv ℝ (PsiS K W Ustar B σ)) 0 (iotaF K Lc z) (iotaF K Lc z) =
      ∑ p, ∑ p', z (eqvF K Lc p) * critHessT K (W 0) (Vs B σ) (U0 K Ustar B σ) p p' * z (eqvF K Lc p') := by
  set D := fderiv ℝ (fderiv ℝ (PsiS K W Ustar B σ)) 0
  have hR : (∑ p, ∑ p', z (eqvF K Lc p) * critHessT K (W 0) (Vs B σ) (U0 K Ustar B σ) p p' *
      z (eqvF K Lc p')) = ∑ q : FreeT K.b (K.fineSide Lc) × LieIdx N, ∑ q' : FreeT K.b (K.fineSide Lc) × LieIdx N,
        z q * D (atLink q.1.1 (lieBasis N q.2)) (atLink q'.1.1 (lieBasis N q'.2)) * z q' := by
    refine Fintype.sum_equiv (eqvF K Lc) _ _ fun p => ?_
    refine Fintype.sum_equiv (eqvF K Lc) _ _ fun p' => ?_
    rw [h.critHessT_eq]
    rfl
  rw [hR, iotaF_eq_sum]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

end YMFlow.M2.Proofs.FixedField.S1
