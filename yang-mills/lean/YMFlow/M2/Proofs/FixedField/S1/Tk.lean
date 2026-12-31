module

public import YMFlow.M2.Proofs.FixedField.S1.Hess

/-!
# l.fixedfield, Step 1: `T¹F0(σ) = 0` and `c‖z‖² ≤ T²F0(σ)(z)`
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.Taylor (iteratedFDeriv_add_const_at iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem SigOK.tk_eq (h : SigOK K W Ustar B H δ C r r' cH σ)
    (hEq : F0 K W Ustar B =ᶠ[𝓝 (σ, 0)] G0 K W Ustar B) (hG : ContDiffAt ℝ 6 (G0 K W Ustar B) (σ, 0))
    {k : ℕ} (hk : k ≠ 0) (hk6 : k ≤ 6) (z : FE K Lc) :
    tk (F0 K W Ustar B) k σ z =
      iteratedFDeriv ℝ k (PsiS K W Ustar B σ) 0 (fun _ => iotaF K Lc z) / (Nat.factorial k) := by
  have hk' : (k : WithTop ℕ∞) ≤ 6 := by exact_mod_cast hk6
  rw [tk, (hEq.iteratedFDeriv ℝ k).self_of_nhds]
  congr 1
  have h1 := iter_affine (hG.of_le hk') (ContinuousLinearMap.inr ℝ ℝ (FE K Lc))
  have h1z := congrArg (fun T => T (fun _ => z)) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.inr_apply] at h1z
  rw [← h1z]
  have e : (fun t : FE K Lc => G0 K W Ustar B ((σ, 0) + ((0 : ℝ), t))) =
      fun t => PsiS K W Ustar B σ (iotaF K Lc t) + -PsiS K W Ustar B σ 0 := by
    funext t
    simp [G0, PsiS, sub_eq_add_neg]
  have hP : ContDiffAt ℝ k (PsiS K W Ustar B σ) (iotaF K Lc 0) := by
    rw [map_zero]; exact h.smooth.of_le hk'
  have hPi : ContDiffAt ℝ k (fun t => PsiS K W Ustar B σ (iotaF K Lc t)) 0 :=
    hP.comp (0 : FE K Lc) (iotaF K Lc).contDiff.contDiffAt
  rw [e, iteratedFDeriv_add_const_at hk hPi]
  have h2 := iteratedFDeriv_comp_clm_at (f := PsiS K W Ustar B σ) (iotaF K Lc) hP le_rfl
  rw [map_zero] at h2
  exact congrArg (fun T => T (fun _ => z)) h2

theorem SigOK.tk_one (h : SigOK K W Ustar B H δ C r r' cH σ)
    (hEq : F0 K W Ustar B =ᶠ[𝓝 (σ, 0)] G0 K W Ustar B) (hG : ContDiffAt ℝ 6 (G0 K W Ustar B) (σ, 0))
    (z : FE K Lc) : tk (F0 K W Ustar B) 1 σ z = 0 := by
  rw [h.tk_eq hEq hG one_ne_zero (by norm_num), iteratedFDeriv_one_apply, h.fderiv_iota]
  simp

theorem SigOK.tk_two (h : SigOK K W Ustar B H δ C r r' cH σ)
    (hEq : F0 K W Ustar B =ᶠ[𝓝 (σ, 0)] G0 K W Ustar B) (hG : ContDiffAt ℝ 6 (G0 K W Ustar B) (σ, 0))
    (z : FE K Lc) : tk (F0 K W Ustar B) 2 σ z =
      (∑ p, ∑ p', z (eqvF K Lc p) * critHessT K (W 0) (Vs B σ) (U0 K Ustar B σ) p p' *
        z (eqvF K Lc p')) / 2 := by
  rw [h.tk_eq hEq hG two_ne_zero (by norm_num), iteratedFDeriv_two_apply]
  rw [h.hess_iota]
  norm_num

theorem norm_sq_FE (z : FE K Lc) : ‖z‖ ^ 2 = ∑ p : FreeLinkT K.b (K.fineSide Lc) N, z (eqvF K Lc p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact (Fintype.sum_equiv (eqvF K Lc) _ _ fun p => by rw [Real.norm_eq_abs, sq_abs]).symm

theorem SigOK.coer0 (h : SigOK K W Ustar B H δ C r r' cH σ)
    (hEq : F0 K W Ustar B =ᶠ[𝓝 (σ, 0)] G0 K W Ustar B) (hG : ContDiffAt ℝ 6 (G0 K W Ustar B) (σ, 0))
    (z : FE K Lc) : cH / 2 * ‖z‖ ^ 2 ≤ tk (F0 K W Ustar B) 2 σ z := by
  rw [h.tk_two hEq hG, norm_sq_FE]
  have hreg := (h.hT.crit _ h.vs).2.1
  have hH := h.hT.hessT _ h.vs _ hreg (fun p => z (eqvF K Lc p))
  simp only [U0]
  linarith

end YMFlow.M2.Proofs.FixedField.S1
