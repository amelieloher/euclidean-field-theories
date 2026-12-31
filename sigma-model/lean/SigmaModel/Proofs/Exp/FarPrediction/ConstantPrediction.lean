module

public import SigmaModel.Proofs.Exp.FarPrediction.RowBudgets
public import SigmaModel.Proofs.Exp.FarPrediction.KernelAction

/-! Constant-preserving prediction and periodisation (L1395 and L1403). -/

public section

namespace SigmaModel.FarPrediction

theorem fold_mass {I J : Type} (p : I → J) {f : I → ℝ} (h : Summable f) :
    (∑' y, ∑' i : {i // p i = y}, f i) = ∑' i, f i := by
  let e := Equiv.sigmaFiberEquiv p
  have hs := e.summable_iff.mpr h
  exact hs.tsum_sigma.symm.trans (e.tsum_eq f)

theorem act_constant {I J : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → J → ℝ} {B : ℝ} (hA : RowBudget A B) (hm : ∀ x, (∑' j, A x j) = 1)
    (e : E) : act A (fun _ => e) = fun _ => e := by
  funext x
  have hn : Summable (fun j => ‖A x j‖) := by
    simpa only [Real.norm_eq_abs] using (hA x).1
  have hs : Summable (A x) := hn.of_norm
  rw [act, hs.tsum_smul_const e, hm x, one_smul]

end SigmaModel.FarPrediction
