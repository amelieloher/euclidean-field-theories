module

public import SigmaModel.Proofs.Spin.ActionExpansion.Coefficients
public import SigmaModel.Proofs.Spin.ActionExpansion.Error

/-!
# Fine-only coefficients in the joint chart

L3477 uses one coordinate type for both input and output. Kinetic and
compensated polynomial insertions use only input legs.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

theorem incident_inl_le {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (d : I ⊕ J → I ⊕ J → ℝ) (η : ℝ) (a : (Fin m → I) → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, spinWickIncident (fun i j => d (.inl i) (.inl j)) η i a ≤ B) :
    ∀ o, spinWickIncident d η o (transportCoefficients Sum.inl a) ≤ B := by
  classical
  intro o
  refine (incident_transport_le Sum.inl a d η o).trans ?_
  cases o with
  | inl i => simpa only [spinWickIncident, Sum.inl.injEq] using h i
  | inr j => simp [hB]

def fineArray {I J : Type} : (I ⊕ J → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)

theorem fineArray_apply {I J : Type} (v : I ⊕ J → ℝ) : fineArray v = v ∘ Sum.inl := by
  funext i
  rfl

theorem fineArray_norm_le {I J : Type} [Fintype I] [Fintype J] :
    ‖(fineArray : (I ⊕ J → ℝ) →L[ℝ] (I → ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (f := fineArray (I := I) (J := J))
    (M := 1) zero_le_one fun z => ?_
  rw [one_mul, fineArray_apply]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (.inl i)

theorem incident_add {I : Type} [Fintype I] {m : ℕ}
    (d : I → I → ℝ) (η : ℝ) (o : I) (a b : (Fin m → I) → ℝ) :
    spinWickIncident d η o (fun v => a v + b v) ≤
      spinWickIncident d η o a + spinWickIncident d η o b := by
  unfold spinWickIncident
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_nonneg _)

theorem eval_add {I : Type} [Fintype I] {m : ℕ}
    (a b : (Fin m → I) → ℝ) (z : I → ℝ) :
    spinWickEval (fun v => a v + b v) z = spinWickEval a z + spinWickEval b z := by
  simp only [spinWickEval, add_mul, Finset.sum_add_distrib]

end

end SigmaModel.SpinActionExpansion
