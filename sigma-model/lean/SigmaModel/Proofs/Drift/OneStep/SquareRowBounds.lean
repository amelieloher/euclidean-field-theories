module

public import SigmaModel.Proofs.Drift.OneStep.ScalarCorrectionRow

/-!
# Scalar entries of finite weighted tensors

L2406–L2408. The weighted two-slot tensor norm bounds the
scalar row along a unit colour, with the corresponding periodic distance.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

theorem square_scalar_entry_decay {d : ℕ} {X : Type} (r : X → X → ℝ)
    {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (T : DriftTensor d X 2)
    (hn : driftTensorNorm r c T ≤ ENNReal.ofReal B) (x y : X)
    (e : Amb d) (he : ‖e‖ ≤ 1) :
    |T ![x,y] (fun _ => e)| ≤ B*Real.exp (-c*r x y) := by
  let I : Fin 2 → X := ![x,y]
  let D := ⨆ i : Fin 2, ⨆ j : Fin 2, r (I i) (I j)
  have hd : r x y ≤ D := by
    have h₁ : r (I 0) (I 1) ≤ ⨆ j : Fin 2, r (I 0) (I j) :=
      le_ciSup (Finite.bddAbove_range (fun j : Fin 2 => r (I 0) (I j))) 1
    have h₂ : (⨆ j : Fin 2, r (I 0) (I j)) ≤ D :=
      le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => ⨆ j : Fin 2, r (I i) (I j))) 0
    simpa [I] using h₁.trans h₂
  have hentry : ENNReal.ofReal (Real.exp (c*D)*|T I (fun _ => e)|) ≤
      driftTensorNorm r c T := by
    unfold driftTensorNorm
    exact le_iSup_of_le I (le_iSup_of_le (fun _ => e) (le_iSup_of_le (fun _ => he) le_rfl))
  have h := (ENNReal.ofReal_le_ofReal_iff hB).mp (hentry.trans hn)
  change Real.exp (c*D)*|T I (fun _ => e)| ≤ B at h
  have h' := (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hc)) (abs_nonneg _)).trans h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [I,mul_comm] using h')

end SigmaModel.DriftMapOneStepBounds
