module

public import SigmaModel.Proofs.Spin.Source.FoldedRow
public import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel

/-!
# The periodically lifted prediction row
L3491–L3493. The auxiliary predictor evaluated on the periodically
extended output agrees with the original plane predictor at every
lifted fine site, including the offset of the selected central block.
-/

public section

namespace SigmaModel.SpinSource

open DriftHighPrediction ObsTorus
open scoped Matrix

/-- Shift the plane predictor into the auxiliary central block and fold its row. -/
theorem shifted_folded_prediction {X Y E : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : StepGrid} (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (K : Lattice → Lattice → ℝ)
    (hK : ∀ x, Summable fun y => ‖K x y‖)
    (ht : ∀ x Y Z, K (x + g.mat *ᵥ Z) (Y + Z) = K x Y)
    (w : Y → E) (B : ℝ) (hw : ∀ y, ‖w y‖ ≤ B)
    (x O : Lattice) :
    (∑ y, foldKernel P.lift Q.proj K (P.proj (x - g.mat *ᵥ O)) y • w y) =
      ∑' y, K x y • w (Q.proj (y - O)) := by
  let x₀ := x - g.mat *ᵥ O
  have hx : x₀ + g.mat *ᵥ O = x := sub_add_cancel _ _
  have hsum : Summable fun y => ‖K x₀ y • w (Q.proj y)‖ :=
    ((hK x₀).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _)
  change (∑ y, foldKernel P.lift Q.proj K (P.proj x₀) y • w y) = _
  simp_rw [fold_prediction_at_lift P Q hPQ ht x₀]
  have hfold : (∑ y, (∑' z : {z // Q.proj z = y}, K x₀ z) • w y) =
      ∑' y, K x₀ y • w (Q.proj y) := by
    have he := (hsum.of_norm.hasSum.tsum_fiberwise Q.proj).tsum_eq
    rw [← he, tsum_fintype]
    apply Finset.sum_congr rfl
    intro y _
    rw [← ((hK x₀).subtype (fun z => Q.proj z = y)).of_norm.tsum_smul_const]
    exact tsum_congr fun z => by rw [z.property]
  change (∑ y, (∑' z : {z // Q.proj z = y}, K x₀ z) • w y) = _
  rw [hfold, ← (Equiv.addRight O).tsum_eq (fun y : Lattice => K x y • w (Q.proj (y - O)))]
  apply tsum_congr
  intro y
  change K x₀ y • w (Q.proj y) = K x (y + O) • w (Q.proj (y + O - O))
  rw [add_sub_cancel_right, ← hx, ht]

end SigmaModel.SpinSource
