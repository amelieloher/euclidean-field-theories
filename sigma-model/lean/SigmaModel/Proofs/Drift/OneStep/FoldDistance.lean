module

public import SigmaModel.Proofs.Drift.OneStep.QuarticDifferenceInput
public import SigmaModel.Proofs.Drift.OneStep.FoldPrediction
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Folded distances for the correction estimates

L2341–L2348. The input of the finite-quotient regularity bound sees the
folded entry differences. Those differences are controlled by the
plane strip and tensor differences with a constant independent of the period.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

/-- The cost of folding each of the three input distances at the smaller rate. -/
@[expose] noncomputable def inputFoldFactor (h : ℝ) : ℝ :=
  max (foldFactor 1 (h / 2)) (max (foldFactor 3 h) (foldFactor 5 h))

/-- A common bound for the finite correction's input distance. -/
theorem folded_input_distance_le {d : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) {h : ℝ} (hh : 0 < h) {κ κ' : Lattice → ℝ} {T T' : DriftTensors d Lattice}
    (hK : T.K = convKer κ) (hK' : T'.K = convKer κ')
    (hk : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (hk' : Summable (fun x => |κ' x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (he' : ∀ x, κ' (-x) = κ' x)
    (hF : IsDriftTensor h T.F) (hF' : IsDriftTensor h T'.F)
    (hG : IsDriftTensor h T.G) (hG' : IsDriftTensor h T'.G) :
    let r := fun x y : Lattice => euclNorm (y - x)
    (∑ m ∈ ({2, 4, 6} : Finset ℕ),
        driftTensorNorm P.dist (h / 4) ((T.fold P).entry m - (T'.fold P).entry m)) ≤
      ENNReal.ofReal (inputFoldFactor h) *
        (driftStripNorm (κ - κ') h + driftTensorNorm r h (T.F - T'.F) +
          driftTensorNorm r h (T.G - T'.G)) := by
  let r := fun x y : Lattice => euclNorm (y - x)
  let H : DriftTensors d Lattice := ⟨convKer (κ - κ'), T.F - T'.F, T.G - T'.G⟩
  have h_abs {k : Lattice → ℝ}
      (hs : Summable (fun x => |k x| * Real.exp (h * latticeSize x))) :
      Summable (fun x => |k x|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => le_mul_of_one_le_right
      (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have H₂ : (H.fold P).entry 2 = (T.fold P).entry 2 - (T'.fold P).entry 2 := by
    have hf := fold_conv_sub P (h_abs hk) (h_abs hk')
    funext I w
    simp only [H, DriftTensors.fold, DriftTensors.entry, hK, hK', hf, Pi.sub_apply, sub_mul]
  have H₄ : (H.fold P).entry 4 = (T.fold P).entry 4 - (T'.fold P).entry 4 :=
    foldTensor_sub P hh hF hF'
  have H₆ : (H.fold P).entry 6 = (T.fold P).entry 6 - (T'.fold P).entry 6 :=
    foldTensor_sub P hh hG hG'
  have b₂ := fold_two_bound P H hh rfl (DriftSchur.weighted_sub hk hk')
    (fun x => congrArg₂ (· - ·) (he x) (he' x))
  have b₄ := fold_four_bound P hh (tensor_sub_local hF hF')
  have b₆ := fold_six_bound P hh (tensor_sub_local hG hG')
  have l₂ : foldFactor 1 (h / 2) ≤ inputFoldFactor h := le_max_left _ _
  have l₄ : foldFactor 3 h ≤ inputFoldFactor h := (le_max_left _ _).trans (le_max_right _ _)
  have l₆ : foldFactor 5 h ≤ inputFoldFactor h := (le_max_right _ _).trans (le_max_right _ _)
  dsimp only
  rw [Finset.sum_insert (by decide : 2 ∉ ({4, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : 4 ∉ ({6} : Finset ℕ)), Finset.sum_singleton,
    ← H₂, ← H₄, ← H₆, mul_add, mul_add, add_assoc]
  refine add_le_add (b₂.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal l₂) zero_le))
    (add_le_add ?_ ?_)
  · exact b₄.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal l₄) zero_le)
  · exact b₆.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal l₆) zero_le)

end SigmaModel.DriftMapOneStepBounds
