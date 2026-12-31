module

public import SigmaModel.Proofs.Drift.OneStep.LocalizedDirections
import SigmaModel.Proofs.Drift.OneStep.ScalarTimeNeighborhood
public import SigmaModel.Proofs.Drift.OneStep.QuarticUpper

/-!
# Directions and base displacements of a localized time series

L2387–L2408. The first and second scalar rows define zero-affine
directions. The first quartic direction can be varied independently.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem convKer_sub (k k' : Lattice → ℝ) :
    convKer (k-k') = convKer k-convKer k' := rfl

@[expose] def localized_series_direction {d : ℕ} {h : ℝ}
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T) (j : Fin 3)
    (hAff : driftAffine (T.K j 0) = 0) (V : DriftTensor d Lattice 4)
    (hV : IsDriftTensor h V) : LocalizedCorrectionDirection d h where
  k := T.K j 0
  F := V
  G := 0
  hs := (localized_row_data hT j).1
  hz := (localized_row_data hT j).2.1
  hSym := (localized_row_data hT j).2.2
  hAff := hAff
  hF := hV
  hG := zero_tensor_local d 6 h

@[expose] def leading_displacement {d : ℕ} {h : ℝ} (hh : 0 < h)
    (T T' : DriftSeries d Lattice) (hT : IsDriftJetLocal h T) (hT' : IsDriftJetLocal h T')
    (hAff : driftAffine (T'.K 0 0) = driftAffine (T.K 0 0)) :
    LocalizedCorrectionDirection d h where
  k := T'.K 0 0-T.K 0 0
  F := T'.F 0-T.F 0
  G := T'.G-T.G
  hs := DriftSchur.weighted_sub (localized_row_data hT' 0).1 (localized_row_data hT 0).1
  hz := by
    have hplain {q : Lattice → ℝ}
        (hq : Summable (fun x => |q x| * Real.exp (h*latticeSize x))) : Summable q :=
      hq.of_norm_bounded fun x => by
        rw [Real.norm_eq_abs]
        exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
          (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    change (∑' x : Lattice, (T'.K 0 0 x-T.K 0 0 x)) = 0
    rw [(hplain (localized_row_data hT' 0).1).tsum_sub
      (hplain (localized_row_data hT 0).1), (localized_row_data hT' 0).2.1,
      (localized_row_data hT 0).2.1,sub_zero]
  hSym := fun x => ⟨congrArg₂ (· - ·) ((localized_row_data hT' 0).2.2 x).1
    ((localized_row_data hT 0).2.2 x).1,
    congrArg₂ (· - ·) ((localized_row_data hT' 0).2.2 x).2 ((localized_row_data hT 0).2.2 x).2⟩
  hAff := by
    rw [affine_sub_of_moments
      (scalar_affine_moment hh (localized_row_data hT' 0).1
        (even_of_turn fun x => ((localized_row_data hT' 0).2.2 x).1))
      (scalar_affine_moment hh (localized_row_data hT 0).1
        (even_of_turn fun x => ((localized_row_data hT 0).2.2 x).1)),hAff,sub_self]
  hF := tensor_sub_local (hT'.2.1 0) (hT.2.1 0)
  hG := tensor_sub_local hT'.2.2 hT.2.2

@[expose] noncomputable def series_coordinates {d : ℕ} {J : Type} [Fintype J]
    {h : ℝ} (hh : 0 < h) (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (V : J → LocalizedCorrectionDirection d h) : CorrectionCoordinates d J h :=
  correction_coordinates_of_directions hh (T.eval 0) (T.K 0 0)
    (by rw [eval_zero_coefficients]; exact scalar_row_conv hT 0)
    (localized_row_data hT 0).1 (by rw [eval_zero_coefficients]; exact hT.2.1 0)
    (by rw [eval_zero_coefficients]; exact hT.2.2) V

end SigmaModel.DriftMapOneStepBounds
