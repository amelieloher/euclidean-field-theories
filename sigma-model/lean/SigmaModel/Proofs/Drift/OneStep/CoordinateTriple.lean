module

public import SigmaModel.Proofs.Drift.OneStep.SeriesDirections

/-!
# Three affine coordinates for base and direction differences

L2418. The first coordinate changes the base, the second
inserts the original direction, and the third inserts the
difference of the directions.
-/

public section

namespace SigmaModel.DriftMapOneStepBounds

theorem series_coordinates_three {d : ℕ} {h : ℝ} (hh : 0 < h)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (A B C : LocalizedCorrectionDirection d h) (u : Fin 3 → ℝ) :
    (series_coordinates hh T hT (![A,B,C] : Fin 3 → LocalizedCorrectionDirection d h)).input u =
      ⟨T.K 0 + (u 0 • convKer A.k+u 1 • convKer B.k+u 2 • convKer C.k),
        T.F 0 + (u 0 • A.F+u 1 • B.F+u 2 • C.F),
        T.G + (u 0 • A.G+u 1 • B.G+u 2 • C.G)⟩ := by
  simp [series_coordinates,correction_coordinates_of_directions,CorrectionCoordinates.input,
    correctionFamily,LocalizedCorrectionDirection.tensors,Fin.sum_univ_three,eval_zero_coefficients]

theorem series_scalar_three {d : ℕ} {h : ℝ} (hh : 0 < h)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (A B C : LocalizedCorrectionDirection d h) (u : Fin 3 → ℝ) :
    (series_coordinates hh T hT (![A,B,C] : Fin 3 → LocalizedCorrectionDirection d h)).scalar u =
      T.K 0 0 + (u 0 • A.k + u 1 • B.k + u 2 • C.k) := by
  simp [series_coordinates,correction_coordinates_of_directions,CorrectionCoordinates.scalar,
    scalarFamily,Fin.sum_univ_three]

theorem series_budget_three {d : ℕ} {h : ℝ} (hh : 0 < h)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (A B C : LocalizedCorrectionDirection d h) (u : Fin 3 → ℝ) :
    (series_coordinates hh T hT (![A,B,C] : Fin 3 → LocalizedCorrectionDirection d h)).budget u =
      A.norm.toReal*|u 0|+B.norm.toReal*|u 1|+C.norm.toReal*|u 2| := by
  change (∑ j : Fin 3, ((![A,B,C] : Fin 3 → LocalizedCorrectionDirection d h) j).norm.toReal *
    |u j|) = _
  simp [Fin.sum_univ_three]

end SigmaModel.DriftMapOneStepBounds
