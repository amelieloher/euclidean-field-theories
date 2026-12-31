module

public import SigmaModel.Proofs.Drift.OneStep.SeriesDirections
public import SigmaModel.Proofs.Drift.OneStep.CorrectionCoordinateSmooth
import SigmaModel.Proofs.Drift.OneStep.QuadraticPathJet

/-!
# Reading the first correction time derivative

L2400–L2408. The second scalar coefficient has zero first
time derivative. The first correction derivative is consequently
the directional derivative of the leading input in the first
scalar and quartic coefficients.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity

@[expose] def correctionRayInput {d : ℕ} {h : ℝ} (T : DriftTensors d Lattice)
    (V : LocalizedCorrectionDirection d h) (t : ℝ) : DriftTensors d Lattice :=
  ⟨T.K+t • convKer V.k,T.F+t • V.F,T.G+t • V.G⟩

@[expose] noncomputable def squareCorrectionDerivative {d L : ℕ} [NeZero L] {h : ℝ}
    (φ : ℝ → ℝ) (s : ℕ) (A : DriftTensors d Lattice)
    (V : LocalizedCorrectionDirection d h) (m : ℕ) (p : Fin 2) :
    DriftTensor d (Site (s+3) (s+3)) m :=
  fun I w => deriv (fun t : ℝ => squareCorrections φ L s (correctionRayInput A V t) m p I w) 0

theorem time_correction_derivative_eq {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε a R : ℝ} (hh : 0 < h) (hε : 0 < ε) (ha : 0 < a) (hR : 0 ≤ R)
    (hsetup : ∀ k, IsDriftScalar F h ε k →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol k p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-a * euclNorm (y-x)))
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hForm : IsForm F (T.K 0 0)) (hA₁ : driftAffine (T.K 1 0) = 0)
    (hA₂ : driftAffine (T.K 2 0) = 0) (s m : ℕ) (p : Fin 2)
    (I : Fin m → Site (s+3) (s+3)) (w : Fin m → Amb d) :
    deriv (fun t => squareCorrections φ L s (T.eval t) m p I w) 0 =
      squareCorrectionDerivative (L := L) φ s (T.eval 0)
        (localized_series_direction T hT 1 hA₁ (T.F 1) (hT.2.1 1)) m p I w := by
  let V := localized_series_direction T hT 1 hA₁ (T.F 1) (hT.2.1 1)
  let W := localized_series_direction T hT 2 hA₂ 0 (zero_tensor_local d 4 h)
  let S := series_coordinates hh T hT (![V,W] : Fin 2 → LocalizedCorrectionDirection d h)
  let v : Fin 2 → ℝ := ![1,0]
  let z : Fin 2 → ℝ := ![0,1]
  have hBase : IsDriftScalar F h 0 (S.scalar 0) := by
    simpa [S,series_coordinates,correction_coordinates_of_directions,
      CorrectionCoordinates.scalar,scalarFamily] using
      (leading_isDriftScalar le_rfl hForm (scalar_row_conv hT 0) hT :
        IsDriftScalar F h 0 (T.K 0 0))
  let f (u : Fin 2 → ℝ) := squareCorrections φ L s (S.input u) m p I w
  have hf : ContDiffAt ℝ 2 f 0 :=
    correction_coordinate_smooth hg hh hε ha hR hsetup S 0 hBase s m p I w 2
  have he (t : ℝ) : S.input (0+t • v+t^2 • z) = T.eval t := by
    dsimp only [S,series_coordinates,correction_coordinates_of_directions,
      CorrectionCoordinates.input,correctionFamily]
    congr 1
    · funext x y
      simp [v,z,V,W,LocalizedCorrectionDirection.tensors,localized_series_direction,
        Fin.sum_univ_two,DriftSeries.eval,Fin.sum_univ_three,
        ← scalar_row_conv hT 1,← scalar_row_conv hT 2]
      ring
    · funext I w
      simp [v,z,V,W,LocalizedCorrectionDirection.tensors,localized_series_direction,
        Fin.sum_univ_two,DriftSeries.eval]
    · funext I w
      simp [v,z,V,W,LocalizedCorrectionDirection.tensors,localized_series_direction,
        Fin.sum_univ_two,DriftSeries.eval]
  have he' (t : ℝ) : S.input (0+t • v) = correctionRayInput (T.eval 0) V t := by
    dsimp only [S,series_coordinates,correction_coordinates_of_directions,
      CorrectionCoordinates.input,correctionFamily,correctionRayInput]
    congr 1 <;> simp [v,V,W,LocalizedCorrectionDirection.tensors,localized_series_direction,
      Fin.sum_univ_two]
  have h := quadratic_path_first f 0 v z hf
  simp only [f,he,he'] at h
  exact h

end SigmaModel.DriftMapOneStepBounds


