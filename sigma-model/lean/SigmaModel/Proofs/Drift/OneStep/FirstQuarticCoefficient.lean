module

public import SigmaModel.Proofs.Drift.OneStep.TimeCorrectionDerivative
public import SigmaModel.Proofs.Drift.OneStep.TimePathPositivity
import SigmaModel.Proofs.Drift.PlaneMap.Grid

/-!
# The finite first quartic time coefficient

L2400–L2402. Differentiating the finite quartic map gives
the first correction direction and the zeroth second correction.
-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity

theorem square_first_quartic_coefficient {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε a R : ℝ} (hh : 0 < h) (hε : 0 < ε) (ha : 0 < a) (hR : 0 ≤ R)
    (hsetup : ∀ k, IsDriftScalar F h ε k →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol k p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-a * euclNorm (y-x)))
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hForm : IsForm F (T.K 0 0)) (hA₁ : driftAffine (T.K 1 0) = 0)
    (hA₂ : driftAffine (T.K 2 0) = 0) (s : ℕ) :
    let W := localized_series_direction T hT 1 hA₁ (T.F 1) (hT.2.1 1)
    (fun I w => deriv (fun t => driftSquareMap φ L (s+3) (T.eval t) t 4 I w) 0) =
      squareCorrectionDerivative (L := L) φ s (T.eval 0) W 4 0 +
      squareCorrections φ L s (T.eval 0) 4 1 := by
  intro W
  have hPos := time_path_positive hg hh hε ha hR hsetup T hT hForm hA₁ hA₂
  let P := Periods.square (L*(s+3)) (L*(s+3))
  let V := squarePeriods s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P V
  let U (t : ℝ) := (T.eval t).fold P
  have hU : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (Matrix.of (U t).K+Qᵀ*Q) ∧
      ((Matrix.of (U t).K+Qᵀ*Q)⁻¹ : Matrix _ _ ℝ).PosSemidef :=
    hPos.mono fun t ht => ht s
  obtain ⟨hSmooth,hEntries⟩ := square_time_corrections_smooth hg hh T hT s hU
  have hQ : ∀ y, (∑ z,Q y z) ≠ 0 := by
    intro y
    rw [DriftPlaneMap.average_matrix_row_sum hg]
    exact one_ne_zero
  have hInput : ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (U t).F I w = A w) ∧
      ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (U t).G I w = A w :=
    hEntries.mono fun t ht => ⟨ht 4 (.inl rfl),ht 6 (.inr rfl)⟩
  funext I w
  have hA := hSmooth 4 0 I w
  have hH := hSmooth 4 1 I w
  have hA' : ContDiffAt ℝ 1 (fun t => (driftFiniteCorrections Q (U t) 4).1 I w) 0 := by
    exact (show ContDiffAt ℝ 2 (fun t => (driftFiniteCorrections Q (U t) 4).1 I w) 0 by
      simpa using hA).of_le (by decide)
  have hH' : ContDiffAt ℝ 1 (fun t => (driftFiniteCorrections Q (U t) 4).2 I w) 0 := by
    exact (show ContDiffAt ℝ 2 (fun t => (driftFiniteCorrections Q (U t) 4).2 I w) 0 by
      simpa using hH).of_le (by decide)
  have h := finite_quartic_time_coefficient Q U hQ hInput I w hA' hH'
  have hDeriv := time_correction_derivative_eq hg hh hε ha hR hsetup T hT hForm hA₁ hA₂
    s 4 0 I w
  simp only [squareCorrections,ite_true] at hDeriv
  rw [hDeriv] at h
  exact h

end SigmaModel.DriftMapOneStepBounds
