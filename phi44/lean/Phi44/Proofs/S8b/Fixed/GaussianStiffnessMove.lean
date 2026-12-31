module

public import Phi44.Proofs.S8b.Fixed.GaussianFactors
import Phi44.Proofs.S8b.Zstep.CovarianceFactors
import Phi44.Proofs.S8b.Zstep.RelativeCovariance

/-! Stiffness variation of reference averages using relative covariance
order and a common standard Gaussian. -/

open MeasureTheory Matrix
open scoped Matrix MatrixOrder

namespace Phi44.Proofs.Fixed

/-- At fixed mass, relative covariance order gives a coupling with
increments of order the stiffness difference. -/
public theorem refAvgDeriv_stiffness_move {b N : ℕ} [NeZero b] [NeZero N] {m k : ℕ}
    {ν ν' t r E V : ℝ} (ht : 0 < t) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2) (hr : 0 < r) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hA : (refCov b m N ν t).PosDef) (hB : (refCov b m N ν' t).PosDef)
    (hVa : ∀ u, refCov b m N ν t u u ≤ V) (hVb : ∀ u, refCov b m N ν' t u u ≤ V)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ (k + 1 : ℕ) H) (hjet : DerivBound r (k + 1) H E)
    (xs : Fin k → TorusSite N)
    (hiX : Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N ν t))
    (hiY : Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N ν' t)) :
    |refAvgDeriv b m N ν' t k H xs - refAvgDeriv b m N ν t k H xs| ≤
      E * |ν' - ν| * (4 * V + 2 * Real.exp (2 * V)) *
        ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 * env r 1 xs := by
  have move {a c : ℝ} (ha : a ∈ Set.Icc (1 / 2 : ℝ) 2)
      (hac : a < c)
      (hA : (refCov b m N a t).PosDef) (hB : (refCov b m N c t).PosDef)
      (hVa : ∀ u, refCov b m N a t u u ≤ V) (hVb : ∀ u, refCov b m N c t u u ≤ V)
      (hiX : Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N a t))
      (hiY : Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N c t)) :
      |refAvgDeriv b m N c t k H xs - refAvgDeriv b m N a t k H xs| ≤
        E * (c - a) * (4 * V + 2 * Real.exp (2 * V)) *
          ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 * env r 1 xs := by
    let q := 1 + 2 * (c - a)
    have hq : 1 ≤ q := by dsimp [q]; linarith
    have hh := zstep_reference_covariance_order b N m ht ha hac.le
    obtain ⟨S, T, hSS, hTT, hΔ⟩ := zstep_covariance_factors hA hB hq hh.1 hh.2
    have hinc (u : TorusSite N) : ((T - S) * (T - S)ᵀ) u u ≤ 4 * V * (c - a) ^ 2 := by
      have hdiag : 0 ≤ (((q - 1) ^ 2 • refCov b m N a t) - (T - S) * (T - S)ᵀ) u u :=
        (Matrix.le_iff.mp hΔ).diag_nonneg
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
      refine (sub_nonneg.mp hdiag).trans ?_
      have h := mul_le_mul_of_nonneg_left (hVa u) (sq_nonneg (q - 1))
      dsimp [q] at h
      nlinarith only [h]
    exact refAvgDeriv_move_of_factors (sub_pos.mpr hac) hr hE (by positivity)
      hA hB hVa hVb S T hSS hTT hinc hH hjet xs hiX hiY
  rcases lt_trichotomy ν ν' with h | h | h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact move hν h hA hB hVa hVb hiX hiY
  · subst ν'
    simp
  · rw [abs_sub_comm (refAvgDeriv _ _ _ ν' t _ _ _), abs_sub_comm ν' ν, abs_of_pos (sub_pos.mpr h)]
    exact move hν' h hB hA hVb hVa hiY hiX

end Phi44.Proofs.Fixed
