module

public import Phi44Eps.Proofs.S1112.Shifted.Resolvent
public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Free.Fourier

/-!
# The shifted covariance: masses and Fourier transform

`shiftedCovarianceMass_of` proves `ShiftedCovariance.partMass.Stmt` (paper `paper/phi44eps.tex`, lines 4318–4330), from the masses and the symmetry of `𝒫_r`. With `m = y_*/d_r` one has `|u_r| m = y_* - 1`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Shifted

theorem cutMass_pos {ε r : ℝ} (h : ε < 1) (hr : 0 < r) : 0 < cutMass ε r :=
  div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))

theorem shiftedCov_eq (ε r : ℝ) : shiftedCov ε r = resolventSeries (massShift ε r) (fixedCutCov ε r) := rfl

/-- The shift of the mass: `u_r ≤ 0` and `|u_r| y_*/d_r = y_* - 1`. -/
theorem abs_massShift_mul {ε r : ℝ} (hd : 0 < cutMass ε r) (hy : 1 ≤ fixedMass ε) :
    massShift ε r ≤ 0 ∧ |massShift ε r| = cutMass ε r * (fixedMass ε - 1) / fixedMass ε ∧ |massShift ε r| * (fixedMass ε / cutMass ε r) = fixedMass ε - 1 := by
  have hy0 : 0 < fixedMass ε := by linarith
  have e : massShift ε r = -(cutMass ε r * (fixedMass ε - 1) / fixedMass ε) := by
    rw [massShift]
    field_simp
    ring
  have h0 : 0 ≤ cutMass ε r * (fixedMass ε - 1) / fixedMass ε := div_nonneg (mul_nonneg hd.le (by linarith)) hy0.le
  rw [e, abs_neg, abs_of_nonneg h0]
  refine ⟨by linarith, rfl, ?_⟩
  field_simp

theorem starConfig_univ {m : ℕ} [NeZero m] (ν : Fin m → Measure Space) [∀ i, SigmaFinite (ν i)] : starConfig ν Set.univ = ∏ i, ν i Set.univ := by
  rw [starConfig, Measure.map_apply (by unfold pinConfig; fun_prop) MeasurableSet.univ, Set.preimage_univ, Measure.pi_univ]

end Shifted

open Shifted

/-- **The mass of the shifted covariance** (lines 4318–4330). -/
theorem shiftedCovarianceMass_of (_h1 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) (h2 : Phi44Eps.CutoffFixedPointData.partMass.Stmt)
    (_h3 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h4 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (_h5 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt)
    (_h6 : Phi44Eps.LimitCovariance.Stmt) : Phi44Eps.ShiftedCovariance.partMass.Stmt := by
  obtain ⟨C, ε₁, hε₁, H2⟩ := h2
  obtain ⟨ε₂, hε₂, H4⟩ := h4
  refine ⟨4 * |C|, min (min ε₁ ε₂) (min 1 (1 / (2 * (|C| + 1)))), by positivity, fun ε h0 hlt r hr => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 ∧ ε < 1 / (2 * (|C| + 1)) := by simpa only [lt_min_iff] using hlt
  obtain ⟨y1, y2, -, -, -, Hr⟩ := H2 ε h0 e1
  obtain ⟨m1, m2⟩ := Hr r hr
  obtain ⟨he, -⟩ := H4 ε h0 e2 r hr
  have hd := cutMass_pos e3 hr
  obtain ⟨u1, u2, u3⟩ := abs_massShift_mul hd y1
  set y := fixedMass ε
  set d := cutMass ε r
  have hy0 : 0 < y := by linarith
  have hCε : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) h0.le
  have hCε' : |C| * ε ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at e4
    nlinarith [abs_nonneg C]
  have hCε0 : 0 ≤ |C| * ε := by positivity
  have hfin : IsFiniteMeasure (fixedCutCov ε r) := ⟨by rw [m1]; exact ENNReal.ofReal_lt_top⟩
  have hm : (fixedCutCov ε r).real Set.univ = y / d := by rw [measureReal_def, m1, ENNReal.toReal_ofReal (by positivity)]
  have hu : |massShift ε r| * (fixedCutCov ε r).real Set.univ < 1 := by rw [hm, u3]; linarith
  have hsum : shiftedCov ε r Set.univ = d⁻¹ := by
    have e5 : massShift ε r * (y / d) = -(y - 1) := by rw [← u3, abs_of_nonpos u1]; ring
    rw [shiftedCov_eq, resolventSeries_univ hu he, hm, e5, sub_neg_eq_add, add_sub_cancel, div_right_comm, div_self hy0.ne', one_div]
  refine ⟨?_, u1, isFiniteMeasure_majorant hu, ?_, hsum, fun q => ?_, ?_, ?_⟩
  · have h5 : |massShift ε r| ≤ d * (y - 1) := by
      rw [u2]
      exact div_le_self (mul_nonneg hd.le (by linarith)) y1
    have h6 : d * (y - 1) ≤ d * (4 * |C| * ε) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [abs_of_nonpos u1] at h5
    linarith
  · refine (Measure.le_iff'.1 (resolventSeries_variation_le hu) _).trans ?_
    rw [majorant_univ hu, hm, u3]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_div, div_le_div_iff₀ (mul_pos hd (by linarith)) hd]
    have h7 : y ≤ (1 + 4 * |C| * ε) * (1 - (y - 1)) := by nlinarith
    calc y * d ≤ (1 + 4 * |C| * ε) * (1 - (y - 1)) * d := mul_le_mul_of_nonneg_right h7 hd.le
      _ = _ := by ring
  · obtain ⟨f1, f2⟩ := resolventSeries_fourier hu he q
    exact ⟨by linarith [(abs_lt.1 f1).2], f2⟩
  · have hG := FreeField.freeCutCov_univ h0.le e3 hr
    have : IsFiniteMeasure (freeCutCov ε r) := ⟨by rw [hG]; exact ENNReal.ofReal_lt_top⟩
    rw [covDefect, _root_.sub_apply, hsum, signedDiff_apply _ _ MeasurableSet.univ, measureReal_zero_apply, measureReal_def, hG, ENNReal.toReal_ofReal (inv_nonneg.2 hd.le), sub_zero, sub_self]
  · have h8 : (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε)) • fixedCutStar ε r) Set.univ = fixedCutShape ε 2 r Set.univ := by
      rw [m2, Measure.smul_apply, fixedCutStar, starConfig_univ, Fin.prod_const, m1, smul_eq_mul, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul' (by positivity)]
    have h9 : IsFiniteMeasure (fixedCutShape ε 2 r) := ⟨by rw [m2]; exact ENNReal.ofReal_lt_top⟩
    have h10 : IsFiniteMeasure (ENNReal.ofReal (6 * fixedCoupling ε * r ^ (-ε)) • fixedCutStar ε r) := ⟨by rw [h8]; exact measure_lt_top _ _⟩
    rw [vertexDefect, signedDiff_apply (X := Fin 4 → Space) (fixedCutShape ε 2 r) _ MeasurableSet.univ, measureReal_def, measureReal_def, h8]
    exact sub_self _

end Phi44Eps.Proofs
