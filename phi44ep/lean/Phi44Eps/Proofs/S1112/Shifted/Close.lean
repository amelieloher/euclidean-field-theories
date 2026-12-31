module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S1112.Shifted.Density
import Phi44Eps.Proofs.S1112.Shifted.Masses
import Phi44Eps.Proofs.S1112.Shifted.Pairing
import Phi44Eps.Proofs.S1112.Shifted.Powers

/-!
# Close points

`shiftedCovarianceClose_of` proves `ShiftedCovariance.partClose.Stmt` (e.ampl.conv, paper `paper/phi44eps.tex`, lines 4372–4377). The bounds for `𝒫₁` follow from its density bound `𝒫₁ ≤ 𝒢(x)dx` and from its total mass; those for
`|𝒫₁°|` follow term by term in the series, whose coefficients satisfy `|u₁| ≤ Cε`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open Shifted

private theorem lintegral_le_riesz {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) {P : Measure Space} (hP : P ≤ rieszMeasure ε) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂P ≤ ENNReal.ofReal (Real.Gamma (1 / 2)) * ∫⁻ x, f x * power (3 - alphaExp ε) x := by
  refine (lintegral_mono' hP le_rfl).trans ?_
  have hm : Measurable fun x => f x * power (3 - alphaExp ε) x := hf.mul (measurable_power _)
  rw [rieszMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_rieszKernel ε).ennreal_ofReal hf, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun x => ?_
  rw [Pi.mul_apply, mul_comm, mul_left_comm]
  exact mul_le_mul_right (ofReal_rieszKernel_le h0 h1 x) _

/-- **Close points** (e.ampl.conv, lines 4372–4377). -/
theorem shiftedCovarianceClose_of (h1 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) (h2 : Phi44Eps.CutoffFixedPointData.partMass.Stmt)
    (h3 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h4 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (h5 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt)
    (h6 : Phi44Eps.LimitCovariance.Stmt) : Phi44Eps.ShiftedCovariance.partClose.Stmt := by
  obtain ⟨_, ε₁, hε₁, H1⟩ := cutoffFixedPointDataDensity_of h1 h2 h3 h4 h5 h6
  obtain ⟨C, ε₂, hε₂, H2⟩ := h2
  obtain ⟨C₃, ε₃, hε₃, H3⟩ := h3
  -- the constants
  obtain ⟨G, hG⟩ : ∃ G, G = ENNReal.ofReal (Real.Gamma (1 / 2)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ENNReal.ofReal C₃ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = G * pairConst := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = G * (innerConst + innerConst) + M := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = A + A * B * 2 + B * 2 + 2 * M * 2 := ⟨_, rfl⟩
  have hGt : G ≠ ⊤ := hG ▸ ENNReal.ofReal_ne_top
  have hMt : M ≠ ⊤ := hM ▸ ENNReal.ofReal_ne_top
  have hAt : A ≠ ⊤ := hA ▸ ENNReal.mul_ne_top hGt pairConst_lt_top.ne
  have hit := innerConst_lt_top.ne
  have hBt : B ≠ ⊤ := hB ▸ ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hGt (ENNReal.add_ne_top.2 ⟨hit, hit⟩), hMt⟩
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hKt : K ≠ ⊤ := hK ▸ ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hAt, ENNReal.mul_ne_top (ENNReal.mul_ne_top hAt hBt) h2t⟩, ENNReal.mul_ne_top hBt h2t⟩,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h2t hMt) h2t⟩
  have k1 : A + A * B * 2 ≤ K := hK ▸ le_self_add.trans le_self_add
  have k2 : B * 2 ≤ K := hK ▸ le_add_self.trans le_self_add
  have k3 : 2 * M * 2 ≤ K := hK ▸ le_add_self
  refine ⟨K.toReal, min (min ε₁ (min ε₂ ε₃)) (min (1 / 5) (1 / (4 * ((|C| + 1) * (|C₃| + 1))))), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2, e3⟩, e4, e5⟩ : (ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃) ∧ ε < 1 / 5 ∧ ε < 1 / (4 * ((|C| + 1) * (|C₃| + 1))) := by simpa only [lt_min_iff] using hlt
  have hα : alphaExp ε = (3 + ε) / 2 := rfl
  have hP : fixedCutCov ε 1 ≤ rieszMeasure ε := (H1 ε h0 e1).2.1 1 one_pos
  obtain ⟨y1, y2, -, -, -, Hr⟩ := H2 ε h0 e2
  have hfin : IsFiniteMeasure (fixedCutCov ε 1) := ⟨by rw [(Hr 1 one_pos).1]; exact ENNReal.ofReal_lt_top⟩
  have hmom : ∫⁻ x, moment x ∂fixedCutCov ε 1 ≤ M := hM ▸ (H3 ε h0 e3).1
  have hd := cutMass_pos (ε := ε) (r := 1) (by linarith) one_pos
  have hd1 : cutMass ε 1 ≤ 1 := by
    rw [cutMass, Real.one_rpow]
    exact (div_le_one (Real.Gamma_pos_of_pos (by linarith))).2 (one_le_gamma (by linarith) (by linarith))
  -- the bounds for `𝒫₁`
  have hA' (y : Space) : ∫⁻ x, power 2 (x - y) ∂fixedCutCov ε 1 ≤ A * power (2 - alphaExp ε) y := by
    refine (lintegral_le_riesz h0.le e4.le hP ((measurable_power 2).comp (measurable_id.sub_const y))).trans ?_
    rw [hA, hG, mul_assoc]
    exact mul_le_mul_right (lintegral_two_powers_le (by linarith) (by linarith) y) _
  have hB' (y : Space) : ∫⁻ x, power (2 - alphaExp ε) (x - y) ∂fixedCutCov ε 1 ≤ B := by
    have hS : MeasurableSet {x : Space | ‖x - y‖ < 1} := measurableSet_lt (by fun_prop) measurable_const
    have hm : Measurable fun x : Space => power (2 - alphaExp ε) (x - y) := (measurable_power _).comp (measurable_id.sub_const y)
    rw [← lintegral_add_compl _ hS, hB]
    refine add_le_add ?_ ?_
    · rw [← lintegral_indicator hS]
      refine (lintegral_le_riesz h0.le e4.le hP (hm.indicator hS)).trans ?_
      rw [hG]
      refine mul_le_mul_right (le_trans (le_of_eq ?_) (lintegral_near_powers_le (α := alphaExp ε) (by linarith) (by linarith) y)) _
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ {x : Space | ‖x - y‖ < 1}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    · refine (setLIntegral_mono measurable_const fun x hx => ?_).trans ((setLIntegral_const _ 1).le.trans ?_)
      · have hx1 : 1 ≤ ‖x - y‖ := not_lt.1 hx
        rw [power, ENNReal.rpow_neg, ENNReal.inv_le_one]
        exact ENNReal.one_le_rpow (by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx1) (by linarith)
      · rw [one_mul]
        exact (measure_mono (Set.subset_univ _)).trans (univ_le_of_moment hmom)
  -- the coefficient of the series
  obtain ⟨-, u2, u3⟩ := abs_massShift_mul hd y1
  have hu0 : |massShift ε 1| ≤ |C| * ε := by
    rw [u2]
    refine (div_le_self (mul_nonneg hd.le (by linarith)) y1).trans ((mul_le_of_le_one_left (by linarith) hd1).trans ?_)
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) h0.le]
  have hsmall : ε * ((|C| + 1) * (|C₃| + 1)) ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at e5
    linarith
  have hC1 : |C| * ε * (|C₃| + 1) ≤ 1 / 4 := by
    refine le_trans ?_ hsmall
    have := mul_nonneg h0.le (by positivity : 0 ≤ |C₃| + 1)
    nlinarith
  have hC0 : 0 ≤ |C| * ε := by positivity
  have hu1 : |massShift ε 1| ≤ 1 := by nlinarith [mul_nonneg hC0 (abs_nonneg C₃)]
  have huM : ENNReal.ofReal |massShift ε 1| * (2 * M) ≤ 2⁻¹ := by
    have e : (2 : ℝ≥0∞) * ENNReal.ofReal C₃ = ENNReal.ofReal (2 * C₃) := by rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    rw [hM, e, ← ENNReal.ofReal_mul (abs_nonneg _), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |massShift ε 1| * (2 * C₃) ≤ |massShift ε 1| * (2 * (|C₃| + 1)) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₃]) (abs_nonneg _)
      _ ≤ |C| * ε * (2 * (|C₃| + 1)) := mul_le_mul_of_nonneg_right hu0 (by positivity)
      _ ≤ 2⁻¹ := by linarith
  have hC2 : C * ε ≤ 1 / 4 := by nlinarith [mul_nonneg hC0 (abs_nonneg C₃), mul_le_mul_of_nonneg_right (le_abs_self C) h0.le]
  have hvar : (shiftedCov ε 1).variation ≤ majorant (massShift ε 1) (fixedCutCov ε 1) := by
    refine resolventSeries_variation_le ?_
    rw [measureReal_def, (Hr 1 one_pos).1, ENNReal.toReal_ofReal (div_nonneg (by linarith) hd.le), u3]
    linarith
  have hKr : K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKt).symm
  have w2 (x : Space) : (‖x‖ₑ ^ 2)⁻¹ = power 2 x := by rw [power, ENNReal.rpow_neg, ENNReal.rpow_ofNat]
  have wα (x : Space) : (‖x‖ₑ ^ (2 - alphaExp ε))⁻¹ = power (2 - alphaExp ε) x := by rw [power, ENNReal.rpow_neg]
  have wy (y : Space) (hy : y ≠ 0) : ENNReal.ofReal (K.toReal * (1 + ‖y‖ ^ (alphaExp ε - 2))) = K * (1 + power (2 - alphaExp ε) y) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hKr, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one, power, neg_sub, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy)]
  refine ⟨fun μ hμ y hy => ?_, ?_⟩
  · simp only [w2, wα]
    rw [wy y hy, ← hKr]
    rcases hμ with rfl | rfl
    · refine ⟨(hA' y).trans (mul_le_mul' (le_self_add.trans k1) le_add_self), (hB' y).trans (le_trans ?_ k2)⟩
      exact le_mul_of_one_le_right zero_le one_le_two
    · refine ⟨(lintegral_mono' hvar le_rfl).trans ((first_majorant_le hmom huM hu1 hA' hB' y).trans ?_), (lintegral_mono' hvar le_rfl).trans ((second_majorant_le hmom huM hB' y).trans k2)⟩
      rw [mul_add, mul_one, add_comm]
      exact add_le_add (le_add_self.trans k1) (mul_le_mul_left (le_self_add.trans k1) _)
  · rw [← hKr]
    exact (lintegral_mono' hvar le_rfl).trans ((moment_majorant_le hmom huM).trans k3)

end Phi44Eps.Proofs
