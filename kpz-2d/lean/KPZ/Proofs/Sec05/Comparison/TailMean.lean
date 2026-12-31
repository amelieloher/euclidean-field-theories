module

public import KPZ.Proofs.Sec05.Comparison.TailRatio
public import KPZ.Statements.Sec05.Energy
public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Value.Thermal
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Expected loss from changing the smoothing time

The energy and velocity hypotheses bound the expectation of the logarithmic
normalizer.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Comparison

private theorem expected_pairing_le {η : Mollifier} {d v r : ℝ} {l : ℝ≥0∞}
    {μ : Measure Height} {C : ℝ}
    (hi : Integrable (fun h : Height => pairing η d v l (maximiser r h 0) (maximiser r h 0)) μ)
    (hv : 0 ≤ v) (hu : 0 ≤ referenceCoupling η d v)
    (h : eLpNorm (fun h : Height => pairing η d v l (maximiser r h 0) (maximiser r h 0)) 1 μ ≤
      ENNReal.ofReal (C * referenceCoupling η d v)) :
    (∫ h : Height, pairing η d v l (maximiser r h 0) (maximiser r h 0) ∂μ) ≤
      max C 0 * referenceCoupling η d v := by
  have hn (h : Height) : 0 ≤ pairing η d v l (maximiser r h 0) (maximiser r h 0) := by
    rw [Energy.pairing_eq_strength_mul]
    exact mul_nonneg hv (Energy.pairDensity_nonneg η d l _)
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable] at h
  have he : (∫⁻ h : Height, ‖pairing η d v l (maximiser r h 0) (maximiser r h 0)‖ₑ ∂μ) =
      ENNReal.ofReal (∫ h : Height, pairing η d v l (maximiser r h 0) (maximiser r h 0) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    exact lintegral_congr fun h => Real.enorm_eq_ofReal (hn h)
  rw [he] at h
  have hC : 0 ≤ max C 0 * referenceCoupling η d v := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (h.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)))

/-- Uniform expectation bound for the logarithmic loss on the interval used
in the spatial tail argument. -/
public theorem expected_logLoss_le (hV : MeanVelocity.partIdentity.Stmt)
    {η : Mollifier} {u₀ d v s C : ℝ} {l : ℝ≥0∞} {μ : Measure Height}
    (hw : WeakCoupling η u₀ d v) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) (hs : 1 ≤ s) (hs₂ : s ≤ 2)
    (henergy : ∀ r ∈ Ioo s (2 * s),
      eLpNorm (fun h : Height => pairing η d v l (maximiser r h 0) (maximiser r h 0)) 1 μ ≤
        ENNReal.ofReal (C * referenceCoupling η d v)) :
    Integrable (logLoss s) μ ∧ ∫ h, logLoss s h ∂μ ≤
      Real.log 2 + max C 0 * referenceCoupling η d v := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl₀ := zero_lt_one.trans_le hl
  have hdl := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  have hs₀ := zero_lt_one.trans_le hs
  have hs₂₀ : 0 < 2 * s := by positivity
  have ho := ValueProof.integrable_osc Foundations.stationaryMoments
    hw.d_pos hw.v_pos.le hdl hlt hμ
  have hi (r : ℝ) (hr : 0 < r) := ValueProof.integrable_smoothed hl₀ hlt hμ.2.1 ho hr
  have hder (r : ℝ) (hr : 0 < r) := (ValueProof.expectedHeight_derivative
    Foundations.stationaryInvariance Foundations.stationaryMoments hw.d_pos hw.v_pos.le
    hdl hlt hμ hr).2
  obtain ⟨r, hr, he⟩ := exists_deriv_eq_slope (ValueProof.expectedHeight μ)
    (show s < 2 * s by linarith) (fun x hx => (hder x (hs₀.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hder x (hs₀.trans hx.1)).differentiableAt.differentiableWithinAt)
  have he' := hder r (hs₀.trans hr.1) |>.deriv
  rw [he'] at he
  obtain ⟨_,hPair,_,hvel,hn⟩ := hV η d v l hw.d_pos hw.v_pos.le hdl hlt μ hμ r (hs₀.trans hr.1)
  have henergy' := expected_pairing_le hPair hw.v_pos.le hw.coupling_pos.le (henergy r hr)
  have hgrad : (∫ h : Height, ‖fderiv ℝ (smoothedHeight r h) 0‖ ^ 2 ∂μ) / 2 ≤
      max C 0 * referenceCoupling η d v / 2 := by linarith only [hvel, hn, henergy']
  have hbound := le_trans he.symm.le hgrad
  have hdiff := (div_le_iff₀ (show 0 < 2 * s - s by linarith)).mp hbound
  have hb : (max C 0 * referenceCoupling η d v / 2) * (2 * s - s) ≤
      max C 0 * referenceCoupling η d v := by
    calc
      _ ≤ (max C 0 * referenceCoupling η d v / 2) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity [hw.coupling_pos])
      _ = _ := by ring
  have hconst : Integrable (fun _ : Height => Real.log 2) μ := integrable_const _
  refine ⟨(hconst.add (hi _ hs₂₀)).sub (hi _ hs₀), ?_⟩
  unfold logLoss
  have hsum : Integrable (fun h : Height => Real.log 2 + smoothedHeight (2 * s) h 0) μ :=
    hconst.add (hi _ hs₂₀)
  rw [integral_sub hsum (hi _ hs₀), integral_add hconst (hi _ hs₂₀)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change Real.log 2 + ValueProof.expectedHeight μ (2 * s) - ValueProof.expectedHeight μ s ≤ _
  linarith only [hdiff.trans hb]

end KPZ.Comparison
