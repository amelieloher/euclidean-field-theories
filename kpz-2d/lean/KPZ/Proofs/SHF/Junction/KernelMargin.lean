module

public import KPZ.Statements.Window
public import KPZ.Proofs.Sec08.MomentKernels.TimeMargin
import KPZ.Proofs.Sec08.Resolvent.Cutoff
import KPZ.Proofs.Sec08.Resolvent.Mollifier

/-!
# Lemma 3.2 of the SHF paper: the margin that the short time gains

(e.BS), (e.gain) and (e.margin) of `paper-shf/sections/03-junction.tex` (Section 3.2), at the
time `T ≤ 1` itself (with `λ = μ/T`) instead of after the change to the unit `√T`: if
`ε < c₀ √T`, the weighted time that two particles spend together up to any time `t ≤ T` is at most
`1/v - (1 + log(1/T))/(4π)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- The constant of (e.BS), from `resolventCutoff_weighted_log`. -/
@[expose] public noncomputable def junctionBSConst (η : Mollifier) : ℝ :=
  η.autocorr 0 + (4 * Real.pi)⁻¹ + 4 + 5 * ((4 * Real.pi)⁻¹ + 2)

/-- The number `μ` of the proof of Lemma 3.2, `(4π)⁻¹ log μ = V' + C_{BS} + (4π)⁻¹`. -/
@[expose] public noncomputable def junctionMu (η : Mollifier) (V' : ℝ) : ℝ :=
  Real.exp (4 * Real.pi * (V' + junctionBSConst η) + 1)

public theorem junctionBSConst_nonneg (η : Mollifier) : 0 ≤ junctionBSConst η := by
  have h : 0 ≤ η.autocorr 0 := by
    simpa only [rescale, one_pow, inv_one, smul_zero, one_mul] using
      resolvent_rescale_autocorr_nonneg η (d := 1) 0
  unfold junctionBSConst
  positivity

public theorem one_le_junctionMu (η : Mollifier) {V' : ℝ} (hV : 0 ≤ V') :
    1 ≤ junctionMu η V' := by
  unfold junctionMu
  apply Real.one_le_exp
  have := junctionBSConst_nonneg η
  positivity

public theorem log_junctionMu (η : Mollifier) (V' : ℝ) :
    Real.log (junctionMu η V') = 4 * Real.pi * (V' + junctionBSConst η) + 1 := by
  unfold junctionMu
  exact Real.log_exp _

/-- (e.margin): with `λ = μ/T` and `ε < μ^{-1/2} √T`, the margin of the weighted first-interaction
integral is `c = (1 + log(1/T))/(4π)`, and `c v ≤ 1`. -/
public theorem junction_margin (η : Mollifier) {V' d v : ℝ} (hV : 1 ≤ V') (hw : Window V' d v)
    {l : ℝ≥0∞} (hl : 4 ≤ l) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hdT : d < (Real.sqrt (junctionMu η V'))⁻¹ * Real.sqrt T) :
    (1 + Real.log (1 / T)) / (4 * Real.pi) * v ≤ 1 ∧
    ∀ t : ℝ, 0 < t → t ≤ T →
      (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-(junctionMu η V' / T) * s) *
          moments_rowEnvelope η d l s * Real.sqrt (t / (t - s)))) ≤
        ENNReal.ofReal (1 / v - (1 + Real.log (1 / T)) / (4 * Real.pi)) := by
  set μ := junctionMu η V' with hμdef
  set K := junctionBSConst η
  have hK := junctionBSConst_nonneg η
  have hμ1 : 1 ≤ μ := one_le_junctionMu η (zero_le_one.trans hV)
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ1
  have hlogμ : Real.log μ = 4 * Real.pi * (V' + K) + 1 := log_junctionMu η V'
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hπ : 0 < Real.pi := Real.pi_pos
  -- `log(1/d) > (log μ + log(1/T))/2`
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ0
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hd2 : d ^ 2 < T / μ := by
    have h0 : 0 ≤ d := hd.le
    have h1 : d ^ 2 < ((Real.sqrt μ)⁻¹ * Real.sqrt T) ^ 2 := pow_lt_pow_left₀ hdT h0 (by norm_num)
    rwa [mul_pow, inv_pow, Real.sq_sqrt hμ0.le, Real.sq_sqrt hT.le, inv_mul_eq_div] at h1
  have hlogd : Real.log (d ^ 2) < Real.log T - Real.log μ := by
    rw [← Real.log_div hT.ne' hμ0.ne']
    exact Real.log_lt_log (by positivity) hd2
  have hlog2 : Real.log (d ^ 2) = 2 * Real.log d := by
    rw [Real.log_pow]; norm_num
  have hinvd : Real.log (1 / d) = -Real.log d := by rw [one_div, Real.log_inv]
  have hinvT : Real.log (1 / T) = -Real.log T := by rw [one_div, Real.log_inv]
  have hLT : 0 ≤ Real.log (1 / T) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hT, hT1⟩)
  have hwin := hw.log_le
  have h4π : (2 * Real.pi)⁻¹ = 2 * (4 * Real.pi)⁻¹ := by field_simp; ring
  -- `1/v ≥ K + c`
  have hcv' : (1 + Real.log (1 / T)) / (4 * Real.pi) + K ≤ 1 / v := by
    have e1 : (2 * Real.pi)⁻¹ * Real.log (1 / d) =
        (4 * Real.pi)⁻¹ * (-(2 * Real.log d)) := by rw [hinvd, h4π]; ring
    have e2 : (4 * Real.pi)⁻¹ * (Real.log μ + Real.log (1 / T)) =
        V' + K + (1 + Real.log (1 / T)) / (4 * Real.pi) := by
      rw [hlogμ]; field_simp; ring
    have h3 : (4 * Real.pi)⁻¹ * (Real.log μ + Real.log (1 / T)) ≤
        (4 * Real.pi)⁻¹ * (-(2 * Real.log d)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hinvT]; linarith
    linarith
  refine ⟨?_, ?_⟩
  · have hc : (1 + Real.log (1 / T)) / (4 * Real.pi) ≤ 1 / v := by linarith
    calc (1 + Real.log (1 / T)) / (4 * Real.pi) * v ≤ 1 / v * v :=
          mul_le_mul_of_nonneg_right hc hv.le
      _ = 1 := by field_simp
  intro t ht htT
  have hlam : 1 ≤ μ / T := (one_le_div hT).2 (hT1.trans hμ1)
  have hmono : (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-(μ / T) * s) *
        moments_rowEnvelope η d l s * Real.sqrt (t / (t - s)))) ≤
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-(μ / T) * s) *
        resolventCutoff η d s * Real.sqrt (t / (t - s))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact min_le_min le_rfl (resolvent_periodize_heat_zero_le_cutoff hl hs.1)
  refine hmono.trans ((resolventCutoff_weighted_log η hd hlam ht (htT.trans hT1)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hmin : min (d ^ 2) (μ / T)⁻¹ = d ^ 2 := by
    apply min_eq_left
    rw [inv_div]; exact hd2.le
  rw [hmin]
  have hl1 : Real.log ((μ / T)⁻¹ / d ^ 2) = Real.log T - Real.log μ - 2 * Real.log d := by
    rw [inv_div, Real.log_div (by positivity) (by positivity), Real.log_div hT.ne' hμ0.ne', hlog2]
  rw [hl1]
  have hKe (x : ℝ) : x + η.autocorr 0 + (4 * Real.pi)⁻¹ + 4 + 5 * ((4 * Real.pi)⁻¹ + 2) =
      x + K := by
    simp only [K, junctionBSConst]; ring
  rw [hKe]
  have e1 : (2 * Real.pi)⁻¹ * Real.log (1 / d) = (4 * Real.pi)⁻¹ * (-(2 * Real.log d)) := by
    rw [hinvd, h4π]; ring
  have e3 : (4 * Real.pi)⁻¹ * (Real.log T - Real.log μ - 2 * Real.log d) + K =
      (2 * Real.pi)⁻¹ * Real.log (1 / d) - V' - (1 + Real.log (1 / T)) / (4 * Real.pi) := by
    rw [e1, hlogμ, hinvT]; field_simp; ring
  rw [e3]
  linarith

end KPZ.SHF
