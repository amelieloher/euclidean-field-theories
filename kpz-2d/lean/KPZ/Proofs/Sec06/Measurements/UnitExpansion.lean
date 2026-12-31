module

public import KPZ.Proofs.Sec06.Measurements.Velocity
public import KPZ.Statements.Sec06.ObservationExpansion
public import KPZ.Statements.Sec06.Functions
import KPZ.Proofs.Sec06.Measurements.Observation
import KPZ.Proofs.Sec06.Measurements.LogMoments
import KPZ.Proofs.Sec05.Interval.Constants
import KPZ.Proofs.Sec06.Spread

/-! The period-one velocity series in Step 4 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

public theorem unit_velocity_expansion (H : ObservationExpansion.Stmt)
    (HJ : SampledFunctionExpansion.Stmt) (η : Mollifier) (k : ℕ) :
    ∃ U D : ℝ, 0 < U ∧ 0 < D ∧ ∃ A : ℝ → ℕ → ℝ,
      (∀ d ∈ Ioc (0 : ℝ) 1, A d 0 = 0 ∧ ∀ j ≤ k, |A d j| ≤ D) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace 1 → Ω → ℝ), IsRegularWhiteNoise 1 ξ P →
        ∀ d v, WeakCoupling η U d v → ∀ μ, IsStationaryLaw η d v 1 μ →
          |velocity η d v 1 μ - expansionPolynomial k (referenceCoupling η d v) (A d)| ≤
            D * referenceCoupling η d v ^ (k + 1) := by
  obtain ⟨U, σ, C, hU, _, hC, Y, _, _, hYc, hY⟩ := height_observation_expansion H η k
  obtain ⟨V, D, hV, hD, L, hLc, hL⟩ := log_moments H η k
  obtain ⟨W, E, hW, hE, hR⟩ := log_approximation HJ η k
  refine ⟨min U (min V W), C + D + E, lt_min hU (lt_min hV hW), by positivity,
    fun d j => Y d 1 j - L d j, ?_, ?_⟩
  · intro d hd
    refine ⟨?_, ?_⟩
    · change Y d 1 0 - L d 0 = 0
      rw [(hYc d hd 1 le_rfl ENNReal.one_lt_top).1, (hLc d hd).1, sub_zero]
    · intro j hj
      have hh := ((hYc d hd 1 le_rfl ENNReal.one_lt_top).2 j hj).1
      simp only [Real.enorm_eq_ofReal_abs] at hh
      have hY₀ := (ENNReal.ofReal_le_ofReal_iff hC.le).mp hh
      exact (abs_sub _ _).trans ((add_le_add hY₀ ((hLc d hd).2 j hj)).trans
        (le_add_of_nonneg_right hE.le))
  · intro Ω _ P _ ξ hξ d v hweak μ hμ
    let u := referenceCoupling η d v
    have hu := hweak.coupling_pos
    have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨hweak.d_pos, hweak.d_le_one⟩
    obtain ⟨hiY, hYe⟩ := hY Ω P 1 ξ hξ le_rfl ENNReal.one_lt_top d v
      (Interval.weakCoupling_mono hweak (min_le_left _ _)) μ hμ
    have hLe := hL Ω P ξ hξ d v
      (Interval.weakCoupling_mono hweak ((min_le_right _ _).trans (min_le_left _ _))) μ hμ
    have hRe := (hR Ω P ξ hξ d v
      (Interval.weakCoupling_mono hweak ((min_le_right _ _).trans (min_le_right _ _))) μ hμ).2.2
    have hspread := spread_velocity hξ le_rfl ENNReal.one_lt_top hd hweak.v_pos hμ hiY
    have hspread' := (spreadEqSmoothedHeightDifference η d v 1 hd.1 hd.2 hweak.v_pos
      le_rfl ENNReal.one_lt_top μ hμ).2.2.2.2.2.1
    let y := ∫ p : Height × Ω, valueAlong η d v ξ 2 1 p.1 0 p.2 ∂μ.prod P
    let z := ∫ h, Real.log (heatStatistic h) ∂μ
    let q := ∫ h, MvPolynomial.eval (fun _ : Fin 1 => heatStatistic h) (logPolynomial k) ∂μ
    have hz : (∫ h, smoothedHeight 2 h 0 - smoothedHeight 1 h 0 ∂μ) = -z := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hμ.2.1] with h hh
      rw [show Real.log (heatStatistic h) = _ from heatRatio_log hh.1]
      ring
    rw [hz] at hspread'
    have hγ : velocity η d v 1 μ = y - z := by
      have hh := add_left_cancel (hspread.symm.trans hspread')
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have := (div_left_inj' hlog).mp hh
      change velocity η d v 1 μ - y = -z at this
      linarith
    have hP : expansionPolynomial k u (fun j => Y d 1 j - L d j) =
        expansionPolynomial k u (Y d 1) - expansionPolynomial k u (L d) := by
      simp only [expansionPolynomial, smul_sub, Finset.sum_sub_distrib]
    have hY' : |y - expansionPolynomial k u (Y d 1)| ≤ C * u ^ (k+1) := by
      simp only [ExpansionError, Real.enorm_eq_ofReal_abs] at hYe
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hYe
    change |velocity η d v 1 μ - expansionPolynomial k u (fun j => Y d 1 j - L d j)| ≤ _
    rw [hγ, hP]
    rw [show y - z - (expansionPolynomial k u (Y d 1) - expansionPolynomial k u (L d)) =
        (y - expansionPolynomial k u (Y d 1)) - ((z - q) + (q - expansionPolynomial k u (L d))) by ring]
    refine (abs_sub _ _).trans ((add_le_add hY' ((abs_add_le _ _).trans (add_le_add hRe hLe))).trans_eq ?_)
    ring

end KPZ.MeasurementExpansion
