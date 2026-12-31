module

import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Sec10.Stationary.Profiles
import KPZ.Proofs.Sec11.LimitIndependence.HeightMeasurability
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The centred spatial growth estimate of Proposition 10.4 in prelimit units
(Step 1 of the proof of Theorem 11.1). -/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

theorem side_pos : 0 < B.side :=
  lt_of_lt_of_le (by norm_num) B.side_ge

theorem cutoff_le_side : ENNReal.ofReal B.d ≤ B.side :=
  (ENNReal.ofReal_le_ofReal B.window.d_le_one).trans
    (by simpa only [ENNReal.ofReal_one] using (show (1 : ℝ≥0∞) ≤ 8 by norm_num).trans B.side_ge)

theorem size_ge_one (u : ℝ) : 1 ≤ B.size η u :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem size_pos (u : ℝ) : 0 < B.size η u :=
  zero_lt_one.trans_le (size_ge_one B u)

theorem radius_pos (hT : 0 < B.T) : 0 < B.radius η :=
  Real.sqrt_pos.2 (mul_pos hT (size_pos B _))

theorem periodic_ae (a : ℝ) : ∀ᵐ ω ∂B.P, IsPeriodic B.side (B.H a ω) :=
  Foundations.StationaryProof.flow_periodic_of_center_law (side_pos B) B.side_lt
    B.stationaryMeasure (B.stationary.measurable a) (B.heightLaw a)

theorem centered_measurable (a : ℝ) : Measurable (fun ω => center B.side (B.H a ω)) :=
  (Foundations.StationaryProof.measurable_center (side_pos B) B.side_lt).comp
    (B.stationary.measurable a)

theorem measurable_height_eval (s : ℝ) (x : Plane) :
    Measurable (fun ω => B.heightSlice s ω x) :=
  (ContinuousMap.measurable_eval x).comp (fixedTimes_measurable_heightSlice B s)

theorem measurable_sup_continuous {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SeparableSpace E] {f : Ω → E → ℝ≥0∞}
    (hm : ∀ x, Measurable (fun ω => f ω x)) (hc : ∀ ω, Continuous (f ω)) :
    Measurable (fun ω => ⨆ x, f ω x) := by
  by_cases h : Nonempty E
  · let := h
    have he (ω : Ω) : (⨆ x : E, f ω x) = ⨆ n, f ω (denseSeq E n) := by
      refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun n => le_iSup (f ω) (denseSeq E n))
      refine (denseRange_denseSeq E).induction_on x (isClosed_le (hc ω) continuous_const) ?_
      exact fun n => le_iSup (fun n => f ω (denseSeq E n)) n
    simp_rw [he]
    exact Measurable.iSup fun n => hm (denseSeq E n)
  · let : IsEmpty E := not_nonempty_iff.mp h
    simp only [iSup_of_empty]
    exact measurable_const

/-- Spatial growth relative to an arbitrary centre, with a choice of spatial unit. -/
@[expose] def spatialWeight (s : ℝ) (z : Plane) (k : ℝ) (ω : B.Ω) : ℝ≥0∞ :=
  ⨆ x : Plane, ENNReal.ofReal
    (|B.heightSlice s ω x - B.heightSlice s ω z| / (1 + k * ‖x - z‖) ^ (9 / 10 : ℝ))

theorem spatialWeight_measurable (s : ℝ) (z : Plane) {k : ℝ} (hk : 0 ≤ k) :
    Measurable (spatialWeight B s z k) := by
  apply measurable_sup_continuous
  · intro x
    exact ((continuous_abs.measurable.comp
      ((measurable_height_eval B s x).sub (measurable_height_eval B s z))).div_const _).ennreal_ofReal
  · intro ω
    apply ENNReal.continuous_ofReal.comp
    refine ((B.heightSlice s ω).continuous.sub continuous_const).abs.div ?_ ?_
    · apply (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const).norm)).rpow_const
      exact fun x => Or.inl (ne_of_gt (show 0 < 1 + k * ‖x - z‖ by positivity))
    · exact fun x => (Real.rpow_pos_of_pos (show 0 < 1 + k * ‖x - z‖ by positivity) _).ne'

theorem lp_le_of_ae_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ≥0∞} {p : ℝ≥0∞} (hX : AEMeasurable X P)
    {c : ℝ} (hc : 0 ≤ c) {D : ℝ}
    (h : ∀ᵐ ω ∂P, X ω ≤ ENNReal.ofReal c * Y ω)
    (hn : eLpNorm Y p P ≤ ENNReal.ofReal D) :
    MemLp X p P ∧ eLpNorm X p P ≤ ENNReal.ofReal (c * D) := by
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (f := X) (g := Y) (c := ENNReal.ofReal c) p
    hX.aestronglyMeasurable
    (by simpa only [enorm_eq_self] using h)
  have he' := he.trans (mul_le_mul_right hn (ENNReal.ofReal c))
  rw [← ENNReal.ofReal_mul hc] at he'
  exact ⟨he'.trans_lt ENNReal.ofReal_lt_top, he'⟩

theorem spatialWeight_bound {K C p s : ℝ}
    (hstat : ∀ y : Plane, ∀ u : ℝ, 2 ≤ u →
      K * growthRadius η B.d B.v B.Pp B.ξp u ≤ B.side.toReal →
      let X := fun ω => ⨆ x : Plane, ENNReal.ofReal
        (|smoothedHeight 1 (center B.side (B.H (B.T * s) ω)) x -
           smoothedHeight 1 (center B.side (B.H (B.T * s) ω)) y| /
           (1 + ‖x - y‖ / growthRadius η B.d B.v B.Pp B.ξp u) ^ (9 / 10 : ℝ))
      MemLp X (ENNReal.ofReal p) B.P ∧
        eLpNorm X (ENNReal.ofReal p) B.P ≤ ENNReal.ofReal (C * B.size η u))
    (z : Plane) {u : ℝ} (hu : 2 ≤ u) (hT : 0 < B.T)
    (hside : K * growthRadius η B.d B.v B.Pp B.ξp u ≤ B.side.toReal) :
    let k := B.radius η / growthRadius η B.d B.v B.Pp B.ξp u
    MemLp (spatialWeight B s z k) (ENNReal.ofReal p) B.P ∧
      eLpNorm (spatialWeight B s z k) (ENNReal.ofReal p) B.P ≤
        ENNReal.ofReal (C * (B.size η u / B.size η B.T)) := by
  dsimp only
  let R := B.radius η
  let r := growthRadius η B.d B.v B.Pp B.ξp u
  let A := B.size η B.T
  have hR : 0 < R := radius_pos B hT
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) (size_pos B u))
  have hA : 0 < A := size_pos B _
  have hn := (hstat (R • z) u hu hside).2
  have he : A⁻¹ * (C * B.size η u) = C * (B.size η u / A) := by ring
  rw [← he]
  refine lp_le_of_ae_le_mul (spatialWeight_measurable B s z (div_nonneg hR.le hr.le)).aemeasurable
    (inv_nonneg.mpr hA.le) ?_ hn
  filter_upwards [KPZ.stationaryScale_heightSlice_apply_ae B s, periodic_ae B (B.T * s)] with ω hw
    hp
  obtain ⟨J, hJ⟩ := KPZ.Foundations.Tools.bounded_of_periodic (side_pos B) B.side_lt (h := _) hp
  have hcent (x : Plane) := KPZ.StationaryProof.stationary_smooth_center
    (l := B.side) (fun y => (le_abs_self _).trans (hJ y)) one_pos x
  unfold spatialWeight
  refine iSup_le fun x => ?_
  refine le_trans ?_ (mul_le_mul_right (le_iSup _ (R • x)) _)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [hcent, hcent, sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
    show R * ‖x - z‖ / r = R / r * ‖x - z‖ by ring,
    hw x, hw z, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_div, abs_of_pos hA]
  exact le_of_eq (by ring)

end KPZ.LimitHeights
