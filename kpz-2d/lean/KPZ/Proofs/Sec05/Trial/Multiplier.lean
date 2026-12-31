module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Measurability and boundedness of the reference multiplier

The profile in (5.6) is a compactly supported circle average.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace KPZ.Trial

private noncomputable def circlePoint (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

private theorem continuous_circlePoint : Continuous circlePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  have h : ‖circlePoint θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith only [h, norm_nonneg (circlePoint θ)]

private theorem circleIntegrand_continuous (η : Mollifier) :
    Continuous (fun p : Plane × ℝ => rescale (1 / 2) η.autocorr (p.1 - circlePoint p.2)) :=
  (resolvent_continuous_rescale_autocorr η _).comp
    (continuous_fst.sub (continuous_circlePoint.comp continuous_snd))

private theorem circleProfile_eq (η : Mollifier) (x : Plane) :
    circleProfile η x = (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), rescale (1 / 2) η.autocorr (x - circlePoint θ) := by
  unfold circleProfile
  rw [intervalIntegral.integral_of_le (by positivity)]
  rfl

public theorem continuous_circleProfile (η : Mollifier) : Continuous (circleProfile η) := by
  have hc : Continuous (fun x : Plane =>
      ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), rescale (1 / 2) η.autocorr
        (x - circlePoint θ)) :=
    continuous_parametric_integral_of_continuous (circleIntegrand_continuous η) isCompact_Icc
  have he (x : Plane) : circleProfile η x = (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), rescale (1 / 2) η.autocorr
        (x - circlePoint θ) := by
    rw [circleProfile_eq, integral_Icc_eq_integral_Ioc]
  rw [funext he]
  exact continuous_const.mul hc

public theorem circleProfile_vanishes (η : Mollifier) {x : Plane}
    (hx : 9 / 8 < ‖x‖) : circleProfile η x = 0 := by
  have h (θ : ℝ) : rescale (1 / 2) η.autocorr (x - circlePoint θ) = 0 := by
    have ht := norm_add_le (x - circlePoint θ) (circlePoint θ)
    rw [sub_add_cancel, norm_circlePoint] at ht
    exact resolvent_rescale_autocorr_vanishes η (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith)

  simp only [circleProfile_eq, h, integral_zero, mul_zero]

private theorem continuous_periodize_of_vanishes {l : ℝ≥0∞} (ha : l.toReal ≠ 0)
    {f : Plane → ℝ} (hf : Continuous f) {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Continuous (periodize l f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨B,hB⟩ := Foundations.Profile.periodize_eq_sum_on_ball ha (S := ‖x‖ + 1) hR
  apply (continuous_finsetSum B fun β _ =>
    hf.comp (continuous_id.sub (continuous_const (y := (β : Plane))))).continuousAt.congr
  filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
  have htri := norm_add_le (y - x) x
  rw [sub_add_cancel] at htri
  rw [mem_ball, dist_eq_norm] at hy
  exact (tsum_eq_sum (hB y (by linarith))).symm

public theorem continuous_multiplier (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hD : 0 < D) (hl : 0 < l) (hlt : l < ⊤) :
    Continuous (periodize l (referenceMultiplier η d v D)) := by
  unfold referenceMultiplier
  split_ifs
  · apply continuous_periodize_of_vanishes (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
      (R := 9 * D / 8)
    · exact continuous_const.mul (continuous_const.mul
        ((continuous_circleProfile η).comp (continuous_const_smul D⁻¹)))
    · intro x hx
      have hh : 9 / 8 < ‖D⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), ← div_eq_inv_mul,
          lt_div_iff₀ hD]
        linarith
      simp only [rescale, circleProfile_vanishes η hh, mul_zero]
  · exact moments_continuous_periodized_pairPotential η hd hl

public theorem bounded_multiplier (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hD : 0 < D) (hl : 0 < l) (hlt : l < ⊤) :
    ∃ B, ∀ x, |periodize l (referenceMultiplier η d v D) x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
    (continuous_multiplier (v := v) η hd hD hl hlt).continuousOn
  refine ⟨B, fun x => ?_⟩
  have hrep := WeightAux.periodize_add_lattice l (referenceMultiplier η d v D) x
    (WeightAux.torusRep_sub_mem l x)
  rw [show x + (torusRep l x - x) = torusRep l x by abel] at hrep
  rw [← hrep, ← Real.norm_eq_abs]
  exact hB _ (mem_closedBall_zero_iff.mpr (Foundations.Tools.norm_torusRep_le hl hlt x))

end KPZ.Trial
