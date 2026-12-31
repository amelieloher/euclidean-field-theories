module

public import KPZ.Defs.Plane
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Common.GaussianKernels

/-! # Gaussian estimates for the one-unit displacement and smoothing -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations.HeightHeat

/-- Dominate the unit heat kernel outside a disk by the heat kernel at time two. -/
public theorem heat_one_le_two {R : ℝ} (hR : 0 ≤ R) {z : Plane} (hz : R ≤ ‖z‖) :
    heatKernel 1 z ≤ (2 * Real.exp (-(R ^ 2) / 4)) * heatKernel 2 z := by
  have he : Real.exp (-‖z‖ ^ 2 / (2 * 1)) ≤
      Real.exp (-(R ^ 2) / 4) * Real.exp (-‖z‖ ^ 2 / (2 * 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [pow_le_pow_left₀ hR hz 2]
  unfold heatKernel
  calc
    _ ≤ (2 * Real.pi * 1)⁻¹ *
        (Real.exp (-(R ^ 2) / 4) * Real.exp (-‖z‖ ^ 2 / (2 * 2))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero]

private noncomputable def heatMeasure (t : ℝ) (x : Plane) : Measure Plane :=
  volume.withDensity fun z => ENNReal.ofReal (heatKernel t (x - z))

private theorem heatMeasure_probability {t : ℝ} (ht : 0 < t) (x : Plane) :
    IsProbabilityMeasure (heatMeasure t x) :=
  ⟨by rw [heatMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    KPZ.lintegral_heatKernel_sub_left ht]⟩

private theorem heatMeasure_tail (x : Plane) {R : ℝ} (hR : 0 ≤ R) :
    heatMeasure 1 x (Metric.ball x R)ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / 4)) := by
  let c := ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / 4))
  rw [heatMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet.compl]
  calc
    _ ≤ ∫⁻ z in (Metric.ball x R)ᶜ, c * ENNReal.ofReal (heatKernel 2 (x - z)) := by
      refine setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl ?_
      intro z hz
      have hz' : R ≤ ‖x - z‖ := by
        simpa only [Metric.mem_ball, mem_compl_iff, not_lt, dist_comm z x, dist_eq_norm] using hz
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (heat_one_le_two hR hz')
    _ ≤ ∫⁻ z, c * ENNReal.ofReal (heatKernel 2 (x - z)) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = c := by
      have hm : Measurable fun z => ENNReal.ofReal (heatKernel 2 (x - z)) := by
        unfold heatKernel
        fun_prop
      rw [lintegral_const_mul c hm, KPZ.lintegral_heatKernel_sub_left two_pos, mul_one]

private theorem heatMeasure_ball (x : Plane) {R : ℝ} (hR : 0 ≤ R)
    (htail : 2 * Real.exp (-(R ^ 2) / 4) ≤ 1 / 2) :
    ENNReal.ofReal (1 / 2) ≤ heatMeasure 1 x (Metric.ball x R) := by
  have : IsProbabilityMeasure (heatMeasure 1 x) := heatMeasure_probability one_pos x
  have hc := (heatMeasure_tail x hR).trans (ENNReal.ofReal_le_ofReal htail)
  have he : heatMeasure 1 x (Metric.ball x R) + heatMeasure 1 x (Metric.ball x R)ᶜ = 1 := by
    rw [measure_add_measure_compl Metric.isOpen_ball.measurableSet, measure_univ]
  have h := calc
    ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    _ ≤ heatMeasure 1 x (Metric.ball x R) + ENNReal.ofReal (1 / 2) := he ▸ by gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

/-- On a region of small oscillation the log convolution is close to the central
value. The final hypothesis bounds the tail after comparison to the central value. -/
public theorem unit_heat_log_error {f : Plane → ℝ} (hf : Measurable f) (x : Plane)
    {R e B : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e)
    (hloc : ∀ z ∈ Metric.ball x R, |f z - f x| ≤ e)
    (hglobal : ∀ z, f z - f x ≤ B)
    (hball : 2 * Real.exp (-(R ^ 2) / 4) ≤ 1 / 2)
    (htail : 2 * Real.exp (B - R ^ 2 / 4) ≤ 1) :
    |Real.log (∫⁻ z,
      ENNReal.ofReal (heatKernel 1 (x - z)) * ENNReal.ofReal (Real.exp (f z))).toReal -
      f x| ≤ e + Real.log 2 := by
  let μ := heatMeasure 1 x
  have : IsProbabilityMeasure μ := heatMeasure_probability one_pos x
  let A := Metric.ball x R
  let g (z : Plane) := ENNReal.ofReal (Real.exp (f z - f x))
  let M := ∫⁻ z, g z ∂μ
  have hg : Measurable g := (hf.sub_const _).exp.ennreal_ofReal
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hl : ENNReal.ofReal (Real.exp (-e) / 2) ≤ M := by
    calc
      _ = ENNReal.ofReal (Real.exp (-e)) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (Real.exp (-e)) * μ A := by
        gcongr
        exact heatMeasure_ball x hR hball
      _ = ∫⁻ z in A, ENNReal.ofReal (Real.exp (-e)) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in A, g z ∂μ := setLIntegral_mono' hA fun z hz =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hloc z hz)).1)
      _ ≤ M := lintegral_mono' Measure.restrict_le_self le_rfl
  have hu₁ : ∫⁻ z in A, g z ∂μ ≤ ENNReal.ofReal (Real.exp e) := by
    calc
      _ ≤ ∫⁻ z in A, ENNReal.ofReal (Real.exp e) ∂μ := setLIntegral_mono' hA fun z hz =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hloc z hz)).2)
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp e) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hu₂ : ∫⁻ z in Aᶜ, g z ∂μ ≤ 1 := by
    calc
      _ ≤ ∫⁻ z in Aᶜ, ENNReal.ofReal (Real.exp B) ∂μ := setLIntegral_mono' hA.compl fun z _ =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hglobal z))
      _ = ENNReal.ofReal (Real.exp B) * μ Aᶜ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / 4)) := by
        gcongr
        exact heatMeasure_tail x hR
      _ = ENNReal.ofReal (2 * Real.exp (B - R ^ 2 / 4)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_eq_add_neg, Real.exp_add, neg_div]
        congr 1
        ring
      _ ≤ 1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htail
  have hu : M ≤ ENNReal.ofReal (2 * Real.exp e) := by
    change (∫⁻ z, g z ∂μ) ≤ _
    rw [← lintegral_add_compl g hA]
    refine (add_le_add hu₁ hu₂).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_exp he])
  have hMtop : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hMpos : 0 < M.toReal :=
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le hl).ne' hMtop
  have hlogl : -e - Real.log 2 ≤ Real.log M.toReal := by
    rw [← Real.log_exp (-e), ← Real.log_div (Real.exp_pos _).ne' two_ne_zero]
    apply Real.log_le_log (by positivity)
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-e) / 2)] using
      ENNReal.toReal_mono hMtop hl
  have hlogu : Real.log M.toReal ≤ e + Real.log 2 := by
    rw [add_comm, ← Real.log_exp e, ← Real.log_mul two_ne_zero (Real.exp_pos _).ne']
    apply Real.log_le_log hMpos
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp e)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  have hnorm :
      (∫⁻ z, ENNReal.ofReal (heatKernel 1 (x - z)) * ENNReal.ofReal (Real.exp (f z))) =
        ENNReal.ofReal (Real.exp (f x)) * M := by
    have hk : Measurable fun z => ENNReal.ofReal (heatKernel 1 (x - z)) := by
      unfold heatKernel
      fun_prop
    rw [← lintegral_const_mul _ hg]
    change _ = ∫⁻ z, ENNReal.ofReal (Real.exp (f x)) * g z
      ∂volume.withDensity (fun z => ENNReal.ofReal (heatKernel 1 (x - z)))
    have hm : Measurable (fun z => ENNReal.ofReal (Real.exp (f x)) * g z) :=
      measurable_const.mul hg
    rw [lintegral_withDensity_eq_lintegral_mul _ hk hm]
    apply lintegral_congr
    intro z
    congr 1
    change ENNReal.ofReal (Real.exp (f z)) =
      ENNReal.ofReal (Real.exp (f x)) * ENNReal.ofReal (Real.exp (f z - f x))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show f x + (f z - f x) = f z by abel]
  rw [hnorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' hMpos.ne', Real.log_exp, add_sub_cancel_left]
  exact abs_le.mpr ⟨by linarith, hlogu⟩

end KPZ.DerivativeProof
