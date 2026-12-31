module

public import KPZ.Defs.SHF.FreeEnergy
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Step 5 of the proof of Lemma 6.2 of the SHF paper: Jensen at the barycentre

Source: `paper-shf/sections/06-fluctuations.tex:139-146`: "Let `ζ_1 = ζ(· ∩ B_1)/ζ(B_1)` ... and let
`x̄ = ∫ x' ζ_1(dx')` be its barycentre ... The function `Π(x') e^{|x'|²/2}` is the Laplace transform
of a positive measure, so ... is convex. By Jensen's inequality ... `log ∫ζ_1 Π ≥ log Π(x̄) - 1/2`.
By Jensen's inequality on the square `x̄ + □` and the convexity (e.convex) ...
`log Π(x̄) ≥ log K^1_{1/2,T}(x̄,x̄) - 1/12`."

Lean form (purely analytic). For a convex continuous `h` on `ℝ² × ℝ²` (in the application
`h(z,y) = G_{1/2,T}(z,y) + log p_{T-1/2}(y-z) + (|z|²+|y|²)/2`, convex by `Foundations.TwoEndedConvex`)
and a probability `μ` on the closed unit disk with barycentre `x̄`:
`∫ μ(dz) ∫ e^{h(z,y) - (|z|²+|y|²)/2} dy ≥ π e^{-3} e^{h(x̄,x̄)}` (`lintegral_barycentre_ge`).
Jensen is applied in `z` for each fixed `y` to the convex function `z ↦ e^{h(z,y)}` (instead of the
log-convexity of `Π`), and the square `x̄ + □` is replaced by the disk `x̄ + B̄_1` with the pairing
`u ↔ -u` (`lintegral_disk_exp_convex_ge`, as in `TheoremCProof.lintegral_exp_convex_ge`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

/-- **`∫_{B̄_1} e^F ≥ π e^{F(0)}`** for convex `F` on the plane. -/
theorem lintegral_disk_exp_convex_ge {F : Plane → ℝ} (hF : ConvexOn ℝ univ F) :
    volume (Metric.closedBall (0 : Plane) 1) * ENNReal.ofReal (Real.exp (F 0)) ≤
      ∫⁻ u in Metric.closedBall (0 : Plane) 1, ENNReal.ofReal (Real.exp (F u)) := by
  set S := Metric.closedBall (0 : Plane) 1
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hcont : Continuous F := continuousOn_univ.1 (hF.continuousOn isOpen_univ)
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (F z)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hcont).measurable
  have hneg : MeasurePreserving (fun z : Plane => -z) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Plane)).measurePreserving
  have hS : (fun z : Plane => -z) ⁻¹' S = S := by
    ext z
    simp [S, Metric.mem_closedBall]
  have hsym : ∫⁻ z in S, ENNReal.ofReal (Real.exp (F (-z))) =
      ∫⁻ z in S, ENNReal.ofReal (Real.exp (F z)) := by
    have := hneg.setLIntegral_comp_preimage hSm hm
    rwa [hS] at this
  have hpt : ∀ z : Plane, 2 * ENNReal.ofReal (Real.exp (F 0)) ≤
      ENNReal.ofReal (Real.exp (F z)) + ENNReal.ofReal (Real.exp (F (-z))) := by
    intro z
    have hc := hF.2 (mem_univ z) (mem_univ (-z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul] at hc
    have e1 := Real.exp_pos (F z / 2)
    have e2 := Real.exp_pos (F (-z) / 2)
    have hz : Real.exp (F z) = Real.exp (F z / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hz' : Real.exp (F (-z)) = Real.exp (F (-z) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h0 : Real.exp (F 0) ≤ Real.exp (F z / 2) * Real.exp (F (-z) / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (F 0)) =
        ENNReal.ofReal (2 * Real.exp (F 0)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hz, hz']
    nlinarith [sq_nonneg (Real.exp (F z / 2) - Real.exp (F (-z) / 2))]
  have h2 : 2 * (volume S * ENNReal.ofReal (Real.exp (F 0))) ≤
      2 * ∫⁻ z in S, ENNReal.ofReal (Real.exp (F z)) := by
    calc 2 * (volume S * ENNReal.ofReal (Real.exp (F 0)))
        = ∫⁻ _ in S, 2 * ENNReal.ofReal (Real.exp (F 0)) := by
          rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ z in S, (ENNReal.ofReal (Real.exp (F z)) +
            ENNReal.ofReal (Real.exp (F (-z)))) := lintegral_mono fun z => hpt z
      _ = 2 * ∫⁻ z in S, ENNReal.ofReal (Real.exp (F z)) := by
          rw [lintegral_add_left hm, hsym, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

/-- **Jensen's inequality** for a nonnegative convex continuous function and a probability
measure on the closed unit disk. -/
theorem jensen_disk {g : Plane → ℝ} (hg : ConvexOn ℝ univ g) (hgc : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z) {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.closedBall (0 : Plane) 1)ᶜ = 0) :
    ENNReal.ofReal (g (∫ z, z ∂μ)) ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
  have hae : ∀ᵐ z ∂μ, z ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [ae_iff]
    exact hμ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    hgc.continuousOn
  have hid : Integrable (fun z : Plane => z) μ := by
    refine Integrable.of_bound (C := 1) aestronglyMeasurable_id ?_
    filter_upwards [hae] with z hz
    simpa using hz
  have hgi : Integrable g μ := by
    refine Integrable.of_bound (C := C) hgc.aestronglyMeasurable ?_
    filter_upwards [hae] with z hz
    exact hC z hz
  have hJ := hg.map_integral_le hgc.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hid hgi
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)]
  exact ENNReal.ofReal_le_ofReal hJ

/-- **The bound at the barycentre**: for convex continuous `h` and a probability `μ` on the unit
disk with barycentre `x̄`, `∫ μ(dz) ∫ e^{h(z,y) - (|z|²+|y|²)/2} dy ≥ π e^{-3} e^{h(x̄,x̄)}`. -/
theorem lintegral_barycentre_ge {h : Plane × Plane → ℝ} (hh : ConvexOn ℝ univ h)
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.closedBall (0 : Plane) 1)ᶜ = 0) :
    ENNReal.ofReal (Real.pi * Real.exp (-3) * Real.exp (h ((∫ z, z ∂μ), (∫ z, z ∂μ)))) ≤
      ∫⁻ z, (∫⁻ y, ENNReal.ofReal (Real.exp (h (z, y) - (‖z‖ ^ 2 + ‖y‖ ^ 2) / 2))) ∂μ := by
  set c := ∫ z, z ∂μ with hc
  have hcont : Continuous h := continuousOn_univ.1 (hh.continuousOn isOpen_univ)
  have hae : ∀ᵐ z ∂μ, z ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [ae_iff]
    exact hμ
  have hc1 : ‖c‖ ≤ 1 := by
    have hid : Integrable (fun z : Plane => z) μ := by
      refine Integrable.of_bound (C := 1) aestronglyMeasurable_id ?_
      filter_upwards [hae] with z hz
      simpa using hz
    have := (convex_closedBall (0 : Plane) 1).integral_mem Metric.isClosed_closedBall hae hid
    simpa using this
  -- convexity in `z` for fixed `y`
  have hconvz : ∀ y : Plane, ConvexOn ℝ univ fun z => Real.exp (h (z, y)) := by
    intro y
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
    have h1 := hh.2 (mem_univ (z₁, y)) (mem_univ (z₂, y)) ha hb hab
    have hpt : a • (z₁, y) + b • (z₂, y) = (a • z₁ + b • z₂, y) := by
      rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul]
    rw [hpt] at h1
    calc Real.exp (h (a • z₁ + b • z₂, y)) ≤ Real.exp (a • h (z₁, y) + b • h (z₂, y)) :=
          Real.exp_le_exp.2 h1
      _ ≤ a • Real.exp (h (z₁, y)) + b • Real.exp (h (z₂, y)) :=
          convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hm2 : Measurable fun p : Plane × Plane =>
      ENNReal.ofReal (Real.exp (h (p.1, p.2) - (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ?_).measurable
    exact (hcont.comp (continuous_fst.prodMk continuous_snd)).sub (by fun_prop)
  -- step 1: drop `e^{-|z|²/2} ≥ e^{-1/2}` on the disk
  have step1 : ∫⁻ z, (∫⁻ y, ENNReal.ofReal (Real.exp (-1 / 2)) *
      ENNReal.ofReal (Real.exp (h (z, y)) * Real.exp (-‖y‖ ^ 2 / 2))) ∂μ ≤
      ∫⁻ z, (∫⁻ y, ENNReal.ofReal (Real.exp (h (z, y) - (‖z‖ ^ 2 + ‖y‖ ^ 2) / 2))) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with z hz
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have : ‖z‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 hz
      nlinarith [norm_nonneg z]
    linarith
  -- step 2: Tonelli and Jensen in `z`
  have hm3 : Measurable fun p : Plane × Plane => ENNReal.ofReal (Real.exp (-1 / 2)) *
      ENNReal.ofReal (Real.exp (h (p.1, p.2)) * Real.exp (-‖p.2‖ ^ 2 / 2)) := by
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)
    exact ((Real.continuous_exp.comp (hcont.comp (continuous_fst.prodMk continuous_snd))).mul
      (by fun_prop)).measurable
  have step2 : ∫⁻ y, ENNReal.ofReal (Real.exp (-1 / 2)) *
      ENNReal.ofReal (Real.exp (h (c, y)) * Real.exp (-‖y‖ ^ 2 / 2)) ≤
      ∫⁻ z, (∫⁻ y, ENNReal.ofReal (Real.exp (-1 / 2)) *
        ENNReal.ofReal (Real.exp (h (z, y)) * Real.exp (-‖y‖ ^ 2 / 2))) ∂μ := by
    rw [lintegral_lintegral_swap hm3.aemeasurable]
    refine lintegral_mono fun y => ?_
    have hJ := jensen_disk (hconvz y)
      (Real.continuous_exp.comp (hcont.comp (continuous_id.prodMk continuous_const)))
      (fun z => (Real.exp_pos _).le) hμ
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      gcongr
  -- step 3: the pairing on the disk around `c`
  have step3 : ENNReal.ofReal (Real.pi * Real.exp (-3) * Real.exp (h (c, c))) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-1 / 2)) *
        ENNReal.ofReal (Real.exp (h (c, y)) * Real.exp (-‖y‖ ^ 2 / 2)) := by
    have hF : ConvexOn ℝ univ fun u : Plane => h (c, c + u) := by
      refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab => ?_⟩
      have h1 := hh.2 (mem_univ (c, c + u₁)) (mem_univ (c, c + u₂)) ha hb hab
      have hpt : a • (c, c + u₁) + b • (c, c + u₂) = (c, c + (a • u₁ + b • u₂)) := by
        rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul, smul_add,
          smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [hpt] at h1
      exact h1
    have hpair := lintegral_disk_exp_convex_ge hF
    simp only [add_zero] at hpair
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul] at hpair
    -- translate the disk to `c + B̄_1`
    have htr : ∫⁻ u in Metric.closedBall (0 : Plane) 1, ENNReal.ofReal (Real.exp (h (c, c + u))) *
        ENNReal.ofReal (Real.exp (-5 / 2)) ≤
        ∫⁻ y, ENNReal.ofReal (Real.exp (-1 / 2)) *
          ENNReal.ofReal (Real.exp (h (c, y)) * Real.exp (-‖y‖ ^ 2 / 2)) := by
      have hmp : MeasurePreserving (fun u : Plane => c + u) volume volume :=
        measurePreserving_add_left volume c
      have hmeas : Measurable fun y : Plane => ENNReal.ofReal (Real.exp (-1 / 2)) *
          ENNReal.ofReal (Real.exp (h (c, y)) * Real.exp (-‖y‖ ^ 2 / 2)) :=
        hm3.comp (f := fun y : Plane => (c, y)) (measurable_const.prodMk measurable_id)
      rw [← hmp.lintegral_comp hmeas]
      refine (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun u hu => ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      have hcu : ‖c + u‖ ^ 2 ≤ 4 := by
        have := norm_add_le c u
        nlinarith [norm_nonneg (c + u), norm_nonneg c, norm_nonneg u]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show Real.exp (-1 / 2) * (Real.exp (h (c, c + u)) * Real.exp (-‖c + u‖ ^ 2 / 2)) =
        Real.exp (h (c, c + u)) * Real.exp (-1 / 2 + -‖c + u‖ ^ 2 / 2) by
          rw [Real.exp_add]; ring]
      gcongr
      linarith
    refine le_trans ?_ htr
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (Real.pi * Real.exp (-3) * Real.exp (h (c, c)))
        = ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.exp (h (c, c))) *
            ENNReal.ofReal (Real.exp (-1 / 2 + -5 / 2)) := by
          rw [← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (-1 / 2 + -5 / 2 : ℝ) = -3 by norm_num]
          ring
      _ ≤ (∫⁻ u in Metric.closedBall (0 : Plane) 1, ENNReal.ofReal (Real.exp (h (c, c + u)))) *
            ENNReal.ofReal (Real.exp (-5 / 2)) := by
          exact mul_le_mul' hpair (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by norm_num)))
  have hc' : c = ∫ z, z ∂μ := hc
  calc ENNReal.ofReal (Real.pi * Real.exp (-3) * Real.exp (h (c, c))) ≤ _ := step3
    _ ≤ _ := step2
    _ ≤ _ := step1

end KPZ.SHF.DiskMassProof
