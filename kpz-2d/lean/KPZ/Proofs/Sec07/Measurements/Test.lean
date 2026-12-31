module

import KPZ.Proofs.Common.CellTests
public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec07.Covariance.CellFourier
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Pullback.Heights
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Regularity and invariance of the first directional test in Step 1 of the proof of
Proposition 7.5. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Measurements

public theorem directional_test_data (η : Mollifier) (ψ : MatrixBump)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) :
    let h := periodize l (directionalTestNumerator η ψ d 0)
    ContDiff ℝ (⊤ : ℕ∞) h ∧ IsPeriodic l h ∧ cellMean l h = 0 := by
  intro h
  let f := directionalTestNumerator η ψ d 0
  have hf := Covariance.test_support η ψ hd.1 hd.2
  refine ⟨Foundations.Profile.contDiff_periodize (zero_lt_one.trans_le hl)
    (Covariance.test_regular η ψ hd.1).1 (R := 5 / 16) (fun x hx =>
      Function.notMem_support.mp fun hx' =>
        hx.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hf hx')),
    fun a ha x => WeightAux.periodize_add_lattice l f x ha, ?_⟩
  have he : (∫ x in cell l, h x) = ∫ x, f x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell l)
      (f := f) (fun _ hx => Function.notMem_support.mp fun hs =>
        hx (KPZ.cell_contains_test hl hlt hf hs))]
    exact setIntegral_congr_fun (Maps.measurableSet_cell l) fun _ hx =>
      KPZ.periodize_eq_on_cell hl hlt hf hx
  have hz : (∫ x, f x) = 0 := by
    have ht := Covariance.test_transform η ψ hd.1 (0 : Plane)
    rw [Covariance.angularTransform_eq] at ht
    simpa [f, Covariance.phase, integral_complex_ofReal] using ht
  rw [cellMean, he, hz, mul_zero]

public theorem normalized_test_properties {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Plane → ℝ} (hc : Continuous h) (hp : IsPeriodic l h) :
    Measurable (normalizedHeightTest l h) ∧
    (∃ M : ℝ, ∀ H : Height, IsPeriodic l H → |normalizedHeightTest l h H| ≤ M) ∧
    (∀ H : Height, IsPeriodic l H → ∀ c : ℝ,
      normalizedHeightTest l h (H + ContinuousMap.const Plane c) = normalizedHeightTest l h H) := by
  let w := periodize l (heatKernel 1)
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hw := (freeHeat_periodized_spatial ha one_pos).1.continuous
  let r : Plane → ℝ := fun x => h x / w x
  have hr : Continuous r := hc.div hw (fun x => (freeHeat_periodized_pos ha one_pos x).ne')
  have hrp : IsPeriodic l r := by
    intro a ha x
    simp only [r, w, hp a ha x, WeightAux.periodize_add_lattice l (heatKernel 1) x ha]
  obtain ⟨M, hM⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := ⟨r, hr⟩) hrp
  refine ⟨?_, ⟨M, ?_⟩, ?_⟩
  · let D (z : Height × Plane) : ℝ≥0∞ :=
      ENNReal.ofReal (heatKernel 1 (0 - z.2) * Real.exp (z.1 z.2 - smoothedHeight 1 z.1 0))
    have hF : Measurable (fun z : Height × Plane => smoothedHeight 1 z.1 0) :=
      Foundations.maximiserMeasurable.1.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_const)
    have hD : Measurable D := by
      unfold D heatKernel
      exact Measurable.ennreal_ofReal ((by fun_prop : Measurable (fun z : Height × Plane =>
        (2 * Real.pi * 1)⁻¹ * Real.exp (-‖(0 : Plane) - z.2‖ ^ 2 / (2 * 1)))).mul
          ((continuous_eval.measurable.sub hF).exp))
    have he (H : Height) : normalizedHeightTest l h H = ∫ x, (D (H,x)).toReal * r x := by
      change (∫ x, r x ∂volume.withDensity (D ∘ Prod.mk H)) = _
      exact integral_withDensity_eq_integral_toReal_smul (f := D ∘ Prod.mk H) (g := r) (hD.comp measurable_prodMk_left)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
    change Measurable (fun H => normalizedHeightTest l h H)
    simp only [he]
    exact ((hD.ennreal_toReal.mul (hr.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Plane))).measurable
  · intro H hH
    obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H) hH
    let : IsProbabilityMeasure (maximiser 1 H 0) :=
      Foundations.HeightHeat.maximiser_probability one_pos H.continuous.measurable
        (fun x => (le_abs_self _).trans (hB x)) 0
    change |∫ x, r x ∂maximiser 1 H 0| ≤ M
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hM x)).trans_eq (by simp [Measure.real])
  · intro H hH c
    let K := ContinuousMap.const Plane c
    have hHK : IsPeriodic l (H + K) := fun a ha x => congrArg (· + c) (hH a ha x)
    have hCK : center l (H + K) = center l H := by
      have he : H + K = H - ContinuousMap.const Plane (-c) := by ext x; simp [K]
      rw [he]
      have hm := Foundations.Pullback.mean_sub hl hlt H (ContinuousMap.const Plane (-c))
      rw [Foundations.Pullback.mean_const hl hlt] at hm
      ext x
      change H x - -c - cellMean l (⇑(H - ContinuousMap.const Plane (-c))) = H x - cellMean l H
      rw [show cellMean l (⇑(H - ContinuousMap.const Plane (-c))) = _ from hm]
      ring
    rw [NormalizedTest.test_center_quotient hl hlt hc hp hHK,
      NormalizedTest.test_center_quotient hl hlt hc hp hH, hCK]

end KPZ.Measurements
