module

public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec08.RemovalRatio.Periodized
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The cell representation of the test in Corollary 7.2. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.NormalizedTest

open Foundations.HeightHeat Removal Contraction

private abbrev k := heatKernel 1

private theorem kneg (x : Plane) : k (-x) = k x := by simp only [k, heatKernel, norm_neg]

theorem cell_heat_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {g : Plane → ℝ} (hm : Measurable g) (hg : IsPeriodic l g)
    {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    (∫ x, heatKernel 1 x * g x) = ∫ x in cell l, periodize l (heatKernel 1) x * g x := by
  let w := periodize l k
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hw := (freeHeat_periodized_spatial ha one_pos).1.continuous.measurable
  have hw₀ (x : Plane) := (freeHeat_periodized_pos ha one_pos x).le
  have hk₀ (x : Plane) := (kernel_pos one_pos x).le
  have hki : Integrable k := by
    have he (x : Plane) : heatKernel 1 (0 - x) = k x := by rw [zero_sub]; exact kneg x
    simpa only [he] using kernel_integrable one_pos (0 : Plane)
  have hwi : IntegrableOn w (cell l) := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hn (x : Plane) : ‖w x‖ₑ = ENNReal.ofReal (w x) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hw₀ x)]
    simp_rw [hn]
    simpa only [sub_zero] using
      (show (∫⁻ y in cell l, ENNReal.ofReal (w (y-0))) < ⊤ by
        rw [periodicHeat_mass hl hlt one_pos]; exact ENNReal.one_lt_top)
  have hi {f : Plane → ℝ} {μ : Measure Plane} (hf : Integrable f μ)
      (hf₀ : ∀ x, 0 ≤ f x) : Integrable (fun x => f x * g x) μ := by
    refine (hf.mul_const B).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀ x)]
    exact mul_le_mul_of_nonneg_left (hb x) (hf₀ x)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi hki hk₀),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi hwi hw₀)]
  have he (f : Plane → ℝ≥0∞) (hf : Measurable f)
      (hp : ∀ (x : Plane) (β : lattice l), f (x + β) = f x) :
      (∫⁻ x, ENNReal.ofReal (k x) * f x) = ∫⁻ x in cell l, ENNReal.ofReal (w x) * f x := by
    rw [← ratio_lintegral_periodized_mul hl (show Measurable k from by unfold k heatKernel; fun_prop).ennreal_ofReal hf hp]
    congr 1
    funext x
    rw [moments_periodizeENN_ofReal l hk₀ (freeHeat_summable ha one_pos x)]
    rfl
  change (ENNReal.toReal (∫⁻ x, ENNReal.ofReal (k x * g x)) -
    ENNReal.toReal (∫⁻ x, ENNReal.ofReal (-(k x * g x)))) =
    ENNReal.toReal (∫⁻ x in cell l, ENNReal.ofReal (w x * g x)) -
    ENNReal.toReal (∫⁻ x in cell l, ENNReal.ofReal (-(w x * g x)))
  have hkf (x : Plane) (a : ℝ) : ENNReal.ofReal (k x*a) = _ := ENNReal.ofReal_mul (hk₀ x)
  have hwf (x : Plane) (a : ℝ) : ENNReal.ofReal (w x*a) = _ := ENNReal.ofReal_mul (hw₀ x)
  simp_rw [← mul_neg, hkf, hwf]
  rw [he _ hm.ennreal_ofReal (fun x β => congrArg ENNReal.ofReal (hg β β.property x)),
    he (fun x => ENNReal.ofReal (-g x)) (show Measurable (fun x => -g x) from hm.neg).ennreal_ofReal (fun x β => congrArg (fun y => ENNReal.ofReal (-y)) (hg β β.property x))]

theorem kernel_cell_mass {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    (∫ x in cell l, periodize l (heatKernel 1) x) = 1 := by
  have he := cell_heat_integral hl hlt (g := fun _ => 1) measurable_const
    (fun _ _ _ => rfl) (B := 1) (fun _ => by rw [abs_one])
  simp only [mul_one] at he
  rw [← he]
  have h := kernel_mass one_pos (0 : Plane)
  change (∫ y, heatKernel 1 (0-y)) = 1 at h
  simpa only [zero_sub, kneg] using h

/-- Cancel the periodic kernel in the numerator and cancel the centering
constant in the quotient. -/
theorem test_center_quotient {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Plane → ℝ} (hc : Continuous h) (hh : IsPeriodic l h)
    {H : Height} (hH : IsPeriodic l H) :
    normalizedHeightTest l h H =
      (∫ x in cell l, h x * Real.exp (center l H x)) /
        (∫ x in cell l, periodize l (heatKernel 1) x * Real.exp (center l H x)) := by
  let w := periodize l (heatKernel 1)
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hw := (freeHeat_periodized_spatial ha one_pos).1.continuous
  have hw₀ (x : Plane) := (freeHeat_periodized_pos ha one_pos x).ne'
  have hwp : IsPeriodic l w := fun a ha x => WeightAux.periodize_add_lattice l _ x ha
  have bound {g : Plane → ℝ} (hg : Continuous g) (hp : IsPeriodic l g) :
      ∃ B, ∀ x, |g x| ≤ B := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := ⟨g, hg⟩) hp
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H) hH
  let e := fun x => Real.exp (H x)
  have he : Continuous e := Real.continuous_exp.comp H.continuous
  have hep : IsPeriodic l e := fun a ha x => congrArg Real.exp (hH a ha x)
  have hD := average_pos one_pos H.continuous.measurable (fun x => (le_abs_self _).trans (hB x)) 0
  let g := fun x => h x / w x * e x
  have hg : Continuous g := (hc.div hw hw₀).mul he
  have hgp : IsPeriodic l g := by
    intro a ha x
    dsimp only [g]
    rw [hh a ha x, hwp a ha x, hep a ha x]
  obtain ⟨G, hG⟩ := bound hg hgp
  obtain ⟨U, hU⟩ := bound he hep
  rw [normalizedHeightTest, maximiser_integral_eq one_pos H.continuous.measurable 0 hD]
  simp only [heatAverage, zero_sub, kneg]
  change (∫ x, heatKernel 1 x * g x) / (∫ x, heatKernel 1 x * e x) = _
  rw [cell_heat_integral hl hlt hg.measurable hgp hG,
    cell_heat_integral hl hlt he.measurable hep hU]
  have hnum : (∫ x in cell l, w x * g x) = ∫ x in cell l, h x * e x := by
    congr 1
    funext x
    dsimp only [g]
    have hn : w x ≠ 0 := hw₀ x
    field_simp
  rw [hnum]
  have hcenter (x : Plane) : Real.exp (center l H x) = e x * Real.exp (-cellMean l H) := by
    change Real.exp (H x - cellMean l H) = _
    rw [sub_eq_add_neg, Real.exp_add]
  simp_rw [hcenter, ← mul_assoc, integral_mul_const]
  exact (mul_div_mul_right _ _ (Real.exp_pos _).ne').symm

end KPZ.NormalizedTest
