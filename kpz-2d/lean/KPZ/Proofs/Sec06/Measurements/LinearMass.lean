module

public import KPZ.Defs.Measurements
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.Lattice

/-! The cell mass of the linear covariance in Step 2 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

private def heatConvolution (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (r : ℝ) (z : Plane × Plane) : ℝ :=
  rescale d η.autocorr z.1 * periodize l (heatKernel (2 * (1 + r))) (z.2 - z.1)

private def linearDensity (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (r : ℝ) (y : Plane) : ℝ :=
  ∫ z, heatConvolution η d l r (z,y)

private theorem measurable_convolution (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) :
    Measurable (fun p : ℝ × (Plane × Plane) => heatConvolution η d l p.1 p.2) := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  unfold heatConvolution
  apply ((resolvent_continuous_rescale_autocorr η d).measurable.comp measurable_snd.fst).mul
  unfold periodize
  exact Measurable.tsum fun β =>
    resolvent_measurable_heatKernel.comp
      ((measurable_const.mul (measurable_const.add measurable_fst)).prodMk
        ((measurable_snd.snd.sub measurable_snd.fst).sub_const (β : Plane)))

private theorem density_mass (η : Mollifier) {d : ℝ} (hd : 0 < d)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (linearDensity η d l r) (cell l) ∧
      (∫ y in cell l, linearDensity η d l r y) = 1 ∧ ∀ y, 0 ≤ linearDensity η d l r y := by
  let V := (volume : Measure Plane).restrict (cell l)
  let ρ := rescale d η.autocorr
  have hρn : ∀ x, 0 ≤ ρ x := resolvent_rescale_autocorr_nonneg η
  have hρm : Measurable ρ := (resolvent_continuous_rescale_autocorr η d).measurable
  have hρmass : (∫⁻ x, ENNReal.ofReal (ρ x)) = 1 := resolvent_lintegral_rescale_autocorr η hd
  have hρ : (∫ x, ρ x) = 1 := by
    calc
      _ = (∫⁻ x, ENNReal.ofReal (ρ x)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all volume hρn) hρm.aestronglyMeasurable
      _ = _ := by rw [hρmass, ENNReal.toReal_one]
  let K := heatConvolution η d l r
  let F := linearDensity η d l r
  change Integrable F V ∧ (∫ y, F y ∂V) = 1 ∧ ∀ y, 0 ≤ F y
  have hs : 0 < 2 * (1 + r) := by positivity
  have hm : Measurable K := (measurable_convolution η d l).comp
    (f := fun z : Plane × Plane => (r,z)) (measurable_const.prodMk measurable_id)
  have hn (p : Plane × Plane) : 0 ≤ K p :=
    mul_nonneg (hρn _) (tsum_nonneg fun _ => resolvent_heatKernel_nonneg hs.le _)
  have hmass (z : Plane) : (∫⁻ y, ENNReal.ofReal (K (z,y)) ∂V) = ENNReal.ofReal (ρ z) := by
    change (∫⁻ y, ENNReal.ofReal (ρ z * periodize l (heatKernel (2 * (1 + r))) (y-z)) ∂V) = _
    simp_rw [ENNReal.ofReal_mul (hρn z)]
    have hme : Measurable (fun y : Plane => ENNReal.ofReal
        (periodize l (heatKernel (2 * (1 + r))) (y-z))) := by
      let : Countable (lattice l) := KPZ.countable_lattice l
      apply Measurable.ennreal_ofReal
      exact Measurable.tsum fun β =>
        resolvent_measurable_heatKernel.comp (measurable_const.prodMk
          ((measurable_id.sub_const z).sub_const (β : Plane)))
    rw [lintegral_const_mul _ hme, KPZ.Contraction.periodicHeat_mass hl hlt hs z, mul_one]
  have hKi : Integrable K (volume.prod V) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn), lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    simp_rw [hmass]
    exact hρmass.trans_lt ENNReal.one_lt_top
  refine ⟨hKi.integral_prod_right, ?_, fun y => integral_nonneg fun z => hn (z,y)⟩
  change (∫ y, ∫ z, K (z,y) ∂volume ∂V) = 1
  rw [← integral_prod_symm _ hKi, integral_prod _ hKi]
  refine (integral_congr_ae ?_).trans hρ
  filter_upwards [hKi.prod_right_ae] with z hz
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hn (z,y))
    hz.aestronglyMeasurable, hmass, ENNReal.toReal_ofReal (hρn z)]

public theorem linear_covariance_cell_mass (η : Mollifier) {d : ℝ} (hd : 0 < d)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (linearSmoothedCovariance η d l t) (cell l) ∧
      (∫ y in cell l, linearSmoothedCovariance η d l t y) = t := by
  let V := (volume : Measure Plane).restrict (cell l)
  let R := (volume : Measure ℝ).restrict (Ioc 0 t)
  let F := linearDensity η d l
  have hFm : Measurable (Function.uncurry F) := by
    have hm : Measurable (fun p : (ℝ × Plane) × Plane => heatConvolution η d l p.1.1 (p.2, p.1.2)) :=
      (measurable_convolution η d l).comp
        (f := fun p : (ℝ × Plane) × Plane => (p.1.1, p.2, p.1.2))
        (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hF (r : ℝ) (hr : 0 ≤ r) := density_mass η hd hl hlt hr
  have hR : ∀ᵐ r ∂R, r ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hFi : Integrable (Function.uncurry F) (R.prod V) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨hR.mono (fun r hr => (hF r hr.1.le).1), (integrable_const (1 : ℝ)).congr ?_⟩
    filter_upwards [hR] with r hr
    change 1 = ∫ y, ‖F r y‖ ∂V
    exact (hF r hr.1.le).2.1.symm.trans (integral_congr_ae (ae_of_all _ fun y =>
      (Real.norm_of_nonneg ((hF r hr.1.le).2.2 y)).symm))
  have he (y : Plane) : linearSmoothedCovariance η d l t y = ∫ r, F r y ∂R := by
    exact intervalIntegral.integral_of_le ht
  rw [funext he]
  refine ⟨hFi.integral_prod_right, ?_⟩
  change (∫ y, ∫ r, Function.uncurry F (r,y) ∂R ∂V) = t
  rw [← integral_prod_symm _ hFi, integral_prod _ hFi]
  change (∫ r, ∫ y, F r y ∂V ∂R) = t
  rw [integral_congr_ae (hR.mono (fun r hr => (hF r hr.1.le).2.1))]
  simp [R, Real.volume_real_Ioc, max_eq_left ht]

end KPZ.MeasurementExpansion
