module

public import SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure
import all SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure
public import SigmaModel.Proofs.Exp.FreeChart.Integral
import all SigmaModel.Proofs.Exp.FreeChart.Integral
public import SigmaModel.Proofs.Obs.Gaussian.TangentIntegral
import all SigmaModel.Proofs.Obs.Gaussian.TangentIntegral

/-! A lower bound from a box in the product sphere chart, L3159–L3170.
Uses the product chart and coordinate change of sigma-model,
SigmaModel/Proofs/Exp/FreeChart/Integral.lean and
SigmaModel/Proofs/Obs/Gaussian/TangentIntegral.lean. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.LocPin

open DriftTorus FreeChartIntegral GaussianCoordinates

/-- Integrate any nonnegative test over a box in a common tangent chart. -/
theorem chart_box_lower {I : Type} [Fintype I] {n : ℕ} (hn : 0 < n) (e : Sph n)
    (f : Config I n → ℝ) (hf : Measurable f) (hi : Integrable f (productUnif I n))
    (hf0 : ∀ q, 0 ≤ f q) (g : (TangentIndex I n → ℝ) → ℝ) (hg : Integrable g)
    (hg0 : ∀ z, 0 ≤ g z)
    (B : Set (TangentIndex I n → ℝ)) (hB : MeasurableSet B)
    (hbox : ∀ z ∈ B, ∀ i, ‖tangentFields (fun _ : I => e) z i‖ < 1)
    (hlower : ∀ z ∈ B, g z ≤ f (fun i =>
      chartSpin e (tangentFields (fun _ : I => e) z i : Amb n))) :
    chartMass I n * (∫ z in B, g z) ≤ ∫ q, f q ∂productUnif I n := by
  classical
  let T : I → Sph n := fun _ => e
  let H := univ.pi fun _ : I => {q : Sph n | 0 < inner ℝ (e : Amb n) (q : Amb n)}
  let m := (volume : Measure (Bg.SpinTangent e))
  let ω := ((volume : Measure (Amb n)).toSphere univ)⁻¹
  let d (z : Bg.SpinTangent e) := ω * ENNReal.ofReal (chartDensity e z)
  let E := fieldEquiv T
  let F (z : TangentFields T) : Config I n := fun i => chartSpin e (z i : Amb n)
  have hF := graph_measurePreserving T
  change MeasurePreserving F (Measure.pi fun _ : I => graphSiteMeasure e)
    ((productUnif I n).restrict H) at hF
  have hd : Measurable d := measurable_const.mul (measurable_chartDensity e).ennreal_ofReal
  have hsite : graphSiteMeasure e = m.withDensity d := one_site_density e
  have hm : IsFiniteMeasure (m.withDensity d) := hsite ▸ graphSiteMeasure_finite e
  have hpi : (Measure.pi fun _ : I => graphSiteMeasure e) =
      (volume : Measure (TangentFields T)).withDensity (fun z => ∏ i, d (z i)) := by
    simp_rw [hsite]
    rw [pi_density m d hd, ← volume_pi]
  have hE : MeasurePreserving E := fieldEquiv_volume T
  have hfun : Measurable (fun z : TangentFields T => ENNReal.ofReal (f (F z))) :=
    (hf.comp hF.measurable).ennreal_ofReal
  have hJ : Measurable (fun z : TangentFields T => ∏ i, d (z i)) :=
    Finset.measurable_prod _ (fun i _ => hd.comp (measurable_pi_apply i))
  have hmass (z : TangentFields T) (hz : ∀ i, ‖z i‖ < 1) :
      ENNReal.ofReal (chartMass I n) ≤ ∏ i, d (z i) := by
    have hw : ω ≠ ⊤ := ENNReal.inv_ne_top.mpr (sphere_measure_ne_zero hn)
    have hω : ENNReal.ofReal ω.toReal = ω := ENNReal.ofReal_toReal hw
    rw [show chartMass I n = ω.toReal ^ Fintype.card I from rfl,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, hω,
      ← Finset.card_univ (α := I), ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro i _
    have hs : Real.sqrt (1 - ‖z i‖ ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    have hp : 0 < Real.sqrt (1 - ‖z i‖ ^ 2) :=
      Real.sqrt_pos_of_pos (by nlinarith [norm_nonneg (z i), hz i])
    have h1 : 1 ≤ ENNReal.ofReal (chartDensity e (z i)) := by
      rw [chartDensity, ite_eq_left (hz i), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hp).mpr hs)
    exact le_mul_of_one_le_right' h1
  have htest : Integrable (fun z => chartMass I n * g z) (volume.restrict B) :=
    (hg.const_mul _).restrict
  have hm0 : 0 ≤ chartMass I n := (chartMass_pos I hn).le
  have hmain : ENNReal.ofReal (chartMass I n * ∫ z in B, g z) ≤
      ENNReal.ofReal (∫ q, f q ∂productUnif I n) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal htest
      (ae_of_all _ fun z => mul_nonneg hm0 (hg0 z)),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)]
    calc
      _ ≤ ∫⁻ z : TangentIndex I n → ℝ,
          ENNReal.ofReal (f (F (E z))) * ∏ i, d (E z i) := by
        refine (lintegral_mono_ae (g := fun z =>
          ENNReal.ofReal (f (F (E z))) * ∏ i, d (E z i)) ?_).trans
          (lintegral_mono' Measure.restrict_le_self le_rfl)
        filter_upwards [ae_restrict_mem hB] with z hz
        rw [ENNReal.ofReal_mul hm0, mul_comm]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hlower z hz))
          (hmass _ (hbox z hz))
      _ = ∫⁻ z : TangentFields T, ENNReal.ofReal (f (F z)) * ∏ i, d (z i) := by
        change (∫⁻ z, ((fun z : TangentFields T => ENNReal.ofReal (f (F z))) *
          (fun z : TangentFields T => ∏ i, d (z i))) (E z)) = _
        rw [← lintegral_map (hfun.mul hJ) hE.measurable, hE.map_eq]
        rfl
      _ = ∫⁻ q, ENNReal.ofReal (f q) ∂(productUnif I n).restrict H := by
        simp_rw [mul_comm (ENNReal.ofReal (f (F _)))]
        change (∫⁻ z, ((fun z : TangentFields T => ∏ i, d (z i)) *
          (fun z => ENNReal.ofReal (f (F z)))) z) = _
        rw [← lintegral_withDensity_eq_lintegral_mul _ hJ hfun, ← hpi,
          ← lintegral_map hf.ennreal_ofReal hF.measurable, hF.map_eq]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf0)).mp hmain

end SigmaModel.LocPin
