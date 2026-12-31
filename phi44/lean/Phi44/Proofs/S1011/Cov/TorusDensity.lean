module

public import Phi44.Proofs.S1011.Cov.BrillouinMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Transporting an integrable density from the Brillouin zone to the unit-period
momentum torus, with the normalization of paper line 3083. -/

namespace Phi44.Proofs

open Filter MeasureTheory UnitAddTorus Set
open scoped ENNReal

private theorem quotient_measurable : Measurable covariance_momentumQuotient :=
  Measurable.of_eval fun i => AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)

private noncomputable def centeredRepresentative (q : UnitAddTorus (Fin 4)) : Fin 4 → ℝ :=
  (2 * Real.pi) • (measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) q).val

private theorem centeredRepresentative_measurable : Measurable centeredRepresentative :=
  (measurable_const_smul _).comp
    (measurable_subtype_coe.comp (measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ))).measurable)

private theorem centeredRepresentative_ae :
    ∀ᵐ p ∂volume.restrict brillouinZone, centeredRepresentative (covariance_momentumQuotient p) = p := by
  let C := Set.univ.pi (fun _ : Fin 4 => Ioc (-Real.pi) Real.pi)
  have hc : C =ᵐ[volume] brillouinZone := by
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  have hm : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [← Measure.restrict_congr_set hc]
  filter_upwards [ae_restrict_mem hm] with p hp
  have hp0 (i : Fin 4) : p i ∈ Ioc (-Real.pi) Real.pi := (Set.mem_univ_pi.mp hp) i
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let x (i : Fin 4) := p i / (2 * Real.pi)
  have hx (i : Fin 4) : x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    have hl := (hp0 i).1
    have hu := (hp0 i).2
    exact ⟨(lt_div_iff₀ hπ).mpr (by linarith only [hl]), (div_le_iff₀ hπ).mpr (by linarith only [hu])⟩
  let e := measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ))
  have he : e.symm ⟨x, hx⟩ = covariance_momentumQuotient p := rfl
  change (2 * Real.pi) • (e (covariance_momentumQuotient p)).val = p
  rw [← he, e.apply_symm_apply]
  funext i
  change 2 * Real.pi * (p i / (2 * Real.pi)) = p i
  field_simp [hπ.ne']

/-- An integrable density on the Brillouin zone has a measurable integrable
representative on the torus, agreeing on almost every Brillouin momentum. -/
public theorem covariance_exists_torus_density {G : (Fin 4 → ℝ) → ℝ}
    (hG : IntegrableOn G brillouinZone) :
    ∃ H : UnitAddTorus (Fin 4) → ℝ, Measurable H ∧ Integrable H ∧
      (∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = G p) := by
  let G' := hG.aemeasurable.mk G
  let H := G' ∘ centeredRepresentative
  have hmeas : Measurable H := hG.aemeasurable.measurable_mk.comp centeredRepresentative_measurable
  have he : (H ∘ covariance_momentumQuotient) =ᵐ[volume.restrict brillouinZone] G := by
    filter_upwards [centeredRepresentative_ae, hG.aemeasurable.ae_eq_mk] with p hp he
    change G' (centeredRepresentative (covariance_momentumQuotient p)) = G p
    rw [hp, he]
  have hi := (integrable_map_measure hmeas.aestronglyMeasurable quotient_measurable.aemeasurable).mpr
    (hG.congr he.symm)
  rw [covariance_brillouin_quotient_map] at hi
  refine ⟨H, hmeas, ?_, he⟩
  exact (integrable_smul_measure
    (by positivity : ENNReal.ofReal ((2 * Real.pi) ^ 4) ≠ 0) ENNReal.ofReal_ne_top).mp hi

/-- Almost-everywhere properties on the torus pull back to precisely the
almost-everywhere properties in the Brillouin zone. -/
public theorem covariance_ae_quotient_iff {P : UnitAddTorus (Fin 4) → Prop}
    (hP : MeasurableSet {q | P q}) :
    (∀ᵐ q, P q) ↔ ∀ᵐ p ∂volume.restrict brillouinZone, P (covariance_momentumQuotient p) := by
  rw [← ae_map_iff quotient_measurable.aemeasurable hP, covariance_brillouin_quotient_map]
  exact ⟨fun h => h.filter_mono (Measure.ae_smul_measure_le _),
    fun h => (Measure.ae_ennreal_smul_measure_iff (by positivity : ENNReal.ofReal ((2 * Real.pi) ^ 4) ≠ 0)).mp h⟩

/-- Re-express a test of the critical spectral measure using the torus density
and the normalized Haar volume. -/
public theorem covariance_criticalSpectrum_integral
    {G : (Fin 4 → ℝ) → ℝ} (hG : IntegrableOn G brillouinZone)
    (hG₀ : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ G p)
    {H : UnitAddTorus (Fin 4) → ℝ} (hH : Measurable H)
    (he : ∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = G p)
    (F : C(UnitAddTorus (Fin 4), ℝ)) :
    ∫ p, F p ∂(covariance_criticalSpectrum G hG : Measure _) = ∫ p, F p * H p := by
  let a := (2 * Real.pi) ^ 4
  let c := (2 * Real.pi)⁻¹ ^ 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : a * c = 1 := by dsimp [a, c]; rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change (∫ p, F p ∂(((volume.restrict brillouinZone).withDensity
    fun p => ENNReal.ofReal (c * G p)).map covariance_momentumQuotient)) = _
  rw [integral_map quotient_measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (hG.const_mul c).aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : ∫ p in brillouinZone, (ENNReal.ofReal (c * G p)).toReal • F (covariance_momentumQuotient p) =
      c * ∫ p in brillouinZone, F (covariance_momentumQuotient p) * H (covariance_momentumQuotient p) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hG₀, he] with p hp hp'
    rw [ENNReal.toReal_ofReal (mul_nonneg hc hp), hp', smul_eq_mul]
    ring
  have hm : Measurable (fun p => F p * H p) := F.continuous.measurable.mul hH
  have hmap := integral_map (μ := volume.restrict brillouinZone) quotient_measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [heq, ← hmap, covariance_brillouin_quotient_map,
    integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul, ← mul_assoc, mul_comm c, hac, one_mul]

end Phi44.Proofs
