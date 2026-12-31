module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import KPZ.Proofs.Foundations.Entropy.Variational
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Entropy estimates and lifting a scalar law

For the pushforward in the proof of Lemma 9.6, lift the new law of the height using
its Radon–Nikodym derivative. The entropy estimate in that proof
also gives integrability under the new law.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace KPZ.PrescribedEnds

/-- A tilt of the law of a measurable function lifts with the same relative entropy. -/
public theorem liftLaw {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → S} (hF : Measurable F)
    {Q : Measure S} [IsProbabilityMeasure Q] (hQ : Q ≪ P.map F) :
    ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧ P'.map F = Q ∧
      klDiv P' P = klDiv Q (P.map F) := by
  let g := Q.rnDeriv (P.map F)
  let P' := P.withDensity (g ∘ F)
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hmap : P'.map F = Q := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hQ]
    ext s hs
    rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
      setLIntegral_map hs hg hF]
    rfl
  have hprob : IsProbabilityMeasure P' :=
    ⟨calc
      P' Set.univ = P'.map F Set.univ := (Measure.map_apply hF MeasurableSet.univ).symm
      _ = 1 := hmap ▸ measure_univ⟩
  refine ⟨P', hprob, hmap, ?_⟩
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _),
    klDiv_eq_lintegral_klFun_of_ac hQ]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (klFun (g (F ω)).toReal) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_withDensity P (hg.comp hF)] with ω hω
      rw [hω]
      rfl
    _ = _ := (lintegral_map ((measurable_klFun.comp ENNReal.measurable_toReal).ennreal_ofReal.comp hg)
      hF).symm

/-- An exponential moment of the absolute value yields an absolute first moment under a finite
entropy tilt and an upper bound on that first moment. -/
public theorem integral_abs_le_of_lintegral_exp {Ω : Type} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv Q P ≠ ⊤) {X : Ω → ℝ} (hX : Measurable X) {r C : ℝ} (hr : 0 < r)
    (hM : (∫⁻ ω, ENNReal.ofReal (Real.exp (r * |X ω|)) ∂P) ≤ ENNReal.ofReal C) :
    Integrable X Q ∧ r * (∫ ω, |X ω| ∂Q) ≤ (klDiv Q P).toReal + Real.log C := by
  let Y := fun ω => r * |X ω|
  have hY : Measurable Y := (continuous_abs.measurable.comp hX).const_mul _
  have hY₀ (ω : Ω) : 0 ≤ Y ω := mul_nonneg hr.le (abs_nonneg _)
  have he : Measurable fun ω => Real.exp (Y ω) := hY.exp
  have heint : Integrable (fun ω => Real.exp (Y ω)) P := by
    refine ⟨he.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos (Y ω)).le)]
    exact hM.trans_lt ENNReal.ofReal_lt_top
  have hb := (KPZ.entropyInequality Ω P Q hkl).1 Y hY heint
  have hmax : (fun ω => max (Y ω) 0) = Y := funext fun ω => max_eq_left (hY₀ ω)
  rw [hmax] at hb
  have hYint := hb.1
  have hXint : Integrable X Q := by
    have h := hYint.const_mul r⁻¹
    refine Integrable.mono' h hX.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    change |X ω| ≤ r⁻¹ * (r * |X ω|)
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hE : (∫ ω, Real.exp (Y ω) ∂P) ≤ C := by
    have hpos := integral_exp_pos heint
    have hC : 0 < C := ENNReal.ofReal_pos.1 <| lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos)
      (by rwa [ofReal_integral_eq_lintegral_ofReal heint
        (ae_of_all _ fun ω => (Real.exp_pos (Y ω)).le)])
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).1 (by rwa [ofReal_integral_eq_lintegral_ofReal heint
      (ae_of_all _ fun ω => (Real.exp_pos (Y ω)).le)])
  have h := (hb.2.2 hYint).trans (add_le_add le_rfl
    (Real.log_le_log (integral_exp_pos heint) hE))
  rw [show (∫ ω, Y ω ∂Q) = r * ∫ ω, |X ω| ∂Q from integral_const_mul _ _] at h
  exact ⟨hXint, h⟩

end KPZ.PrescribedEnds
