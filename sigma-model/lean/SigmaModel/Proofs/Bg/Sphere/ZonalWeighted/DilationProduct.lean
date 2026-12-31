module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationMeasure
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product transport of the zonal laws (L3275–L3280)
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n : ℕ} {ι : Type*} [Fintype ι]

def zonalProductLaw (q : Config ι n) (ε : ℝ) : Measure (Config ι n) :=
  Measure.pi fun x => zonalLaw (q x) ε

theorem zonalProductLaw_probability (q : Config ι n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : IsProbabilityMeasure (zonalProductLaw q ε) := by
  have : ∀ x, IsProbabilityMeasure (zonalLaw (q x) ε) :=
    fun x => zonalLaw_probability (q x) hε hε'
  unfold zonalProductLaw
  infer_instance

theorem zonalProductLaw_ae_cap (q : Config ι n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∀ᵐ v ∂zonalProductLaw q ε, ∀ x, v x ∈ graphCap (q x) ε := by
  have : ∀ x, IsProbabilityMeasure (zonalLaw (q x) ε) :=
    fun x => zonalLaw_probability (q x) hε hε'
  rw [ae_all_iff]
  intro x
  exact Measure.tendsto_eval_ae_ae.eventually (zonalLaw_ae_cap (q x) hε)

theorem zonalProductLaw_withDensity (q : Config ι n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    zonalProductLaw q ε = (productUnif ι n).withDensity
      (fun v => ENNReal.ofReal (∏ x, zonalDensity ε (q x) (v x))) := by
  have : ∀ x, IsProbabilityMeasure (zonalLaw (q x) ε) :=
    fun x => zonalLaw_probability (q x) hε hε'
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [zonalLaw, withDensity_apply _ (hs _)]
  let d (i : ι) := zonalDensity ε (q i)
  have hcont : Continuous (fun v : Config ι n => ∏ i, d i (v i)) :=
    continuous_finsetProd _ fun i _ => (continuous_zonalDensity (q i) ε).comp
      (continuous_apply i)
  have hi : Integrable (fun v : Config ι n => ∏ i, d i (v i))
      ((productUnif ι n).restrict (univ.pi s)) :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  have hdn (i : ι) (v : Sph n) : 0 ≤ d i v := nonneg_zonalDensity (q i) hε hε' v
  have hn : ∀ v : Config ι n, 0 ≤ ∏ i, d i (v i) :=
    fun v => Finset.prod_nonneg fun i _ => hdn i (v i)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)]
  change ENNReal.ofReal (∫ v in univ.pi s, ∏ i, d i (v i) ∂productUnif ι n) = _
  rw [productUnif, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod d,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hdn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal
    ((continuous_zonalDensity (q i) ε).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).restrict (.of_forall (hdn i))]

theorem zonalAverage_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Config ι n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (F : Config ι n → E) :
    zonalAverage ε F q = ∫ v, F v ∂zonalProductLaw q ε := by
  have hk : Continuous (fun v : Config ι n => ∏ x, zonalDensity ε (q x) (v x)) :=
    continuous_finsetProd _ fun x _ => (continuous_zonalDensity (q x) ε).comp (continuous_apply x)
  rw [zonalProductLaw_withDensity q hε hε',
    integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal (by simp)]
  have hval (v : Config ι n) :
      (ENNReal.ofReal (∏ x, zonalDensity ε (q x) (v x))).toReal =
        ∏ x, zonalDensity ε (q x) (v x) :=
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => nonneg_zonalDensity (q i) hε hε' (v i))
  simp_rw [hval]
  rfl

@[expose] def dilateConfig (q : Config ι n) (t : ℝ) (v : Config ι n) : Config ι n :=
  fun x => dilateSpin (q x) t (v x)

theorem measurePreserving_dilateConfig (q : Config ι n) {ε t : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1) :
    MeasurePreserving (dilateConfig q t) (zonalProductLaw q ε) (zonalProductLaw q (ε * t)) := by
  have : ∀ x, IsProbabilityMeasure (zonalLaw (q x) (ε * t)) := fun x =>
    zonalLaw_probability (q x) (mul_pos hε ht)
      ((mul_le_of_le_one_right hε.le ht').trans hε')
  exact measurePreserving_pi _ _ fun x => measurePreserving_dilateSpin (q x) hε hε' ht ht'

end

end SigmaModel.Bg.ZonalWeighted
