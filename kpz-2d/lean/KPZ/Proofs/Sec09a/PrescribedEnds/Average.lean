module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixing the laws at the sampled cut times

Conditional information in the proof of Lemma 9.6 averages over the cut times.
Convexity of relative entropy combines the cut-specific laws into one tilt
with precisely the same averaging coefficients.
-/

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Uniform mixture over a finite set. -/
@[expose] public noncomputable def averageMeasure (t : Finset ι) (Q : ι → Measure Ω) : Measure Ω :=
  (t.card : ℝ≥0∞)⁻¹ • ∑ i ∈ t, Q i

public theorem averageMeasure_probability {t : Finset ι} (ht : t.Nonempty)
    {Q : ι → Measure Ω} (hQ : ∀ i ∈ t, IsProbabilityMeasure (Q i)) :
    IsProbabilityMeasure (averageMeasure t Q) := by
  refine ⟨?_⟩
  have hn : (t.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.card_ne_zero
  have hp (i : ι) (hi : i ∈ t) : Q i univ = 1 := (hQ i hi).measure_univ
  simp only [averageMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Finset.sum_congr rfl hp, Finset.sum_const, nsmul_one]
  exact ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)

public theorem integrable_averageMeasure {t : Finset ι} (ht : t.Nonempty)
    {Q : ι → Measure Ω} {F : Ω → ℝ} (hF : ∀ i ∈ t, Integrable F (Q i)) :
    Integrable F (averageMeasure t Q) :=
  (integrable_finsetSum_measure.2 hF).smul_measure (ENNReal.inv_ne_top.2 (by
    exact_mod_cast ht.card_ne_zero))

public theorem integral_averageMeasure {t : Finset ι} {Q : ι → Measure Ω} {F : Ω → ℝ}
    (hF : ∀ i ∈ t, Integrable F (Q i)) :
    (∫ ω, F ω ∂averageMeasure t Q) = (t.card : ℝ)⁻¹ * ∑ i ∈ t, ∫ ω, F ω ∂Q i := by
  rw [averageMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure hF, smul_eq_mul]

private theorem density_finsetSum (P : Measure Ω) (t : Finset ι) {g : ι → Ω → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) :
    P.withDensity (fun ω => ∑ i ∈ t, g i ω) = ∑ i ∈ t, P.withDensity (g i) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.finsetSum_apply, lintegral_finsetSum _ (fun i _ => hg i)]
  exact Finset.sum_congr rfl fun i _ => (withDensity_apply _ hs).symm

/-- Jensen's inequality for the uniform mixture, with a common reference measure. -/
public theorem klDiv_averageMeasure_le {t : Finset ι} (ht : t.Nonempty) {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : ι → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)]
    (hQ : ∀ i ∈ t, Q i ≪ P) :
    klDiv (averageMeasure t Q) P ≤ (t.card : ℝ≥0∞)⁻¹ * ∑ i ∈ t, klDiv (Q i) P := by
  have : IsProbabilityMeasure (averageMeasure t Q) := averageMeasure_probability ht fun _ _ => inferInstance
  let g (i : ι) := (Q i).rnDeriv P
  let n : ℝ≥0∞ := t.card
  let a : ℝ := (t.card : ℝ)⁻¹
  let D (ω : Ω) : ℝ≥0∞ := ∑ i ∈ t, n⁻¹ * g i ω
  have hn : n ≠ 0 := by
    dsimp only [n]
    exact_mod_cast ht.card_ne_zero
  have ha : 0 ≤ a := by positivity
  have hg (i : ι) : Measurable (g i) := Measure.measurable_rnDeriv _ _
  have hD : Measurable D := Finset.measurable_sum _ fun i _ => (hg i).const_mul _
  have hdensity : averageMeasure t Q = P.withDensity D := by
    rw [density_finsetSum P t (g := fun i ω => n⁻¹ * g i ω) (fun i => (hg i).const_mul _),
      averageMeasure, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    change n⁻¹ • Q i = P.withDensity (n⁻¹ • g i)
    rw [withDensity_smul n⁻¹ (hg i), show P.withDensity (g i) = Q i from
      Measure.withDensity_rnDeriv_eq _ _ (hQ i hi)]
  have hac : averageMeasure t Q ≪ P := hdensity ▸ withDensity_absolutelyContinuous _ _
  have hrn : (averageMeasure t Q).rnDeriv P =ᵐ[P] D := by
    rw [hdensity]
    exact Measure.rnDeriv_withDensity P hD
  have hweights : ∑ i ∈ t, (fun _ : ι => a) i = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast ht.card_ne_zero)
  have he (ω : Ω) (hω : ∀ i ∈ t, g i ω ≠ ⊤) :
      ENNReal.ofReal (klFun (D ω).toReal) ≤
        ∑ i ∈ t, n⁻¹ * ENNReal.ofReal (klFun (g i ω).toReal) := by
    have hDr : (D ω).toReal = ∑ i ∈ t, a • (g i ω).toReal := by
      rw [show D ω = ∑ i ∈ t, n⁻¹ * g i ω from rfl,
        ENNReal.toReal_sum (fun i hi => ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hn) (hω i hi))]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, n, ENNReal.toReal_natCast, a, smul_eq_mul]
    rw [hDr]
    apply (ENNReal.ofReal_le_ofReal (convexOn_klFun.map_sum_le (fun _ _ => ha) hweights
      (fun i _ => show 0 ≤ (g i ω).toReal from ENNReal.toReal_nonneg))).trans_eq
    simp only [smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ha (klFun_nonneg ENNReal.toReal_nonneg))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul ha, show a = (n⁻¹).toReal by simp [a, n],
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hn)]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (klFun (D ω).toReal) ∂P := by
      rw [klDiv_eq_lintegral_klFun_of_ac hac]
      exact lintegral_congr_ae (hrn.mono fun _ h => congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal (klFun r.toReal)) h)
    _ ≤ ∫⁻ ω, ∑ i ∈ t, n⁻¹ * ENNReal.ofReal (klFun (g i ω).toReal) ∂P := by
      apply lintegral_mono_ae
      have hh : ∀ᵐ ω ∂P, ∀ i ∈ t, g i ω ≠ ⊤ :=
        (ae_all_iff.2 fun i : t => (Measure.rnDeriv_lt_top (Q i) P).mono
          fun _ h => h.ne).mono fun _ hw i hi => hw ⟨i, hi⟩
      exact hh.mono he
    _ = _ := by
      have hm (i : ι) : Measurable (fun ω => ENNReal.ofReal (klFun (g i ω).toReal)) :=
        (measurable_klFun.comp (ENNReal.measurable_toReal.comp (hg i))).ennreal_ofReal
      rw [lintegral_finsetSum _ (fun i _ => (hm i).const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [lintegral_const_mul _ (hm i), klDiv_eq_lintegral_klFun_of_ac (hQ i hi)]

end KPZ.PrescribedEnds
