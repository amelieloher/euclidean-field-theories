module

public import KPZ.Proofs.Sec06.Futures.ObservationIntegral
public import KPZ.Proofs.Sec06.Futures.TrialAverage
public import KPZ.Proofs.Sec06.Futures.AverageError
public import KPZ.Proofs.Closed.HeightChange
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The two inputs to the replacement estimate of the proof of Lemma 6.7:
a conditional absolute moment from the height-change estimate and an error
envelope from the one-interval estimate. -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

public theorem secondMoment_eq_eLpNorm {A E : Type*} [MeasurableSpace A] [TopologicalSpace E]
    [ENorm E] {μ : Measure A} {F : A → E} (hm : AEStronglyMeasurable F μ) :
    (∫⁻ h, ‖F h‖ₑ ^ (2 : ℕ) ∂μ) = (eLpNorm F 2 μ) ^ (2 : ℕ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hm, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

public theorem secondMoment_errorEnvelope {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {F : A → ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (hF : eLpNorm F 2 μ ≤ ENNReal.ofReal δ) :
    let E (h : A) := (F h).toReal + δ
    AEMeasurable E μ ∧ (∀ᵐ h ∂μ, F h ≤ ENNReal.ofReal (E h)) ∧
      (∫⁻ h, ENNReal.ofReal (E h) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (2*δ) ^ (2 : ℕ) := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF)
  have ht : ∀ᵐ h ∂μ, F h ≠ ⊤ := by
    have hh := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (μ := μ) (f := F)
      (p := 2) (by norm_num) ENNReal.ofNat_ne_top
      (hF.trans_lt ENNReal.ofReal_lt_top)
    norm_num at hh
    have hp : ∀ᵐ h ∂μ, F h ^ (2 : ℝ) < ⊤ :=
      ae_lt_top' (hm.aemeasurable.pow_const _) (by simpa only [ENNReal.rpow_ofNat] using hh.ne)
    filter_upwards [hp] with h hh
    exact fun ht => by rw [ht, ENNReal.top_rpow_of_pos (by norm_num)] at hh; exact lt_irrefl _ hh
  let E (h : A) := (F h).toReal + δ
  have hEm : AEMeasurable E μ := hm.aemeasurable.ennreal_toReal.add_const δ
  have he : ∀ᵐ h ∂μ, ENNReal.ofReal (E h) = F h + ENNReal.ofReal δ := by
    filter_upwards [ht] with h hh
    rw [show E h = (F h).toReal + δ from rfl, ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
      ENNReal.ofReal_toReal hh]
  refine ⟨hEm, he.mono fun h hh => hh ▸ le_self_add, ?_⟩
  have hh : eLpNorm (fun h => F h + ENNReal.ofReal δ) 2 μ ≤ ENNReal.ofReal (2*δ) := by
    have hc : eLpNorm (fun _ : A => ENNReal.ofReal δ) 2 μ = ENNReal.ofReal δ := by
      rw [eLpNorm_const (μ := μ) _ (by norm_num) (NeZero.ne μ)]
      simp
    have hr := eLpNorm_add_le (μ := μ) (f := F) (g := fun _ => ENNReal.ofReal δ)
      (p := 2) (by norm_num)
    rw [hc] at hr
    change eLpNorm (fun h => F h + ENNReal.ofReal δ) 2 μ ≤ _ at hr
    calc
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := hr.trans (add_le_add hF le_rfl)
      _ = ENNReal.ofReal (2*δ) := by rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
  rw [lintegral_congr_ae (he.mono fun h he => congrArg (· ^ (2 : ℕ)) he)]
  change (∫⁻ h, ‖F h + ENNReal.ofReal δ‖ₑ ^ (2 : ℕ) ∂μ) ≤ _
  rw [secondMoment_eq_eLpNorm (F := fun h => F h + ENNReal.ofReal δ)
    (show AEStronglyMeasurable (fun h => F h + ENNReal.ofReal δ) μ from hm.add aestronglyMeasurable_const)]
  exact pow_le_pow_left' hh _

public theorem absolute_conditionalMoment {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [IsProbabilityMeasure μ] {P : Measure B} [IsProbabilityMeasure P]
    {w : A × B → ℝ} (hw : Measurable w) (hi : Integrable w (μ.prod P)) {C : ℝ≥0∞}
    (h : (∫⁻ z, ENNReal.ofReal |w z| ^ (2 : ℕ) ∂μ.prod P) ≤ C ^ (2 : ℕ)) :
    let G (h : A) := ∫ ω, |w (h,ω)| ∂P
    Measurable G ∧ (∀ h, 0 ≤ G h) ∧ eLpNorm G 2 μ ≤ C := by
  let G (h : A) := ∫ ω, |w (h,ω)| ∂P
  have hm : Measurable G :=
    (continuous_abs.measurable.comp hw).stronglyMeasurable.integral_prod_right'.measurable
  have hn (h : A) : 0 ≤ G h := integral_nonneg (fun _ => abs_nonneg _)
  have he : (fun h => ‖G h‖ₑ) =ᵐ[μ] fun h => ∫⁻ ω, ENNReal.ofReal |w (h,ω)| ∂P := by
    filter_upwards [hi.prod_right_ae] with h hh
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn h), ofReal_integral_eq_lintegral_ofReal hh.abs
      (ae_of_all _ fun _ => abs_nonneg _)]
  refine ⟨hm,hn,?_⟩
  have hc := conditional_firstMoment_bound μ P (continuous_abs.measurable.comp hw).ennreal_ofReal h
  have hh : (∫⁻ h, ‖G h‖ₑ ^ (2 : ℕ) ∂μ) ≤ C ^ (2 : ℕ) :=
    (lintegral_congr_ae (he.mono fun h hh => congrArg (· ^ (2 : ℕ)) hh)).trans_le hc
  rw [secondMoment_eq_eLpNorm hm.aestronglyMeasurable, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_natCast] at hh
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < (↑(2:ℕ) : ℝ))).mp hh

end KPZ.Futures
