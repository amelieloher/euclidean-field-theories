module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.OneStep.Units
import KPZ.Proofs.Sec06.OneStep.Stationary
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Constructions.Pi

/-! Changing units in the stationary sample identity. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.OneStep

public theorem stationarySample_bounded {μ : Measure Height} {l : ℝ≥0∞}
    {n : ℕ} {s : ℝ} {ν : PositionMeasures n} (hν : IsStationarySampleLaw μ l s ν)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hfp : IsPeriodicTest l f)
    {B : ℝ} (hB : ∀ X, |f X| ≤ B) :
    integrateSigned ν f = ∫ h, ∫ X, f X ∂Measure.pi (fun _ => maximiser s h 0) ∂μ := by
  let C := 1+|B|
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  let g (X : Fin n → Plane) := f X / C
  have hg : Measurable g := hf.div_const _
  have hgp : IsPeriodicTest l g := fun β hβ X => congrArg (· / C) (hfp β hβ X)
  have hgb (X : Fin n → Plane) : |g X| ≤ 1 := by
    dsimp only [g]
    rw [abs_div, abs_of_pos hC, div_le_one₀ hC]
    exact (hB X).trans ((le_abs_self B).trans (le_add_of_nonneg_left zero_le_one))
  have hh := hν.2 g hg hgp hgb
  have hfg : f = fun X => C * g X := funext fun _ => by
    dsimp [g]
    field_simp
  rw [hfg]
  change integrateSigned ν (C • g) = _
  unfold integrateSigned
  rw [VectorMeasure.integral_smul]
  simp_rw [integral_const_mul]
  exact congrArg (fun z => C*z) hh

public theorem maximiser_product_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : Height) (hm : IsProbabilityMeasure (maximiser t h 0)) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => maximiser t h 0)).map (fun X i => a⁻¹ • X i) =
      Measure.pi (fun _ : Fin n => maximiser (t/a^2) (fun x => h (a • x)) 0) := by
  rw [Measure.pi_map_pi (fun i : Fin n => (measurable_const_smul a⁻¹).aemeasurable),
    maximiser_rescale ha ht]

/-- The height change of variables, written as precomposition on continuous heights. -/
@[expose] public def dilateHeight (a : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => a • x, continuous_const_smul a⟩

public theorem sampleIntegral_rescale {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hμ' : IsStationaryLaw η (d/a) v (l / ENNReal.ofReal a) (μ.map (dilateHeight a)))
    {n : ℕ} (f : (Fin n → Plane) → ℝ) (hf : Measurable f) :
    (∫ h, ∫ X, f X ∂Measure.pi (fun _ => maximiser (t/a^2) h 0) ∂μ.map (dilateHeight a)) =
      ∫ h, ∫ X, f (fun i => a⁻¹ • X i) ∂Measure.pi (fun _ => maximiser t h 0) ∂μ := by
  let L := l / ENNReal.ofReal a
  let H := dilateHeight a
  have hH : Measurable H := (ContinuousMap.continuous_precomp _).measurable
  have hL : 0 < L := ENNReal.div_pos hl.ne' ENNReal.ofReal_ne_top
  have hLt : L < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  let s := t/a^2
  have hs : 0 < s := div_pos ht (by positivity)
  obtain ⟨κ, hκ, hκeq⟩ := endpoint_product hL hLt hs n
  let F (h : Height) := ∫ X, f X ∂κ h
  have hF : Measurable F := hf.stronglyMeasurable.integral_kernel.measurable
  have hFe : F =ᵐ[μ.map H] fun h => ∫ X, f X ∂Measure.pi (fun _ => maximiser s h 0) :=
    hμ'.2.1.mono fun h hh => congrArg (fun m => ∫ X, f X ∂m) (hκeq h hh.1)
  change (∫ h, ∫ X, f X ∂Measure.pi (fun _ => maximiser s h 0) ∂μ.map H) = _
  rw [← integral_congr_ae hFe, integral_map hH.aemeasurable hF.aestronglyMeasurable]
  have hperiod : ∀ᵐ h ∂μ, IsPeriodic L (H h) := hμ.2.1.mono fun h hh => by
    intro b hb x
    change h (a • (x+b)) = h (a • x)
    rw [smul_add]
    apply hh.1
    obtain ⟨m,hm⟩ := hb
    refine ⟨m,?_⟩
    rw [← hm, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le, smul_smul]
    field_simp
  obtain ⟨ρ,hρ,hρeq⟩ := Foundations.maximiserMeasurable.2.2.2 t ht l hl hlt 0
  apply integral_congr_ae
  filter_upwards [hμ.2.1, hperiod] with h hh hhp
  have hprob : IsProbabilityMeasure (maximiser t h 0) := hρeq h hh.1 ▸ inferInstanceAs (IsProbabilityMeasure (ρ h))
  have he := maximiser_product_rescale ha ht h hprob n
  let g (X : Fin n → Plane) : Fin n → Plane := fun i => a⁻¹ • X i
  have hg : Measurable g := by fun_prop
  unfold F
  rw [hκeq _ hhp]
  change (∫ X, f X ∂Measure.pi (fun _ => maximiser s (fun x => h (a • x)) 0)) = _
  rw [← he, integral_map hg.aemeasurable hf.aestronglyMeasurable]

public theorem scaled_sample_marginal_value
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hμ' : IsStationaryLaw η (d/a) v (l / ENNReal.ofReal a) (μ.map (dilateHeight a)))
    {m n : ℕ} {ν : PositionMeasures n} {ρ : PositionMeasures m}
    (hρ : IsStationarySampleLaw μ l t ρ) (e : Fin m ↪ Fin n)
    (he : ν.map (fun X => X ∘ e) = ρ) {f : (Fin m → Plane) → ℝ} (hf : Measurable f)
    (hfp : IsPeriodicTest (l / ENNReal.ofReal a) f) {B : ℝ} (hB : ∀ X, |f X| ≤ B) :
    integrateSigned ν (fun X => f (fun j => a⁻¹ • X (e j))) =
      ∫ h, ∫ X, f X ∂Measure.pi (fun _ => maximiser (t/a^2) h 0) ∂μ.map (dilateHeight a) := by
  let G (X : Fin m → Plane) := f (a⁻¹ • X)
  have hG : Measurable G := hf.comp (by fun_prop)
  have hGp : IsPeriodicTest l G := periodic_test_unscale ha hfp
  have hb (X : Fin m → Plane) : |G X| ≤ B := hB _
  have hem : Measurable (fun X : Fin n → Plane => X ∘ e) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  change integrateSigned ν (fun X => G (X ∘ e)) = _
  rw [← signedIntegral_map_bdd _ hem hG hb, he, stationarySample_bounded hρ hG hGp hb]
  exact (sampleIntegral_rescale hl hlt hμ ha ht hμ' f hf).symm

end KPZ.OneStep
