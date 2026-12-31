module

public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Conditional integration under a positive exterior weight, L4753–L4756 and L5799. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FormCalc.Subdivision

open Bg

variable {n t w : ℕ}

@[expose] def resample (Q E : Finset (Site t w)) (η : Config (Site t w) n)
    (q : Config Q n) (r : Config E n) : Config Q n :=
  Q.restrict (glue E r (glue Q q η))

theorem restrict_glue (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (q : Config Q n) : Q.restrict (glue Q q η) = q := by
  funext x
  exact glue_of_mem q η x.property

theorem glue_resample {Q E : Finset (Site t w)} (hE : E ⊆ Q)
    (η : Config (Site t w) n) (q : Config Q n) (r : Config E n) :
    glue Q (resample Q E η q r) η = glue E r (glue Q q η) := by
  funext x
  by_cases hx : x ∈ Q
  · rw [glue_of_mem _ _ hx]
    rfl
  · have hxE : x ∉ E := fun he => hx (hE he)
    rw [glue_of_notMem _ _ hx, glue_of_notMem _ _ hxE, glue_of_notMem _ _ hx]

/-- Conditional Fubini on a finite parent region with a positive weight fixed on the child. -/
theorem parent_fubini (hn : 0 < n) (β : ℝ) {Q E : Finset (Site t w)} (hE : E ⊆ Q)
    (η : Config (Site t w) n) (d : Config Q n → ℝ) (hd : Measurable d)
    (hd₀ : ∀ q, 0 < d q)
    (hfix : ∀ q r, d (resample Q E η q r) = d q)
    (F : Config Q n → ℝ) (hFm : Measurable F)
    (hF : Integrable F ((condLaw β Q η).withDensity fun q => ENNReal.ofReal (d q))) :
    let ν := (condLaw β Q η).withDensity fun q => ENNReal.ofReal (d q)
    let k := fun q : Config Q n => condLaw β E (glue Q q η)
    (∀ᵐ q ∂ν, Integrable (fun r => F (resample Q E η q r)) (k q)) ∧
      Integrable (fun q => ∫ r, F (resample Q E η q r) ∂k q) ν ∧
      (∫ q, (∫ r, F (resample Q E η q r) ∂k q) ∂ν) = ∫ q, F q ∂ν := by
  let μ := condLaw β Q η
  let ν := μ.withDensity fun q => ENNReal.ofReal (d q)
  let g : Config Q n → Config (Site t w) n := fun q => glue Q q η
  let M := condUpdate β Q η
  let R : Config (Site t w) n → Config Q n := Q.restrict
  let H : Config (Site t w) n → ℝ := fun s => d (R s) * F (R s)
  have hg : Measurable g := (continuous_glue Q η).measurable
  have hR : Measurable R := Q.measurable_restrict
  have hH : Measurable H := (hd.comp hR).mul (hFm.comp hR)
  have hM : M = μ.map g := rfl
  have hG : ∀ q, H (g q) = d q * F q := fun q => by simp [H, R, g, restrict_glue]
  have htop : ∀ᵐ q ∂μ, ENNReal.ofReal (d q) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hreal (q : Config Q n) : (ENNReal.ofReal (d q)).toReal = d q :=
    ENNReal.toReal_ofReal (hd₀ q).le
  have hm : Integrable (fun q => d q * F q) μ := by
    have h := (integrable_withDensity_iff_integrable_smul'
      (μ := μ) hd.ennreal_ofReal htop).mp hF
    simpa only [hreal, smul_eq_mul] using h
  have hHM : Integrable H M := by
    rw [hM, integrable_map_measure hH.aestronglyMeasurable hg.aemeasurable]
    exact hm.congr (.of_forall fun q => (hG q).symm)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_condLaw hn β Q η
  let : IsProbabilityMeasure M := by
    rw [hM]
    exact (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hinv := (Bg.CondTower.proof n t w hn β E Q hE η).1
  obtain ⟨ha, hi, he⟩ := Bg.CondLawFubini.proof n t w hn β M E hinv ℝ H hHM
  let J : Config Q n → ℝ := fun q =>
    ∫ r, F (resample Q E η q r) ∂condLaw β E (g q)
  have hinner (q : Config Q n) :
      (fun r => H (glue E r (g q))) = fun r => d q * F (resample Q E η q r) := by
    funext r
    change d (resample Q E η q r) * F (resample Q E η q r) = _
    rw [hfix]
  have hJ (q : Config Q n) :
      (∫ r, H (glue E r (g q)) ∂condLaw β E (g q)) = d q * J q := by
    rw [hinner, integral_const_mul]
  have ha' : ∀ᵐ q ∂μ, Integrable (fun r => F (resample Q E η q r))
      (condLaw β E (g q)) := by
    rw [hM] at ha
    filter_upwards [ae_of_ae_map hg.aemeasurable ha] with q hq
    rw [hinner] at hq
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (hd₀ q).ne') _).mp hq
  have hi' : Integrable (fun q => d q * J q) μ := by
    rw [hM] at hi
    exact ((integrable_map_measure hi.aestronglyMeasurable hg.aemeasurable).mp hi).congr
      (.of_forall hJ)
  have he' : (∫ q, d q * J q ∂μ) = ∫ q, d q * F q ∂μ := by
    rw [hM] at he
    rw [integral_map hg.aemeasurable hi.aestronglyMeasurable,
      integral_map hg.aemeasurable hH.aestronglyMeasurable] at he
    rw [← integral_congr_ae (.of_forall hJ), he]
    exact integral_congr_ae (.of_forall hG)
  change (∀ᵐ q ∂ν, _) ∧ Integrable J ν ∧ (∫ q, J q ∂ν) = _
  refine ⟨(withDensity_absolutelyContinuous μ _).ae_le ha', ?_, ?_⟩
  · change Integrable J (μ.withDensity fun q => ENNReal.ofReal (d q))
    apply (integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal htop).mpr
    simpa only [hreal, smul_eq_mul] using hi'
  · change (∫ q, J q ∂ν) = ∫ q, F q ∂ν
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal htop,
      integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal htop]
    simpa only [hreal, smul_eq_mul] using he'

end SigmaModel.FormCalc.Subdivision
