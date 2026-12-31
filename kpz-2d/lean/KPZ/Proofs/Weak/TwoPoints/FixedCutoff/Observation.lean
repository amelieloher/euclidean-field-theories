module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Sample
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Expectation
public import KPZ.Proofs.Sec05.Energy.Translation
import KPZ.Proofs.Closed.FoundationsStationaryInvariance

/-!
# Paper 1, Remark 6.7, step 1: the observation as an expectation over the noise

If `μ = P ∘ V⁻¹` with `V` measurable and periodic, the observation of shape `densityShape 2` at
`T = 0` integrates a test `f` to `E ∫ f(y, z) tilt(V)(y, z) m(dy) m(dz)`. If `μ` is a stationary
law, `E V(x)` does not depend on `x` (translation invariance).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {l : ℝ≥0∞}

/-- Evaluation of heights, as a bounded field for the zero measure (only its measurability is
used). -/
theorem isBoundedField_eval :
    IsBoundedField (0 : Measure Height) (fun (h : Height) (x : Plane) => h x) 0 :=
  ⟨continuous_eval.measurable, by simp, integrable_zero_measure, integrable_zero_measure⟩

theorem measurable_closed (hl : 1 ≤ l) (hlt : l < ⊤) {F : Plane × Plane → ℝ} (hF : Measurable F) :
    Measurable fun h : Height =>
      ∫ p, F p * tilt (cellLaw l) h p ∂(cellLaw l).prod (cellLaw l) := by
  have := isProbabilityMeasure_cellLaw hl hlt
  exact (((hF.comp measurable_snd).mul isBoundedField_eval.measurable_tilt').stronglyMeasurable.integral_prod_right'
    (ν := (cellLaw l).prod (cellLaw l))).measurable

theorem measurable_vec2 : Measurable fun p : Plane × Plane => ![p.1, p.2] :=
  measurable_pi_iff.2 fun i => by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd

/-- **The observation as an expectation over the noise.** -/
theorem integrateSigned_observation (hl : 1 ≤ l) (hlt : l < ⊤) {η : Mollifier} {d v : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {ν : SignedMeasure (Fin 2 → Plane)}
    (hobs : IsObservation η d v μ P ξ 0 (densityShape 2) ν) {V : Ω → Height} (hV : Measurable V)
    (hμ : P.map V = μ) (hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h) {f : (Fin 2 → Plane) → ℝ}
    (hf : Measurable f) (hfp : IsPeriodicTest l f) (hf1 : ∀ X, |f X| ≤ 1) :
    integrateSigned ν f = ∫ ω, ∫ p, f ![p.1, p.2] * tilt (cellLaw l) (V ω) p
      ∂(cellLaw l).prod (cellLaw l) ∂P := by
  have : IsProbabilityMeasure μ := hμ ▸ (inferInstance : IsProbabilityMeasure (P.map V))
  refine ((hobs.2 f hf hfp hf1).2.trans
    (integral_congr_ae (ae_of_all _ (sample_densityShape η d v ξ f)))).trans ?_
  rw [observationInputLaw, integral_fun_fst (f := fun h : Height => ∫ X, f X ∂Measure.pi fun _ : Fin 2 => maximiser 1 h 0),
    probReal_univ, one_smul]
  have hg : (fun h : Height => ∫ X, f X ∂Measure.pi fun _ : Fin 2 => maximiser 1 h 0) =ᵐ[μ]
      fun h => ∫ p, f ![p.1, p.2] * tilt (cellLaw l) h p ∂(cellLaw l).prod (cellLaw l) :=
    hper.mono fun h hh => integral_pi_maximiser hl hlt hh hf hfp
  rw [integral_congr_ae hg, ← hμ, integral_map hV.aemeasurable
    (measurable_closed (F := fun p => f ![p.1, p.2]) hl hlt (hf.comp measurable_vec2)).aestronglyMeasurable]

/-- **The mean of a stationary height does not depend on the point.** -/
theorem integral_eval_eq {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hv : 0 ≤ v)
    (hl : 1 ≤ l) (hlt : l < ⊤) {μ : Measure Height} (hst : IsStationaryLaw η d v l μ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → Height} (hV : Measurable V)
    (hμ : P.map V = μ) (x : Plane) :
    ∫ ω, V ω x ∂P = ∫ ω, V ω 0 ∂P := by
  have hdl : ENNReal.ofReal d ≤ l :=
    (ENNReal.ofReal_le_ofReal hd1).trans (ENNReal.ofReal_one ▸ hl)
  have hev (y : Plane) : Measurable fun h : Height => h y := (continuous_eval_const y).measurable
  rw [← integral_map hV.aemeasurable (hev x).aestronglyMeasurable,
    ← integral_map hV.aemeasurable (hev 0).aestronglyMeasurable, hμ]
  calc ∫ h, h x ∂μ = ∫ h, Energy.translateHeight x h 0 ∂μ := by
        simp_rw [Energy.translateHeight_apply, add_zero]
    _ = ∫ h, h 0 ∂μ.map (Energy.translateHeight x) :=
        (integral_map (Energy.measurable_translateHeight x).aemeasurable
          (hev 0).aestronglyMeasurable).symm
    _ = ∫ h, h 0 ∂μ := by
        rw [Energy.map_translateHeight Foundations.stationaryInvariance hd hv hdl hlt hst x]

end KPZ.Weak.TwoPoints.FixedCutoff
