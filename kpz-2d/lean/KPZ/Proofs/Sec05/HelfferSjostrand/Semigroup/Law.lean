module

public import KPZ.Statements.Foundations.HeightDerivative
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Probability.Freezing
import KPZ.Proofs.Foundations.Locality.Series

/-!
# The scalar semigroup identity

The Markov property of (2.2) yields the composition law for the expectation differentiated
in (2.4).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.SemigroupDerivative

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem indep_const (h : Height) (s : ℝ) :
    Indep (MeasurableSpace.comap (fun _ : Ω => h) inferInstance)
      (noiseSigma ξ (Ici s ×ˢ univ)) P := by
  rw [MeasurableSpace.comap_const]
  exact indep_bot_left _

/-- The height at a fixed time is measurable for a deterministic initial height. -/
public theorem flow_section_measurable
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (ht : s ≤ t) (h : Height) :
    Measurable (flow η d v ξ s t h) := by
  let F : Height × Ω → Height := fun p => flow η d v ξ s t p.1 p.2
  have hm : Measurable F := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t ht).1
  have hh : Measurable (fun ω : Ω => (h, ω)) := measurable_const.prodMk measurable_id
  change Measurable (F ∘ fun ω : Ω => (h, ω))
  exact hm.comp hh

/-- The expected value of a test at a deterministic start depends only on the elapsed time. -/
public theorem integral_timeShift
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) {φ : Height → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (flow η d v ξ s (s + t) h ω) ∂P = ∫ ω, φ (flow η d v ξ 0 t h ω) ∂P := by
  let G (r : ℝ) (ω : Ω) : Height × (Fin 1 → Height) :=
    (h, fun _ => flow η d v ξ r (r + t) h ω)
  have he : P.map (G s) = P.map (G 0) :=
    flowLaw η d v l hd hv hdl hlt Ω P ξ hξ Ω P ξ hξ s 0 _ _
      measurable_const measurable_const rfl (ae_of_all _ fun _ => hh)
      (indep_const h s) (indep_const h 0) 1 (fun _ => t) (fun _ => ht)
  have hm (r : ℝ) : Measurable (G r) := measurable_const.prodMk
    (Measurable.of_eval fun _ =>
      flow_section_measurable (η := η) hd hv hdl hlt hξ (le_add_of_nonneg_right ht) h)
  let f : Height × (Fin 1 → Height) → ℝ := fun z => φ (z.2 0)
  have hf : Measurable f := hφ.comp ((measurable_pi_apply 0).comp measurable_snd)
  have heq : ∫ ω, f (G s ω) ∂P = ∫ ω, f (G 0 ω) ∂P := by
    rw [← integral_map (hm s).aemeasurable hf.aestronglyMeasurable,
      ← integral_map (hm 0).aemeasurable hf.aestronglyMeasurable, he]
  simpa only [f, G, zero_add] using heq

/-- Applying the transition operator twice gives the expectation at the sum of the times. -/
public theorem scalar_semigroup
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) {φ : Height → ℝ} (hφ : Measurable φ)
    (hi : Integrable (fun ω => φ (flow η d v ξ 0 (δ + t) h ω)) P) :
    (∫ ω, φ (flow η d v ξ 0 (δ + t) h ω) ∂P) =
      ∫ ω, ∫ z, φ (flow η d v ξ 0 t (flow η d v ξ 0 δ h ω) z) ∂P ∂P := by
  let H := fun ω => flow η d v ξ 0 δ h ω
  let M := noiseSigma ξ (Ici δ ×ˢ univ)
  let A := MeasurableSpace.comap H (inferInstance : MeasurableSpace Height)
  let : MeasurableSpace Ω := mΩ
  have hM : M ≤ mΩ := Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hb := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 δ hδ
  have hm : Measurable[mΩ] H := flow_section_measurable (η := η) hd hv hdl hlt hξ hδ h
  have hp : ∀ᵐ ω ∂P, IsPeriodic l (H ω) := hb.2.2.1.mono fun _ hω => (hω h hh).1
  have hA : A ≤ mΩ := hm.comap_le
  obtain ⟨ψ, hψ, heψ⟩ := hb.2.1
  have hind : Indep A M P := Pullback.past_indep hξ (Z := H)
    ⟨fun ω => ψ ((δ, h), ω),
      (hψ.comp (measurable_const.prodMk measurable_id)).mono
        (Regional.noiseSigma_mono (prod_mono Icc_subset_Iic_self Subset.rfl)) le_rfl,
      (heψ δ ⟨hδ, le_rfl⟩).mono fun _ he => he h hh⟩
  have hδt := le_add_of_nonneg_right (a := δ) ht
  obtain ⟨χ, hχ, heχ⟩ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ δ (δ + t) hδt).2.1
  let F : Ω × Ω → ℝ := fun p => φ (χ ((δ + t, H p.1), p.2))
  have hF : Measurable[A.prod M] F := by
    have hhA : Measurable[A] H := Measurable.of_comap_le le_rfl
    have hle : noiseSigma ξ (Icc δ (δ + t) ×ˢ univ) ≤ M :=
      Regional.noiseSigma_mono (prod_mono Icc_subset_Ici_self Subset.rfl)
    exact hφ.comp (hχ.comp ((measurable_const.prodMk (hhA.comp
      (@measurable_fst Ω Ω A M))).prodMk
      ((@measurable_snd Ω Ω A M).mono le_rfl hle)))
  have he : ∀ᵐ ω ∂P, ∀ h' : Height, IsPeriodic l h' →
      flow η d v ξ δ (δ + t) h' ω = χ ((δ + t, h'), ω) :=
    heχ _ ⟨hδt, le_rfl⟩
  have hdiag : (fun ω => φ (flow η d v ξ 0 (δ + t) h ω)) =ᵐ[P] fun ω => F (ω, ω) := by
    filter_upwards [hb.2.2.2.2.1 _ hδt, hp, he] with ω hc hper hs
    exact congrArg φ ((hc h hh).symm.trans (hs (H ω) hper))
  have hid : @Measurable Ω Ω mΩ M id := measurable_id'' hM
  have hf := (@freezing Ω Ω mΩ M P _ id hid (@Measure.map Ω Ω mΩ M id P) rfl
    A hA (by simpa only [MeasurableSpace.comap_id] using hind)).2 F hF (hi.congr hdiag)
  have hcond : (condExp A P (fun ω => F (ω, ω))) =ᵐ[P]
      fun ω => ∫ z, F (ω, z) ∂P := by
    refine hf.trans (Eventually.of_forall fun ω => ?_)
    exact @integral_map_of_stronglyMeasurable Ω ℝ _ _ mΩ P Ω M id hid
      (fun z => F (ω, z)) (hF.comp (@measurable_prodMk_left Ω Ω A M ω)).stronglyMeasurable
  calc
    _ = ∫ ω, F (ω, ω) ∂P := integral_congr_ae hdiag
    _ = ∫ ω, condExp A P (fun z => F (z, z)) ω ∂P := (integral_condExp hA).symm
    _ = ∫ ω, ∫ z, F (ω, z) ∂P ∂P := integral_congr_ae hcond
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hp] with ω hper
      exact (integral_congr_ae (he.mono fun z hz => congrArg φ (hz (H ω) hper).symm)).trans
        (integral_timeShift (η := η) hd hv hdl hlt hξ hper δ ht hφ)

end KPZ.Foundations.SemigroupDerivative
