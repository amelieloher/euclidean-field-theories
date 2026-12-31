module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion

/-!
# Measurable flow and independent starts for stationary laws

The product-space construction and the transfer of the
centred flow by equality of the one-time laws.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.StationaryProof

theorem exists_regular (l : ℝ≥0∞) (hl : 0 < l) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsRegularWhiteNoise l ξ P := by
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := whiteNoiseExists l hl
  let := mΩ
  let := hP
  obtain ⟨ζ, hζ, _⟩ := regularVersion l Ω P ξ hξ
  exact ⟨Ω, mΩ, P, ζ, hP, hζ⟩

theorem measurable_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    Measurable (center l) :=
  (heightBasics l hl hlt).2.1.measurable

theorem measurable_flow {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {s t : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (hst : s ≤ t) :
    Measurable (fun p : Height × Ω => flow η d v ξ s t p.1 p.2) :=
  ((jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry s).2.2).comp
    ((measurable_const (a := (⟨t, hst⟩ : Ici s))).prodMk measurable_fst |>.prodMk measurable_snd)

private theorem measurable_section {Ω : Type} [MeasurableSpace Ω]
    {F : Height × Ω → Height} {H : Ω → Height} (hF : Measurable F) (hH : Measurable H) :
    Measurable (fun ω => F (H ω, ω)) :=
  hF.comp (hH.prodMk measurable_id)

theorem measurable_random_flow {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {s t : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (hst : s ≤ t) {H : Ω → Height} (hH : Measurable H) :
    Measurable (fun ω => flow η d v ξ s t (H ω) ω) :=
  measurable_section (measurable_flow (η := η) hd hv hdl hξ hst) hH

theorem product_noise {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (μ : Measure Height) [IsProbabilityMeasure μ] :
    IsRegularWhiteNoise l (fun f (p : Height × Ω) => ξ f p.2) (μ.prod P) :=
  hξ.comp_measurePreserving measurePreserving_snd

theorem product_indep {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (μ : Measure Height) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (S : Set (ℝ × Plane)) :
    Indep (MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance)
      (noiseSigma (fun f (p : Height × Ω) => ξ f p.2) S) (μ.prod P) := by
  have h : IndepFun (Prod.fst : Height × Ω → Height) (Prod.snd : Height × Ω → Ω)
      (μ.prod P) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [Measure.map_id']
  refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 h) ?_
  refine iSup₂_le fun f _ => ?_
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨ξ f ⁻¹' B, (hξ.measurable_uncurry.of_uncurry_left (x := f)) hB, rfl⟩

theorem start_support {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {μ : Measure Height}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Height}
    (hl : 0 < l) (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ)
    (hH : Measurable H) (hmap : P.map H = μ) :
    ∀ᵐ ω ∂P, IsPeriodic l (H ω) ∧ cellMean l (H ω) = 0 := by
  have hb := heightBasics l hl hlt
  refine (ae_map_iff (p := fun h : Height => IsPeriodic l h ∧ cellMean l h = 0) hH.aemeasurable ?_).1 ?_
  · exact hb.2.2.2.1.inter (hb.1.measurable (measurableSet_singleton 0))
  · rw [hmap]
    exact hμ.2.1

private theorem map_pair_at {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {H : Ω → Height} {H' : Ω' → Height}
    {U : Ω → Height} {U' : Ω' → Height} {F : Height → Height}
    (hH : Measurable H) (hH' : Measurable H') (hU : Measurable U) (hU' : Measurable U')
    (hF : Measurable F)
    (h : P.map (fun ω => (H ω, fun _ : Fin 1 => U ω)) =
      P'.map (fun ω => (H' ω, fun _ : Fin 1 => U' ω))) :
    P.map (F ∘ U) = P'.map (F ∘ U') := by
  let G : Height × (Fin 1 → Height) → Height := fun p => F (p.2 0)
  have hG : Measurable G := hF.comp ((measurable_pi_apply 0).comp measurable_snd)
  have hL : Measurable (fun ω => (H ω, fun _ : Fin 1 => U ω)) :=
    hH.prodMk (Measurable.of_eval fun _ => hU)
  have hR : Measurable (fun ω => (H' ω, fun _ : Fin 1 => U' ω)) :=
    hH'.prodMk (Measurable.of_eval fun _ => hU')
  exact (Measure.map_map hG hL).symm.trans
    ((congrArg (Measure.map G) h).trans (Measure.map_map hG hR))

private theorem one_time_law {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hLaw : FlowLaw.Stmt) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace l → Ω' → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l ξ' P')
    {s s' r : ℝ} (hr : 0 ≤ r) {H : Ω → Height} {H' : Ω' → Height}
    (hH : Measurable H) (hH' : Measurable H') (hmap : P.map H = P'.map H')
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    (hind' : Indep (MeasurableSpace.comap H' inferInstance) (noiseSigma ξ' (Ici s' ×ˢ univ)) P') :
    P.map (fun ω => (H ω, fun _ : Fin 1 => flow η d v ξ s (s + r) (H ω) ω)) =
      P'.map (fun ω => (H' ω, fun _ : Fin 1 => flow η d v ξ' s' (s' + r) (H' ω) ω)) :=
  hLaw η d v l hd hv hdl hlt Ω P ξ hξ Ω' P' ξ' hξ' s s' H H' hH hH'
    hmap hper hind hind' 1 (fun _ => r) (fun _ => hr)

theorem centered_flow_law {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hLaw : FlowLaw.Stmt) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace l → Ω' → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l ξ' P')
    {s s' r : ℝ} (hr : 0 ≤ r) {H : Ω → Height} {H' : Ω' → Height}
    (hH : Measurable H) (hH' : Measurable H') (hmap : P.map H = P'.map H')
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    (hind' : Indep (MeasurableSpace.comap H' inferInstance) (noiseSigma ξ' (Ici s' ×ˢ univ)) P') :
    P.map (fun ω => center l (flow η d v ξ s (s + r) (H ω) ω)) =
      P'.map (fun ω => center l (flow η d v ξ' s' (s' + r) (H' ω) ω)) := by
  have hc := measurable_center (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl) hlt
  exact map_pair_at (P := P) (P' := P') hH hH'
    (measurable_random_flow (η := η) (s := s) hd hv hdl hξ (le_add_of_nonneg_right hr) hH)
    (measurable_random_flow (η := η) (s := s') hd hv hdl hξ' (le_add_of_nonneg_right hr) hH') hc
    (one_time_law (η := η) hLaw hd hv hdl hlt hξ hξ' hr hH hH' hmap hper hind hind')

theorem time_stationary {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {μ : Measure Height}
    (hLaw : FlowLaw.Stmt) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) {H : Ω → Height}
    (hH : Measurable H) (hmap : P.map H = μ)
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P) :
    P.map (fun ω => center l (flow η d v ξ s t (H ω) ω)) = μ := by
  let : IsProbabilityMeasure μ := hμ.1
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  have hζ : IsRegularWhiteNoise l ζ (μ.prod P) := product_noise hξ μ
  have hfst : (μ.prod P).map Prod.fst = μ := measurePreserving_fst.map_eq
  have hind' := product_indep hξ μ (Ici 0 ×ˢ univ)
  have hr : 0 < t - s := sub_pos.2 hst
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  have h := centered_flow_law (η := η) hLaw hd hv hdl hlt hξ hζ hr.le hH measurable_fst
    (hmap.trans hfst.symm) ((start_support hl hlt hμ hH hmap).mono fun _ h => h.1) hind hind'
  rw [show s + (t - s) = t by ring, zero_add] at h
  exact h.trans (hμ.2.2 _ (μ.prod P) ζ hζ Prod.fst measurable_fst hfst hind' _ hr)

end KPZ.Foundations.StationaryProof
