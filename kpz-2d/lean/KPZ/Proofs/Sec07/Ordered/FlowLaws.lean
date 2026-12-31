module

public import KPZ.Proofs.Sec07.Ordered.Endpoints
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Probability.IndepJoin
import KPZ.Proofs.Foundations.StationaryShift.Geometry

/-! The two-time flow law and independence across the common endpoint. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.OrderedProof

open Foundations Foundations.StationaryProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'}
variable {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace l → Ω' → ℝ}

theorem ordered_flow_law_at [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l ξ' P')
    {s s' t : ℝ} (ht : 0 ≤ t) {X : Ω → Height} {X' : Ω' → Height}
    (hX : Measurable X) (hX' : Measurable X') (hm : P.map X = P'.map X')
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (X ω))
    (hind : Indep (MeasurableSpace.comap X inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    (hind' : Indep (MeasurableSpace.comap X' inferInstance) (noiseSigma ξ' (Ici s' ×ˢ univ)) P') :
    P.map (fun ω => (X ω, flow η d v ξ s (s + t) (X ω) ω)) =
      P'.map (fun ω => (X' ω, flow η d v ξ' s' (s' + t) (X' ω) ω)) := by
  let F : Height × (Fin 1 → Height) → Height × Height := fun q => (q.1, q.2 0)
  have hF : Measurable F := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hc := flowLaw η d v l hd hv hdl hlt Ω P ξ hξ Ω' P' ξ' hξ' s s' X X' hX hX'
    hm hper hind hind' 1 (fun _ => t) (fun _ => ht)
  have hL : Measurable (fun ω => (X ω, fun _ : Fin 1 => flow η d v ξ s (s+t) (X ω) ω)) :=
    hX.prodMk (Measurable.of_eval fun _ =>
      measurable_random_flow hd hv hdl hξ (le_add_of_nonneg_right ht) hX)
  have hR : Measurable (fun ω => (X' ω, fun _ : Fin 1 => flow η d v ξ' s' (s'+t) (X' ω) ω)) :=
    hX'.prodMk (Measurable.of_eval fun _ =>
      measurable_random_flow hd hv hdl hξ' (le_add_of_nonneg_right ht) hX')
  simpa only [Measure.map_map hF hL, Measure.map_map hF hR, F, Function.comp_def] using congrArg (Measure.map F) hc

theorem ordered_indep_past_future {μ : Measure Height} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P) (s : ℝ) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    Indep ((MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance) ⊔
      noiseSigma ζ (Iic s ×ˢ univ)) (noiseSigma ζ (Ici s ×ˢ univ)) (μ.prod P) := by
  let ambient : MeasurableSpace (Height × Ω) := inferInstance
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  let A := MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance
  let B := noiseSigma ζ (Iic s ×ˢ univ)
  let C := noiseSigma ζ (Ici s ×ˢ univ)
  let : MeasurableSpace (Height × Ω) := ambient
  have hζ := product_noise hξ μ
  have hA : A ≤ (inferInstance : MeasurableSpace (Height × Ω)) := by
    exact (show Measurable (Prod.fst : Height × Ω → Height) from measurable_fst).comap_le
  have hB : B ≤ (inferInstance : MeasurableSpace (Height × Ω)) := Regional.noiseSigma_le hζ.toIsWhiteNoise
  have hC : C ≤ (inferInstance : MeasurableSpace (Height × Ω)) := Regional.noiseSigma_le hζ.toIsWhiteNoise
  have hABC : Indep A (C ⊔ B) (μ.prod P) :=
    indep_of_indep_of_le_right (product_indep hξ μ univ)
      (sup_le (Regional.noiseSigma_mono (subset_univ _))
        (Regional.noiseSigma_mono (subset_univ _)))
  let m : Fin 3 → MeasurableSpace (Height × Ω) := ![C, B, A]
  have hi : iIndep m (μ.prod P) :=
    indepJoin (Height × Ω) (μ.prod P) C B A hC hB hA
      (Pullback.time_indep hζ.toIsWhiteNoise s).symm hABC
  have hm (i : Fin 3) : m i ≤ (inferInstance : MeasurableSpace (Height × Ω)) := by
    fin_cases i
    exacts [hC, hB, hA]
  have hdis : Disjoint ({2, 1} : Set (Fin 3)) ({0} : Set (Fin 3)) := by
    rw [Set.disjoint_singleton_right]
    simp
  have he := indep_iSup_of_disjoint hm hi hdis
  rw [iSup_pair, iSup_singleton] at he
  exact he

omit [MeasurableSpace Ω] in
theorem ordered_noiseSigma_snd {S : Set (ℝ × Plane)} :
    (noiseSigma ξ S).comap (Prod.snd : Height × Ω → Ω) =
      noiseSigma (fun f (q : Height × Ω) => ξ f q.2) S := by
  simp only [noiseSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem ordered_centered_cocycle [IsProbabilityMeasure P] {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {s r : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) :
    ∀ᵐ z : Height × Ω ∂μ.prod P,
      let K := flow η d v ξ s r (rightState η d v ξ s z) z.2
      IsPeriodic l K ∧
        rightHeight η d v ξ r z =
          K + ContinuousMap.const Plane (cellMean l (rightHeight η d v ξ s z)) := by
  let : IsProbabilityMeasure μ := hμ.1
  have h₀ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 s hs).2.2.2.2.1 r hr
  have h₁ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s r hr).2.2.1
  filter_upwards [ordered_periodic_start (P := P) hμ,
    rightHeight_periodic hd hv hdl hlt hξ hμ hs,
    measurePreserving_snd.quasiMeasurePreserving.ae h₀,
    measurePreserving_snd.quasiMeasurePreserving.ae h₁] with z hz hp hc hh
  have hw := hh (rightState η d v ξ s z) (Pullback.periodic_center hp)
  refine ⟨hw.1, ?_⟩
  have he := (hc z.1 hz.1).symm
  change rightHeight η d v ξ r z = flow η d v ξ s r (rightHeight η d v ξ s z) z.2 at he
  calc
    _ = flow η d v ξ s r (rightHeight η d v ξ s z) z.2 := he
    _ = flow η d v ξ s r (rightState η d v ξ s z +
        ContinuousMap.const Plane (cellMean l (rightHeight η d v ξ s z))) z.2 :=
      congrArg (fun h => flow η d v ξ s r h z.2)
        (ordered_center_add_mean (l := l) (rightHeight η d v ξ s z)).symm
    _ = _ := hw.2.1 _

theorem ordered_restart_law [IsProbabilityMeasure P] {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {s t : ℝ} (ht : 0 ≤ t) {X : Height × Ω → Height}
    (hX : MeasurePreserving X (μ.prod P) μ)
    (hind : Indep (MeasurableSpace.comap X inferInstance)
      (noiseSigma (fun f (q : Height × Ω) => ξ f q.2) (Ici s ×ˢ univ)) (μ.prod P)) :
    (μ.prod P).map (fun q => (X q, flow η d v ξ s (s + t) (X q) q.2)) =
      (μ.prod P).map (fun q => (q.1, rightHeight η d v ξ t q)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  have hζ := product_noise hξ μ
  have hper := hX.quasiMeasurePreserving.ae (hμ.2.1.mono fun _ h => h.1)
  have he := ordered_flow_law_at (η := η) (s := s) (s' := 0) hd hv hdl hlt hζ hζ ht
    hX.measurable measurable_fst (hX.map_eq.trans measurePreserving_fst.map_eq.symm)
    hper hind (product_indep hξ μ _)
  rw [zero_add] at he
  exact he

end KPZ.OrderedProof
