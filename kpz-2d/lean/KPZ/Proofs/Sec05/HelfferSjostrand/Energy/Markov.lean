module

public import KPZ.Proofs.Foundations.Flow.Weak.ConditionalStep
import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Law
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Probability.Freezing
import KPZ.Proofs.Foundations.Locality.Series

/-!
# The conditional expectation along the flow

For (2.5), the conditional expectation of the terminal observation at an intermediate
time is obtained by freezing the height at that time and using the law of the future
flow.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

/-- At an intermediate time, the conditional mean of a terminal observation is its
semigroup average evaluated at the current height. -/
public theorem condExp_terminal_height
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    {Φ : Height → ℝ} (hΦ : Measurable Φ)
    (hInt : Integrable (fun ω => Φ (flow η d v ξ 0 t h ω)) P) :
    condExp (Foundations.flowTimeSigma ξ 0 r) P (fun ω => Φ (flow η d v ξ 0 t h ω)) =ᵐ[P]
      fun ω => ∫ z, Φ (flow η d v ξ 0 (t - r) (flow η d v ξ 0 r h ω) z) ∂P := by
  let A := Foundations.flowTimeSigma ξ 0 r
  let B := Foundations.flowTimeSigma ξ r t
  let : MeasurableSpace Ω := mΩ
  have hA : A ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hB : B ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hi : Indep A B P := Foundations.flowWeak_adjacent_indep hξ.toIsWhiteNoise 0 r t
  have hb := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr
  obtain ⟨ψ, hψ, hψeq⟩ := hb.2.1
  let Y (ω : Ω) := ψ ((r, h), ω)
  have hY : Measurable[A] Y := by
    let : MeasurableSpace Ω := A
    exact hψ.comp (measurable_const.prodMk measurable_id)
  have hEq : (fun ω => flow η d v ξ 0 r h ω) =ᵐ[P] Y :=
    (hψeq r ⟨hr, le_rfl⟩).mono fun _ he => he h hp
  have hPer : ∀ᵐ ω ∂P, IsPeriodic l (Y ω) := by
    filter_upwards [hEq, hb.2.2.1] with ω he hω
    exact he ▸ (hω h hp).1
  obtain ⟨ζ, hζ, hζeq⟩ :=
    (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ r t hrt).2.1
  let F (p : Ω × Ω) := Φ (ζ ((t, Y p.1), p.2))
  have hF : Measurable[A.prod B] F := by
    let : MeasurableSpace Ω := B
    exact hΦ.comp (hζ.comp ((measurable_const.prodMk
      (hY.comp (@measurable_fst Ω Ω A B))).prodMk measurable_snd))
  have hDiag : (fun ω => Φ (flow η d v ξ 0 t h ω)) =ᵐ[P] fun ω => F (ω, ω) := by
    filter_upwards [hEq, hPer, hζeq t ⟨hrt, le_rfl⟩, hb.2.2.2.2.1 t hrt]
      with ω hω hper hf hcomp
    rw [← hcomp h hp, hω, hf _ hper]
  have hid : @Measurable Ω Ω mΩ B id := measurable_id'' hB
  have hfreeze := (@Foundations.freezing Ω Ω mΩ B P _ id hid
    (@Measure.map Ω Ω mΩ B id P) rfl A hA (by simpa only [MeasurableSpace.comap_id] using hi)).2
    F hF (hInt.congr hDiag)
  apply (condExp_congr_ae hDiag).trans (hfreeze.trans ?_)
  filter_upwards [hEq, hPer] with ω hω hper
  have hmF : @StronglyMeasurable Ω ℝ _ B (fun z => F (ω, z)) := by
    let : MeasurableSpace Ω := B
    exact (hF.comp (@measurable_prodMk_left Ω Ω A B ω)).stronglyMeasurable
  rw [@integral_map_of_stronglyMeasurable Ω ℝ _ _ mΩ P Ω B id hid _ hmF, hω]
  have hshift := Foundations.SemigroupDerivative.integral_timeShift (η := η)
    hd hv hdl hlt hξ hper r (sub_nonneg.mpr hrt) hΦ
  rw [show r + (t - r) = t by ring] at hshift
  refine Eq.trans (integral_congr_ae ?_) hshift
  filter_upwards [hζeq t ⟨hrt, le_rfl⟩] with z hz
  exact congrArg Φ (hz _ hper).symm

end KPZ.HelfferSjostrand.Energy
