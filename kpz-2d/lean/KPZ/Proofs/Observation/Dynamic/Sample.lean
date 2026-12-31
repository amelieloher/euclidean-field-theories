module

public import KPZ.Proofs.Sec07.Entries.Sample
public import KPZ.Defs.Observation.Dynamic
public import KPZ.Defs.Observation.Measurements
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable

/-!
# The energy pairing at a general law as a difference of pair moments

`KPZ.MatrixEntryProof.energy_difference` (`KPZ/Proofs/Sec07/Entries/Sample.lean`) with the law
β_τ replaced by an arbitrary law ν of observation times. The integrability in time, which the original paper
took from the joint integrability over β_τ, comes here from the boundedness of the pair moments.
The two private lemmas `pair_ae_bound` and `pair_integrable` are copied from that file.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Observation.DynamicProof

open MatrixEntryProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

/-- A law on (0, T] with T ≤ 1 is a law on (0, 1]. -/
theorem IsObservationLaw.mono {T T' : ℝ} {ν : Measure ℝ} (h : IsObservationLaw T ν)
    (hT : T ≤ T') : IsObservationLaw T' ν :=
  ⟨h.isProbabilityMeasure, h.ae_mem.mono fun _ ht => ⟨ht.1, ht.2.trans hT⟩⟩

theorem pair_ae_bound (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {t : ℝ} (ht : 0 ≤ t) {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B) (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) :
    ∀ᵐ z : Height × Ω ∂μ.prod P, ‖V z.1 * W (flow η d v ξ 0 t z.1 z.2)‖ ≤ B * C := by
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨hF, _, hper, _⟩ := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards [hμ.2.1] with h hh
    filter_upwards [hper] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hVB h hh.1) (hWC _ (hω _ hh.1).1) (abs_nonneg _) hB
  · exact measurableSet_le (((hV.comp measurable_fst).mul (hW.comp hF)).norm) measurable_const

theorem pair_integrable (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {t : ℝ} (ht : 0 ≤ t) {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B)
    (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) :
    Integrable (fun z : Height × Ω => V z.1 * W (flow η d v ξ 0 t z.1 z.2)) (μ.prod P) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hF := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1
  exact (integrable_const (B * C)).mono' ((hV.comp measurable_fst).mul
    (hW.comp hF)).aestronglyMeasurable (pair_ae_bound hd hv hdl hlt hξ hμ ht hV hW hB hVB hWC)

/-- The pair moment of bounded tests is bounded at every nonnegative time. -/
theorem pairMoment_abs_le (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {t : ℝ} (ht : 0 ≤ t) {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B)
    (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) :
    |pairMoment η d v μ P ξ V W t| ≤ B * C := by
  let : IsProbabilityMeasure μ := hμ.1
  have h := norm_integral_le_of_norm_le_const (μ := μ.prod P)
    (pair_ae_bound hd hv hdl hlt hξ hμ ht hV hW hB hVB hWC)
  simpa only [pairMoment, Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
    mul_one] using h

/-- The pair moment of bounded tests is integrable against a law on [0, ∞). -/
theorem pairMoment_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B)
    (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) :
    Integrable (pairMoment η d v μ P ξ V W) ν := by
  let : IsProbabilityMeasure μ := hμ.1
  refine (integrable_const (B * C)).mono' (pairMoment_ae_measurable hν hd hv hdl hξ hV hW) ?_
  filter_upwards [hν] with t ht
  rw [Real.norm_eq_abs]
  exact pairMoment_abs_le hd hv hdl hlt hξ hμ ht hV hW hB hVB hWC

/-- At one time t ≥ 0, the mean of W(H_0)(V(H_0) − V(H_t)) is the equal-time moment minus the pair
moment. -/
theorem energy_at (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B)
    (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    (∫ h, ∫ ω, W h * (V h - V (flow η d v ξ 0 t h ω)) ∂P ∂μ) =
      (∫ h, W h * V h ∂μ) - pairMoment η d v μ P ξ W V t := by
  let : IsProbabilityMeasure μ := hμ.1
  have h₁ := pair_integrable hd hv hdl hlt hξ hμ ht (hW.mul hV) measurable_const
    (mul_nonneg hC hB) (fun h hp => by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hWC h hp) (hVB h hp) (abs_nonneg _) hC)
    (W := fun _ => (1 : ℝ)) (fun _ _ => le_of_eq abs_one)
  have h₂ := pair_integrable hd hv hdl hlt hξ hμ ht hW hV hC hWC hVB
  have heq : (fun z : Height × Ω => W z.1 * (V z.1 - V (flow η d v ξ 0 t z.1 z.2))) =
      (fun z : Height × Ω => W z.1 * V z.1 * 1) -
        (fun z : Height × Ω => W z.1 * V (flow η d v ξ 0 t z.1 z.2)) := by
    funext z
    simp only [Pi.sub_apply, mul_one, mul_sub]
  have hprod := integral_prod _ ((h₁.sub h₂).congr (ae_of_all _ fun z => (congrFun heq z).symm))
  rw [← hprod, heq]
  change (∫ z, (W * V) z.1 * 1 - W z.1 * V (flow η d v ξ 0 t z.1 z.2) ∂μ.prod P) = _
  rw [integral_sub h₁ h₂]
  exact congrArg (· - pairMoment η d v μ P ξ W V t)
    (pairMoment_one (η := η) (ξ := ξ) (d := d) (v := v) (μ := μ) (P := P) (W * V) t)

/-- The energy pairing at a law ν on [0, ∞) of bounded tests is twice the difference of the
equal-time moment and the averaged pair moment. -/
theorem energy_difference {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {V W : Height → ℝ} (hV : Measurable V) (hW : Measurable W)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hVB : ∀ h : Height, IsPeriodic l h → |V h| ≤ B)
    (hWC : ∀ h : Height, IsPeriodic l h → |W h| ≤ C) :
    energyPairing ν η d v μ P ξ V W =
      2 * ((∫ h, W h * V h ∂μ) - ∫ t, pairMoment η d v μ P ξ W V t ∂ν) := by
  have hi := pairMoment_integrable hν hd hv hdl hlt hξ hμ hW hV hC hWC hVB
  unfold energyPairing
  congr 1
  calc
    _ = ∫ t, (∫ h, W h * V h ∂μ) - pairMoment η d v μ P ξ W V t ∂ν :=
      integral_congr_ae (hν.mono fun t ht => energy_at hd hv hdl hlt hξ hμ hV hW hB hC hVB hWC ht)
    _ = _ := by rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]

end KPZ.Observation.DynamicProof
