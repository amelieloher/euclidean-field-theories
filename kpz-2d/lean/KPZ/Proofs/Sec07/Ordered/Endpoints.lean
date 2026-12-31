module

public import KPZ.Proofs.Sec07.Ordered.Pairing
public import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Sec05.Value.Stationary
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction

/-! Endpoint laws for the stationary ordered increment action. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

open Foundations Foundations.StationaryProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

/-- The full height at the right endpoint of an interval starting at zero. -/
def rightHeight (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (t : ℝ) (z : Height × Ω) : Height :=
  flow η d v ξ 0 t z.1 z.2

/-- The state at the right endpoint of a stationary increment. -/
def rightState (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (t : ℝ) (z : Height × Ω) : Height :=
  center l (rightHeight η d v ξ t z)

/-- The increment of an observable over the interval from zero to (t). -/
def heightIncrement (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (Θ : Height → ℝ) (t : ℝ) (z : Height × Ω) : ℝ :=
  Θ (rightHeight η d v ξ t z) - Θ z.1

theorem ordered_center_add_mean (h : Height) :
    center l h + ContinuousMap.const Plane (cellMean l h) = h := by
  ext x
  change h x - cellMean l h + cellMean l h = h x
  exact sub_add_cancel _ _

theorem ordered_periodic_start [IsProbabilityMeasure P] (hμ : IsStationaryLaw η d v l μ) :
    ∀ᵐ z : Height × Ω ∂μ.prod P, IsPeriodic l z.1 ∧ cellMean l z.1 = 0 := by
  let : IsProbabilityMeasure μ := hμ.1
  exact measurePreserving_fst.quasiMeasurePreserving.ae hμ.2.1

theorem rightHeight_periodic [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hμ : IsStationaryLaw η d v l μ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z : Height × Ω ∂μ.prod P, IsPeriodic l (rightHeight η d v ξ t z) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1
  filter_upwards [ordered_periodic_start (P := P) hμ, measurePreserving_snd.quasiMeasurePreserving.ae hper] with z hz hω
  exact (hω z.1 hz.1).1

theorem rightState_preserving [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hμ : IsStationaryLaw η d v l μ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (rightState η d v ξ t) (μ.prod P) μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  refine ⟨(measurable_center hl hlt).comp (measurable_flow hd hv hdl hξ ht), ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · have he : rightState η d v ξ 0 =ᵐ[μ.prod P] (Prod.fst : Height × Ω → Height) := by
      filter_upwards [ordered_periodic_start (P := P) hμ] with z hz
      change center l (flow η d v ξ 0 0 z.1 z.2) = z.1
      rw [KPZ.Foundations.FlowProof.flow_diagonal, KPZ.ValueProof.center_eq hz.2]
    exact (Measure.map_congr he).trans measurePreserving_fst.map_eq
  · exact (stationaryInvariance η d v l hd hv hdl hlt μ hμ).1 (Height × Ω) (μ.prod P)
      (fun f z => ξ f z.2) (product_noise hξ μ) 0 Prod.fst measurable_fst
      measurePreserving_fst.map_eq (product_indep hξ μ _) t ht

theorem endpoint_entries [IsProbabilityMeasure P] (h : ConditionalPredictionLp.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {Θ : Height → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : MemLp (heightIncrement η d v ξ Θ t) 2 (μ.prod P)) :
    Nonempty (Entries (μ.prod P) μ Prod.fst (rightState η d v ξ t)
      (heightIncrement η d v ξ Θ t)) := by
  let : IsProbabilityMeasure μ := hμ.1
  exact entries_exists h measurePreserving_fst (rightState_preserving hd hv hdl hlt hξ hμ ht) hI

end KPZ.OrderedProof
