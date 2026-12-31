module

public import KPZ.Statements.Foundations.HeightDerivative
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec05.HelfferSjostrand.Periodic
import KPZ.Proofs.Sec05.HelfferSjostrand.Tangent.Pathwise

/-!
# The tangent flow of the height

The derivative `J_{s,t}` of the flow of (2.2) with respect to the height at time `s` is a
normalized kernel average for `t > s`. Its composition law follows from the flow property and
the chain rule (Step 2 of Proposition 5.1).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.FlowTangent

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

open PeriodicHeight

omit [MeasurableSpace Ω] in
private theorem flow_same (s : ℝ) (h : Height) (ω : Ω) : flow η d v ξ s s h ω = h := by
  have he : evolve η d v ξ s s h ω = (h : Plane → ℝ) := by
    funext y
    simp [evolve]
  rw [flow, he]
  exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))

omit [MeasurableSpace Ω] in
private theorem same_time (s : ℝ) (ω : Ω)
    (h : Height) :
    flowTangent η d v ξ s s h ω = ContinuousLinearMap.id ℝ (PeriodicHeight l) := by
  unfold flowTangent
  have e : (fun g : PeriodicHeight l =>
      toPeriodic l (flow η d v ξ s s g.1.toContinuousMap ω)) = id := by
    funext g
    rw [flow_same]
    exact toPeriodic_coe g
  rw [e]
  exact (hasFDerivAt_id (toPeriodic l h)).fderiv

private theorem ae_derivative (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      HasFDerivAt
        (fun g : PeriodicHeight l => toPeriodic l (flow η d v ξ s t g.1.toContinuousMap ω))
        (flowTangent η d v ξ s t h ω) (toPeriodic l h) ∧
      ‖flowTangent η d v ξ s t h ω‖ ≤ 1 ∧
      (∀ h' : Height, IsPeriodic l h' →
        ‖flowTangent η d v ξ s t h' ω - flowTangent η d v ξ s t h ω‖ ≤
          2 * ‖toPeriodic l h' - toPeriodic l h‖) ∧
      ∀ (a : PeriodicHeight l) (c : ℝ) (h' : Height), (∀ x, 0 < a.1 x + c) →
        (∀ x, h' x = h x + Real.log (a.1 x + c)) →
        ∀ y, (flowTangent η d v ξ s t h ω a).1 y + c =
          Real.exp (flow η d v ξ s t h' ω y - flow η d v ξ s t h ω y) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  rcases hst.eq_or_lt with rfl | hltime
  · apply Filter.Eventually.of_forall
    intro ω h _
    have hid : (fun g : PeriodicHeight l =>
        toPeriodic l (flow η d v ξ s s g.1.toContinuousMap ω)) = id := by
      funext g
      rw [flow_same]
      exact toPeriodic_coe g
    rw [hid, same_time s ω h]
    refine ⟨hasFDerivAt_id _, ContinuousLinearMap.norm_id_le, ?_, ?_⟩
    · intro h' _
      rw [same_time s ω h', sub_self, norm_zero]
      positivity
    · intro a c h' ha he y
      rw [ContinuousLinearMap.id_apply, flow_same, flow_same, he y, add_sub_cancel_left,
        Real.exp_log (ha y)]
  · have hb := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t hst
    obtain ⟨K, _, _, hK⟩ := hb.2.2.2.2.2 hltime
    filter_upwards [hb.2.2.1, hK] with ω hflow hKω h hp
    let D : KernelData l (fun g => flow η d v ξ s t g ω) :=
      { period_pos := hl
        period_lt_top := hlt
        kernel := K ω
        continuous_kernel := hKω.1
        positive_kernel := hKω.2.1
        periodic_output := fun g hg => (hflow g hg).1
        compare := fun g g' c hg => (hflow g hg).2.2 g' c
        exp_output := hKω.2.2 }
    exact D.derivative h hp

end KPZ.Foundations.FlowTangent

open KPZ KPZ.PeriodicHeight KPZ.Foundations KPZ.Foundations.FlowTangent in
/-- The derivative `J_{s,t}` of the flow of (2.2) with respect to the height at time `s`, with its
estimates and composition law. -/
public theorem KPZ.Foundations.flowTangent_holds : KPZ.Foundations.FlowTangent.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s t hst
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hb := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t hst
  have hst' := ae_derivative (η := η) hd hv hdl hlt hξ hst
  refine ⟨hst', ?_⟩
  intro r htr
  filter_upwards [hst', ae_derivative (η := η) hd hv hdl hlt hξ htr,
    hb.2.2.1, hb.2.2.2.2.1 r htr] with ω hstω htrω hpω hcω h hp
  let G (a b : ℝ) (g : KPZ.PeriodicHeight l) :=
    KPZ.toPeriodic l (KPZ.flow η d v ξ a b g.1.toContinuousMap ω)
  have he : G t r ∘ G s t = G s r := by
    funext g
    have hg : KPZ.IsPeriodic l g.1.toContinuousMap := g.isPeriodic
    change KPZ.toPeriodic l (KPZ.flow η d v ξ t r
      (KPZ.toPeriodic l (KPZ.flow η d v ξ s t g.1.toContinuousMap ω)).1.toContinuousMap ω) = _
    rw [toContinuousMap_toPeriodic hl hlt (hpω _ hg).1, hcω _ hg]
  have hs := (hstω h hp).1
  have ht := (htrω _ (hpω h hp).1).1
  have hm : G s t (KPZ.toPeriodic l h) = KPZ.toPeriodic l (KPZ.flow η d v ξ s t h ω) := by
    unfold G
    rw [toContinuousMap_toPeriodic hl hlt hp]
  rw [← hm] at ht
  have hc := ht.comp (KPZ.toPeriodic l h) hs
  change HasFDerivAt (G t r ∘ G s t) _ _ at hc
  rw [he] at hc
  exact hc.fderiv
