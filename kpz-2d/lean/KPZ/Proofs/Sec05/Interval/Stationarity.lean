module

import KPZ.Proofs.Sec05.Energy.Stationary
public import KPZ.Statements.Sec05.Interval
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Sec05.CountableTests
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Value.Centres
import KPZ.Proofs.Foundations.Flow.Value.Joint
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Sec08.MomentKernels.Potential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Stationarity of the spatial observables

The maximiser is invariant under addition of a constant to the height.
This permits the use of the stationary kernel in Step 3 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

/-- Moment transport for measurable observables of a fixed-time maximiser. -/
public theorem stationary_moment (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    {F : Measure Plane → ℝ≥0∞}
    (hF : Measurable (fun h : Height => F (maximiser r h 0))) {p : ℝ} :
    (∫⁻ h : Height × Ω, F (maximiser r (flow η d v ξ 0 t h.1 h.2) 0) ^ p ∂μ.prod P) =
      ∫⁻ h : Height, F (maximiser r h 0) ^ p ∂μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let anchor (h : Height) : Height := h + ContinuousMap.const Plane (-h 0)
  have ha : Measurable anchor := by
    unfold anchor
    fun_prop
  have hshift (h : Height) (c : ℝ) : anchor (h + ContinuousMap.const Plane c) = anchor h := by
    ext x
    simp only [anchor, ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring
  let Φ (h : Height) := F (maximiser r (anchor h) 0) ^ p
  have hΦ : Measurable Φ := ENNReal.continuous_rpow_const.measurable.comp (hF.comp ha)
  have he (h : Height) (hh : IsPeriodic l h) : Φ h = F (maximiser r h 0) ^ p := by
    unfold Φ anchor
    rw [KPZ.Energy.maximiser_add_const hl hlt hr hh]
  have hflow := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht)
  have hm : Measurable (fun q : Height × Ω =>
      F (maximiser r (flow η d v ξ 0 t q.1 q.2) 0) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp (hF.comp hflow.1)
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ h, ∫⁻ ω, Φ (flow η d v ξ 0 t h ω) ∂P ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμ.2.1] with h hh
      apply lintegral_congr_ae
      filter_upwards [hflow.2.2.1] with ω hω
      exact (he _ (hω h hh.1).1).symm
    _ = ∫⁻ h, Φ h ∂μ :=
      Foundations.stationaryKernel η d v l hd hv hdl hlt μ hμ Ω P ξ hξ 0 t ht Φ hΦ
        (fun h c => congrArg (fun H : Height => F (maximiser r H 0) ^ p) (hshift h c))
    _ = _ := lintegral_congr_ae (hμ.2.1.mono fun h hh => he h hh.1)

/-- A measurable representative agrees with the comparison defect on probability measures. -/
public theorem defect_observable (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∃ E : Measure Plane → ℝ≥0∞,
      Measurable (fun q : ℝ × Height => E (maximiser q.1 q.2 0)) ∧
      ∀ A : Measure Plane, IsFiniteMeasure A → E A = comparisonDefect η d v l D n A := by
  let W (x : Plane) := torusPotential η d v l x - periodize l (referenceMultiplier η d v D) x
  have hw : Measurable W := ((moments_continuous_periodized_pairPotential η hd hl).sub
    (Trial.continuous_multiplier η hd hD hl hlt)).measurable
  obtain ⟨L, hL⟩ := Trial.bounded_multiplier (v := v) η hd hD hl hlt
  let φ (X : Fin (n+2) → Plane) := W (X 0-X 1)
  have hp (X : Fin (n+2) → Plane) :
      |φ X| ≤ v * rescale d η.autocorr 0 + L := by
    obtain ⟨hp', ht⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl (X 0-X 1)
    exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hp').trans_le ht) (hL _))
  have hmφ : Measurable φ := hw.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  obtain ⟨G, hG, hEq⟩ := (countableTests l (n+2) hl hlt).2
  let E (A : Measure Plane) :=
    ⨆ b, ‖∫ X, G b X * φ X ∂Measure.pi (fun _ => A)‖ₑ
  refine ⟨E, ?_, fun A hA => ?_⟩
  · apply Measurable.iSup
    intro b
    have hg : Measurable (fun X => G b X * φ X) := ((hG b).1.continuous.measurable).mul hmφ
    exact (Foundations.Value.measurable_maximiserIntegral measurable_fst measurable_snd 0
      (f := fun q : (ℝ × Height) × (Fin (n+2) → Plane) => G b q.2 * φ q.2)
      (hg.comp measurable_snd)).enorm
  · exact (hEq (Measure.pi fun _ => A) inferInstance φ hmφ ⟨_, hp⟩).symm

end KPZ.Interval
