module

public import SigmaModel.Proofs.Field.Anchor.Nonzero
public import SigmaModel.Proofs.Bg.Process.Reversal.LangevinReversal

/-! Stationary marginal law for the endpoint comparisons at L8137. -/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.FieldIncrement

theorem stationary_map {n R : ℕ} [NeZero R] {β : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ≥0 → Ω → Config (Site R R) n} (hq : IsLangevin β R P q)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) (t : ℝ≥0) :
    P.map (q t) = torusLaw β R R n := by
  rw [← FieldAnchor.map_time_zero hq (by omega)]
  have : IsProbabilityMeasure (P.map (q t)) :=
    (Measure.isProbabilityMeasure_map_iff (hq.measurable t).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (q 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hq.measurable 0).aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (hq.measurable t).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (hq.measurable 0).aemeasurable f.continuous.aestronglyMeasurable]
  let F : C(Config (Site R R) n, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
  have h := Bg.LangevinReversal.proof n R hn hR β hβ Ω P q hq t 1 (fun _ => t)
    (fun _ => F) (fun _ => le_rfl)
  simp only [Fin.prod_univ_one, tsub_self] at h
  change (∫ o, (f (q t o) : ℂ) ∂P) = ∫ o, (f (q 0 o) : ℂ) ∂P at h
  exact Complex.ofReal_inj.mp (by simpa only [integral_complex_ofReal] using h)

end SigmaModel.FieldIncrement
