module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.StepFubini
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeIntegral

/-!
# Comparing time slices

A product increment is estimated by changing one factor at a time. The
backward integral equation gives a Lipschitz bound in time for the test,
uniformly over paths.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem MomentBound.mul_increment
    {A B A' B' : I → Ω → ℝ} {rate : I → ℝ≥0∞}
    (hA : MomentBound P A (fun _ => 1)) (hB' : MomentBound P B' (fun _ => 1))
    (hAΔ : MomentBound P (fun i ω => A' i ω - A i ω) rate)
    (hBΔ : MomentBound P (fun i ω => B' i ω - B i ω) rate) :
    MomentBound P (fun i ω => A' i ω * B' i ω - A i ω * B i ω) rate := by
  have h₁ : MomentBound P (fun i ω => (A' i ω - A i ω) * B' i ω) rate := by
    simpa only [mul_one] using hAΔ.mul hB'
  have h₂ : MomentBound P (fun i ω => A i ω * (B' i ω - B i ω)) rate := by
    simpa only [one_mul] using hA.mul hBΔ
  exact (h₁.add h₂).congr fun i => ae_of_all _ fun ω => by ring

/-- An intermediate time in a step. -/
@[expose] public def AcrossStep (T : ℝ) :=
  {p : TimeStep T × ℝ // p.2 ∈ Ioc p.1.start p.1.finish}

public theorem across_step_isBigO {T : ℝ} {f : AcrossStep T → Ω → ℝ}
    (h : MomentBound P f (fun p => ENNReal.ofReal (Real.sqrt p.1.1.length))) :
    (fun q : TimeStep T => ∫ r in q.start..q.finish,
      if hr : r ∈ Ioc q.start q.finish then ∫ ω, f ⟨(q, r), hr⟩ ω ∂P else 0)
      =O[⊤] TimeStep.errorRate := by
  classical
  obtain ⟨C, hC, hbound⟩ := h.integral_norm_bound
  apply isBigO_integral_error
  refine ⟨C, hC, fun q r hr => ?_⟩
  rw [dite_eq_left hr]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg q.length)] using
    (hbound ⟨(q, r), hr⟩ ENNReal.ofReal_ne_top).2

variable {X : Type*} [MeasurableSpace X] {T s t : ℝ}

public theorem backward_integral_increment {F B : ℝ → X → ℝ}
    (hB : Measurable (Function.uncurry B)) {C : ℝ}
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖B t x‖ ≤ C)
    (hF : ∀ t ∈ Icc 0 T, ∀ x, F t x = F T x + ∫ r in t..T, B r x)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : X) :
    F t x - F s x = -(∫ r in s..t, B r x) := by
  have hi {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
      IntervalIntegrable (fun r => B r x) volume u v := by
    have hm : Measurable (fun r => B r x) :=
      hB.comp (measurable_id.prodMk measurable_const)
    apply intervalIntegrable_bounded hm
    rw [uIoc_of_le huv]
    exact fun r hr => hb r ⟨hu.trans hr.1.le, hr.2.trans hv⟩ x
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hi hs hst ht) (hi (hs.trans hst) ht le_rfl)
  rw [hF s ⟨hs, hst.trans ht⟩, hF t ⟨hs.trans hst, ht⟩, ← ha]
  ring

public theorem backward_integral_increment_bound {F B : ℝ → X → ℝ}
    (hB : Measurable (Function.uncurry B)) {C : ℝ}
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖B t x‖ ≤ C)
    (hF : ∀ t ∈ Icc 0 T, ∀ x, F t x = F T x + ∫ r in t..T, B r x)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : X) :
    ‖F t x - F s x‖ ≤ C * (t - s) := by
  rw [backward_integral_increment hB hb hF hs hst ht, norm_neg]
  exact norm_step_integral hst (fun r hr => hb r ⟨hs.trans hr.1.le, hr.2.trans ht⟩ x)

public theorem length_le_sqrt {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    t - s ≤ Real.sqrt T * Real.sqrt (t - s) := by
  calc
    t - s = Real.sqrt (t - s) * Real.sqrt (t - s) := by
      rw [← pow_two, Real.sq_sqrt (sub_nonneg.mpr hst)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

end KPZ.Foundations.InterpolationMain
